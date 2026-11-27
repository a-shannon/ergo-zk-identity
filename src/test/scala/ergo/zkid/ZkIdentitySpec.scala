package ergo.zkid

import org.ergoplatform.ErgoBox.{R4, R5, R6, R7, R8, TokenId}
import org.ergoplatform._
import org.ergoplatform.validation.ValidationRules
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import scorex.crypto.hash.Blake2b256
import scorex.util.{ModifierId, bytesToId}
import sigma.Extensions.ArrayOps
import sigma.{Colls, Header, VersionContext}
import sigma.ast._
import sigma.crypto.CryptoConstants
import sigma.crypto.Platform.Ecp
import sigma.data.{AvlTreeData, CGroupElement, Digest32Coll, SigmaLeaf}
import sigma.interpreter.{ContextExtension, ProverResult}
import sigmastate.crypto.DLogProtocol.DLogProverInput
import sigmastate.crypto.SigmaProtocolPrivateInput
import sigmastate.eval.CPreHeader

import java.math.BigInteger
import scala.util.{Failure, Success, Try}

class ZkIdentitySpec extends AnyFlatSpec with Matchers {

  private val CostLimit: Long       = 1_000_000L
  private val OneErg: Long          = 1_000_000_000L
  private val DummyTxId: ModifierId = bytesToId(Blake2b256.hash("ZKID_DUMMY_TX".getBytes("UTF-8")))
  private val GateNft: Array[Byte]  = Blake2b256.hash("ERGO_ZK_IDENTITY_GATE_NFT_V1".getBytes("UTF-8"))

  private def tok(id: Array[Byte]): (TokenId, Long) = (Digest32Coll @@ id.toColl, 1L)

  private def geColl(pts: Seq[Ecp]): Constant[SCollection[SGroupElement.type]] =
    CollectionConstant[SGroupElement.type](
      Colls.fromArray(pts.map(p => ZkIdentityCrypto.toGroupElem(p): sigma.GroupElement).toArray),
      SGroupElement
    )

  private def preHeader(h: Int): CPreHeader =
    CPreHeader(
      version = 3.toByte,
      parentId = Blake2b256.hash(ZkIdentityCrypto.be64(h.toLong)).toColl,
      timestamp = 1764600000000L + h.toLong * 120_000L,
      nBits = 19857408L,
      height = h,
      minerPk = CGroupElement(CryptoConstants.dlogGroup.generator),
      votes = Array[Byte](0, 0, 0).toColl
    )

  private def p2pkTree(): ErgoTree =
    ErgoTree.fromProposition(
      ErgoTree.defaultHeaderWithVersion(VersionContext.V6SoftForkVersion),
      DLogProverInput.random().publicImage
    )

  private def verifySpend(
      inputBox: ErgoBox,
      outputs: IndexedSeq[ErgoBoxCandidate],
      height: Int,
      ext: ContextExtension = ContextExtension.empty,
      secrets: Seq[SigmaProtocolPrivateInput[_ <: SigmaLeaf]] = Seq.empty
  ): Try[(Boolean, Long, Int)] = Try {
    VersionContext.withVersions(VersionContext.V6SoftForkVersion, VersionContext.V6SoftForkVersion) {
      val utx = new UnsignedErgoLikeTransaction(
        IndexedSeq(new UnsignedInput(inputBox.id, ext)),
        IndexedSeq.empty,
        outputs
      )
      def ctxFor(tx: ErgoLikeTransactionTemplate[_ <: UnsignedInput]) =
        new ErgoLikeContext(
          AvlTreeData.dummy,
          Colls.emptyColl[Header],
          preHeader(height),
          IndexedSeq.empty,
          IndexedSeq(inputBox),
          tx,
          0,
          ext,
          ValidationRules.currentSettings,
          CostLimit,
          0L,
          VersionContext.V6SoftForkVersion
        )
      val prover     = new SigmaPropProver(secrets)
      val verifier   = new SigmaPropVerifier() { override type CTX = ErgoLikeContext }
      val pres       = prover.prove(inputBox.ergoTree, ctxFor(utx), utx.messageToSign).get
      val pr         = ProverResult(pres.proof, ext)
      val stx        = utx.toSigned(IndexedSeq(pr))
      val (ok, cost) = verifier.verify(inputBox.ergoTree, ctxFor(stx), pr, stx.messageToSign).get
      (ok, cost, pres.proof.length)
    }
  }

  private def assertRejected(res: Try[(Boolean, Long, Int)], label: String): Unit = res match {
    case Success((true, cost, _)) => fail(s"SECURITY FAILURE [$label]: unexpectedly verified true (cost=$cost)")
    case Success((false, _, _))   => ()
    case Failure(_)               => ()
  }

  // =================================================================================================
  // SUITE 1: AnonymousCredentialGate — Revocable Zero-SNARK Credentials + Unlinkable Scoped Nullifiers
  // =================================================================================================
  "AnonymousCredentialGate (Revocable Zero-SNARK Scoped Credentials)" should
    "prove 1-of-8 anonymous membership, block double-action & forged nullifiers, instantly revoke a key, and rotate to an unlinkable epoch" in {
      println("\n=== 1. ANONYMOUS CREDENTIAL GATE (8-Member Revocable Zero-SNARK + Scope Rotation) ===")
      val (tree, bytes) =
        ZkIdentityContracts.compileV6(ZkIdentityContracts.AnonymousCredentialGateScript, ZkIdentityContracts.gateEnv(GateNft))
      bytes.length should be < 4096

      val issuerSec = DLogProverInput.random()
      val issuerPk  = issuerSec.publicImage.value
      val scope1H   = ZkIdentityCrypto.deriveNumsGenerator("ERGO_ZKID_SCOPE_DAO_VOTE_2026")
      val scope2H   = ZkIdentityCrypto.deriveNumsGenerator("ERGO_ZKID_SCOPE_AIRDROP_2026")
      val h0        = 2_500_000

      // 8 accredited members
      val memberSecs = (1 to 8).map(i => new BigInteger(s"${i}415926535897932384626433832795028841971"))
      val ringPks    = memberSecs.map(ZkIdentityCrypto.publicKey)

      val scope1Avl = new ZkIdentityCrypto.ScopeNullifierProver()
      val gateBox0 = new ErgoBox(
        1_000_000L,
        tree,
        Colls.fromItems(tok(GateNft)),
        Map(
          R4 -> geColl(ringPks),
          R5 -> AvlTreeConstant(scope1Avl.currentTreeData),
          R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)),
          R7 -> GroupElementConstant(issuerPk),
          R8 -> LongArrayConstant(Array(1L, 0L, 0L))
        ),
        DummyTxId,
        0.toShort,
        h0
      )

      // 1) Member #4 (index 3) executes an anonymous scoped action in Scope 1 with R4 payload + R5 SELF.id binding
      val m4Sec        = memberSecs(3)
      val m4Nullifier1 = ZkIdentityCrypto.scopeNullifier(m4Sec, scope1H)
      val (avl1, pf1)  = scope1Avl.recordNullifier(m4Nullifier1).get
      val voteHash     = Blake2b256.hash("ANON_DAO_VOTE:PROPOSAL_42:YES".getBytes("UTF-8"))

      val succUse1 = new ErgoBoxCandidate(
        gateBox0.value,
        tree,
        h0 + 1,
        Colls.fromItems(tok(GateNft)),
        Map(
          R4 -> geColl(ringPks),
          R5 -> AvlTreeConstant(avl1),
          R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)),
          R7 -> GroupElementConstant(issuerPk),
          R8 -> LongArrayConstant(Array(1L, 1L, 0L))
        )
      )
      val receipt1 = new ErgoBoxCandidate(
        1_000_000L,
        p2pkTree(),
        h0 + 1,
        Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(voteHash), R5 -> ByteArrayConstant(gateBox0.id))
      )
      val extUse1 = ContextExtension(
        Map(
          0.toByte -> LongConstant(0L),
          1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(m4Nullifier1)),
          2.toByte -> ByteArrayConstant(pf1)
        )
      )
      val (ok1, cost1, sigLen1) = verifySpend(
        gateBox0,
        IndexedSeq(succUse1, receipt1),
        h0 + 1,
        extUse1,
        secrets = Seq(ZkIdentityCrypto.credentialProverSecret(m4Sec, scope1H))
      ).get
      ok1 shouldBe true
      println(f"[CredentialGate 1-of-8 Anon Action] ErgoTree=${bytes.length}%4d B | Proof=${sigLen1}%3d B | BlockCost=$cost1%5d (${cost1 / 10000.0}%.2f%% of 1M)")

      val gateBox1 = succUse1.toBox(DummyTxId, 0.toShort)

      // NEGATIVE 1: Double-action in Scope 1 by Member #4 -> InsertOnly AVL+ REJECTS!
      val dsReceipt = new ErgoBoxCandidate(
        1_000_000L, p2pkTree(), h0 + 2, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(voteHash), R5 -> ByteArrayConstant(gateBox1.id))
      )
      val dsSucc = new ErgoBoxCandidate(
        gateBox1.value, tree, h0 + 2, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(ringPks), R5 -> AvlTreeConstant(avl1), R6 -> gateBox1.additionalRegisters(R6), R7 -> gateBox1.additionalRegisters(R7), R8 -> LongArrayConstant(Array(1L, 2L, 0L)))
      )
      assertRejected(
        verifySpend(gateBox1, IndexedSeq(dsSucc, dsReceipt), h0 + 2, extUse1, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(m4Sec, scope1H))),
        "Double-action same scope"
      )

      // NEGATIVE 2: Member #4 forges a random nullifier point N' != x_4 * scope1H -> proveDHTuple REJECTS!
      val fakeNf      = ZkIdentityCrypto.scopeNullifier(new BigInteger("888888888888888888888888888888"), scope1H)
      val fakeAvlCopy = new ZkIdentityCrypto.ScopeNullifierProver()
      fakeAvlCopy.recordNullifier(m4Nullifier1).get
      val (avlFake, pfFake) = fakeAvlCopy.recordNullifier(fakeNf).get
      val succFake = new ErgoBoxCandidate(
        gateBox1.value, tree, h0 + 2, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(ringPks), R5 -> AvlTreeConstant(avlFake), R6 -> gateBox1.additionalRegisters(R6), R7 -> gateBox1.additionalRegisters(R7), R8 -> LongArrayConstant(Array(1L, 2L, 0L)))
      )
      val extFake = ContextExtension(
        Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(fakeNf)), 2.toByte -> ByteArrayConstant(pfFake))
      )
      assertRejected(
        verifySpend(gateBox1, IndexedSeq(succFake, dsReceipt), h0 + 2, extFake, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(m4Sec, scope1H))),
        "Forged random nullifier point"
      )

      // NEGATIVE 3: Cross-gate double-satisfaction (wrong R5 boundBoxId) -> REJECTED!
      val badReceipt = new ErgoBoxCandidate(
        1_000_000L, p2pkTree(), h0 + 1, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(voteHash), R5 -> ByteArrayConstant(Blake2b256.hash("WRONG_BOX_ID".getBytes("UTF-8"))))
      )
      assertRejected(
        verifySpend(gateBox0, IndexedSeq(succUse1, badReceipt), h0 + 1, extUse1, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(m4Sec, scope1H))),
        "Mismatched SELF.id receipt binding"
      )

      // 2) INSTANT CRYPTOGRAPHIC REVOCATION: Issuer revokes Member #6 (index 5) while preserving R5 nullifiers!
      val revokedIdx  = 5
      val revokedSec  = memberSecs(revokedIdx)
      val prunedRing  = ringPks.patch(revokedIdx, Nil, 1) // 7 active members left
      val succRevoke = new ErgoBoxCandidate(
        gateBox1.value,
        tree,
        h0 + 3,
        Colls.fromItems(tok(GateNft)),
        Map(
          R4 -> geColl(prunedRing),
          R5 -> gateBox1.additionalRegisters(R5),
          R6 -> gateBox1.additionalRegisters(R6),
          R7 -> gateBox1.additionalRegisters(R7),
          R8 -> LongArrayConstant(Array(1L, 1L, 1L))
        )
      )
      val extRevoke = ContextExtension(Map(0.toByte -> LongConstant(1L)))
      val (okRev, costRev, _) = verifySpend(
        gateBox1,
        IndexedSeq(succRevoke),
        h0 + 3,
        extRevoke,
        secrets = Seq(issuerSec)
      ).get
      okRev shouldBe true
      println(f"[CredentialGate Instant Revoke]     ActiveRing=8->7 | BlockCost=$costRev%4d (${costRev / 10000.0}%.2f%% of 1M)")

      // NEGATIVE 4: Unauthorized non-issuer attempts ring update -> REJECTED!
      assertRejected(
        verifySpend(gateBox1, IndexedSeq(succRevoke), h0 + 3, extRevoke, secrets = Seq(DLogProverInput.random())),
        "Unauthorized non-issuer revocation"
      )

      // NEGATIVE 5: Issuer tries to wipe nullifier tree during ring edit (mode == 1L) -> REJECTED!
      val emptyAvl = new ZkIdentityCrypto.ScopeNullifierProver()
      val wipeSucc = new ErgoBoxCandidate(
        gateBox1.value, tree, h0 + 3, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(prunedRing), R5 -> AvlTreeConstant(emptyAvl.currentTreeData), R6 -> gateBox1.additionalRegisters(R6), R7 -> gateBox1.additionalRegisters(R7), R8 -> LongArrayConstant(Array(1L, 1L, 1L)))
      )
      assertRejected(
        verifySpend(gateBox1, IndexedSeq(wipeSucc), h0 + 3, extRevoke, secrets = Seq(issuerSec)),
        "Issuer nullifier wipe during ring edit"
      )

      val gateBox2 = succRevoke.toBox(DummyTxId, 0.toShort)

      // NEGATIVE 6: Revoked Member #6 tries to act in Scope 1 -> INSTANTLY REJECTED!
      val revNf = ZkIdentityCrypto.scopeNullifier(revokedSec, scope1H)
      val revAvlCopy = new ZkIdentityCrypto.ScopeNullifierProver()
      revAvlCopy.recordNullifier(m4Nullifier1).get
      val (avlRevTry, pfRevTry) = revAvlCopy.recordNullifier(revNf).get
      val revTrySucc = new ErgoBoxCandidate(
        gateBox2.value, tree, h0 + 4, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(prunedRing), R5 -> AvlTreeConstant(avlRevTry), R6 -> gateBox2.additionalRegisters(R6), R7 -> gateBox2.additionalRegisters(R7), R8 -> LongArrayConstant(Array(1L, 2L, 1L)))
      )
      val revTryReceipt = new ErgoBoxCandidate(
        1_000_000L, p2pkTree(), h0 + 4, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(voteHash), R5 -> ByteArrayConstant(gateBox2.id))
      )
      val extRevTry = ContextExtension(
        Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(revNf)), 2.toByte -> ByteArrayConstant(pfRevTry))
      )
      assertRejected(
        verifySpend(gateBox2, IndexedSeq(revTrySucc, revTryReceipt), h0 + 4, extRevTry, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(revokedSec, scope1H))),
        "Revoked credential holder blocked"
      )

      // 3) UNLINKABLE SCOPE ROTATION (mode == 2L): Issuer starts Epoch 2 with fresh scope2H & canonical empty AVL+
      val scope2Avl = new ZkIdentityCrypto.ScopeNullifierProver()
      val succRotate = new ErgoBoxCandidate(
        gateBox2.value,
        tree,
        h0 + 5,
        Colls.fromItems(tok(GateNft)),
        Map(
          R4 -> geColl(prunedRing),
          R5 -> AvlTreeConstant(scope2Avl.currentTreeData),
          R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope2H)),
          R7 -> gateBox2.additionalRegisters(R7),
          R8 -> LongArrayConstant(Array(2L, 1L, 1L))
        )
      )
      val extRotate = ContextExtension(Map(0.toByte -> LongConstant(2L)))
      val (okRot, costRot, _) = verifySpend(gateBox2, IndexedSeq(succRotate), h0 + 5, extRotate, secrets = Seq(issuerSec)).get
      okRot shouldBe true
      println(f"[CredentialGate Scope Rotation]     Epoch=1->2 | BlockCost=$costRot%4d (${costRot / 10000.0}%.2f%% of 1M)")

      // NEGATIVE 7: Issuer tries to rotate into a pre-poisoned (non-empty) AVL+ tree -> REJECTED!
      val poisonedSucc = new ErgoBoxCandidate(
        gateBox2.value, tree, h0 + 5, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(prunedRing), R5 -> AvlTreeConstant(avl1), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope2H)), R7 -> gateBox2.additionalRegisters(R7), R8 -> LongArrayConstant(Array(2L, 1L, 1L)))
      )
      assertRejected(
        verifySpend(gateBox2, IndexedSeq(poisonedSucc), h0 + 5, extRotate, secrets = Seq(issuerSec)),
        "Non-empty AVL tree during scope rotation"
      )

      // 4) CROSS-SCOPE UNLINKABLE RE-USE: Member #4 acts cleanly in Epoch 2 with completely unlinkable nullifier N_2 != N_1!
      val gateBox3     = succRotate.toBox(DummyTxId, 0.toShort)
      val m4Nullifier2 = ZkIdentityCrypto.scopeNullifier(m4Sec, scope2H)
      m4Nullifier2 should not equal m4Nullifier1

      val (avl2, pf2) = scope2Avl.recordNullifier(m4Nullifier2).get
      val airdropHash = Blake2b256.hash("PRIVATE_AIRDROP_CLAIM:EPOCH_2".getBytes("UTF-8"))
      val succUse2 = new ErgoBoxCandidate(
        gateBox3.value, tree, h0 + 6, Colls.fromItems(tok(GateNft)),
        Map(R4 -> geColl(prunedRing), R5 -> AvlTreeConstant(avl2), R6 -> gateBox3.additionalRegisters(R6), R7 -> gateBox3.additionalRegisters(R7), R8 -> LongArrayConstant(Array(2L, 2L, 1L)))
      )
      val receipt2 = new ErgoBoxCandidate(
        1_000_000L, p2pkTree(), h0 + 6, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(airdropHash), R5 -> ByteArrayConstant(gateBox3.id))
      )
      val extUse2 = ContextExtension(
        Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(m4Nullifier2)), 2.toByte -> ByteArrayConstant(pf2))
      )
      val (ok2, cost2, sigLen2) = verifySpend(
        gateBox3,
        IndexedSeq(succUse2, receipt2),
        h0 + 6,
        extUse2,
        secrets = Seq(ZkIdentityCrypto.credentialProverSecret(m4Sec, scope2H))
      ).get
      ok2 shouldBe true
      println(f"[CredentialGate Epoch 2 Unlinkable] Proof=${sigLen2}%3d B | BlockCost=$cost2%5d (${cost2 / 10000.0}%.2f%% of 1M, N2 != N1!)")
    }

  // =================================================================================================
  // SUITE 2: WhistleblowerDeadDrop — Bounty-Funded Anonymous Verified-Insider Leak Escrow
  // =================================================================================================
  "WhistleblowerDeadDrop (Anonymous Verified-Insider Leak Bounty)" should
    "deliver an immutable dossier hash & pay 49.995 ERG to an anonymous insider, block outsiders & missing proofs, and allow 0-sig expiry refund" in {
      println("\n=== 2. WHISTLEBLOWER DEAD DROP (8-Insider Ring Leak Escrow + 0-Sig Expiry Refund) ===")
      val (tree, bytes) = ZkIdentityContracts.compileV6(ZkIdentityContracts.WhistleblowerDeadDropScript)
      bytes.length should be < 4096

      val dropScopeH    = ZkIdentityCrypto.deriveNumsGenerator("ERGO_WHISTLEBLOWER_BOUNTY_CASE_2026_09")
      val sponsorTree   = p2pkTree()
      val sponsorHash   = Blake2b256.hash(sponsorTree.bytes)
      val bountyErg     = 50L * OneErg
      val minArchiveFee = 2_000_000L // 0.002 ERG permanent archive receipt
      val maxRefundFee  = 2_000_000L
      val h0            = 2_600_000
      val expiryHeight  = h0 + 10_000L

      val orgSecs = (1 to 8).map(i => new BigInteger(s"${i}718281828459045235360287471352662497757"))
      val orgRing = orgSecs.map(ZkIdentityCrypto.publicKey)

      val dropBox = new ErgoBox(
        bountyErg,
        tree,
        Colls.emptyColl,
        Map(
          R4 -> geColl(orgRing),
          R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(dropScopeH)),
          R6 -> ByteArrayConstant(sponsorHash),
          R7 -> LongArrayConstant(Array(expiryHeight, minArchiveFee, maxRefundFee))
        ),
        DummyTxId,
        0.toShort,
        h0
      )

      // 1) Insider #7 (index 6) submits encrypted dossier commitment hash & claims 49.995 ERG anonymously!
      val insiderSec  = orgSecs(6)
      val insiderKI   = ZkIdentityCrypto.scopeNullifier(insiderSec, dropScopeH)
      val dossierHash = Blake2b256.hash("ENCRYPTED_DOSSIER_IPFS_CID_QmbWqxBEKC3P8tqsKc98xmWNzrzDtRLMiMPL8wBuTGsMnR".getBytes("UTF-8"))
      val freshPayout = p2pkTree()
      val minerFee    = 3_000_000L

      val archiveReceipt = new ErgoBoxCandidate(
        minArchiveFee,
        sponsorTree,
        h0 + 100,
        Colls.emptyColl,
        Map(
          R4 -> ByteArrayConstant(dossierHash),
          R5 -> ByteArrayConstant(dropBox.id),
          R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(insiderKI))
        )
      )
      val whistleblowerPay = new ErgoBoxCandidate(bountyErg - minArchiveFee - minerFee, freshPayout, h0 + 100)
      val extLeak = ContextExtension(
        Map(
          0.toByte -> LongConstant(0L),
          1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(insiderKI))
        )
      )
      val (okLeak, costLeak, sigLenLeak) = verifySpend(
        dropBox,
        IndexedSeq(archiveReceipt, whistleblowerPay),
        h0 + 100,
        extLeak,
        secrets = Seq(ZkIdentityCrypto.credentialProverSecret(insiderSec, dropScopeH))
      ).get
      okLeak shouldBe true
      println(f"[WhistleblowerDeadDrop 1-of-8 Leak] ErgoTree=${bytes.length}%4d B | Proof=${sigLenLeak}%3d B | BlockCost=$costLeak%5d (${costLeak / 10000.0}%.2f%% of 1M)")

      // NEGATIVE 1: Outsider (not in orgRing) tries to claim the 50 ERG leak bounty -> REJECTED!
      val outsiderSec = new BigInteger("99999999999999999999999999999999999999999")
      val outsiderKI  = ZkIdentityCrypto.scopeNullifier(outsiderSec, dropScopeH)
      val outReceipt = new ErgoBoxCandidate(
        minArchiveFee, sponsorTree, h0 + 100, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(dossierHash), R5 -> ByteArrayConstant(dropBox.id), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(outsiderKI)))
      )
      assertRejected(
        verifySpend(
          dropBox,
          IndexedSeq(outReceipt, whistleblowerPay),
          h0 + 100,
          ContextExtension(Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(outsiderKI)))),
          secrets = Seq(ZkIdentityCrypto.credentialProverSecret(outsiderSec, dropScopeH))
        ),
        "Outsider cannot claim insider dead-drop bounty"
      )

      // NEGATIVE 2: Insider tries to drain bounty without delivering 32-byte dossier hash -> REJECTED!
      val emptyReceipt = new ErgoBoxCandidate(
        minArchiveFee, sponsorTree, h0 + 100, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(Array[Byte](1, 2, 3)), R5 -> ByteArrayConstant(dropBox.id), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(insiderKI)))
      )
      assertRejected(
        verifySpend(dropBox, IndexedSeq(emptyReceipt, whistleblowerPay), h0 + 100, extLeak, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(insiderSec, dropScopeH))),
        "Invalid short dossier hash"
      )

      // NEGATIVE 3: Attacker hijacks archive receipt away from sponsorPayHash -> REJECTED!
      val hijackedArchive = new ErgoBoxCandidate(
        minArchiveFee, p2pkTree(), h0 + 100, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(dossierHash), R5 -> ByteArrayConstant(dropBox.id), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(insiderKI)))
      )
      assertRejected(
        verifySpend(dropBox, IndexedSeq(hijackedArchive, whistleblowerPay), h0 + 100, extLeak, secrets = Seq(ZkIdentityCrypto.credentialProverSecret(insiderSec, dropScopeH))),
        "Redirected archive receipt away from sponsor"
      )

      // NEGATIVE 4: Early sponsor clawback before expiryHeight -> REJECTED!
      val refundOut = new ErgoBoxCandidate(
        bountyErg - maxRefundFee, sponsorTree, h0 + 100, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(dropBox.id))
      )
      assertRejected(verifySpend(dropBox, IndexedSeq(refundOut), h0 + 100), "Early sponsor refund before expiry")

      // 2) PERMISSIONLESS SPONSOR EXPIRY REFUND (0 context vars, 0 signatures!)
      val refundAtExpiry = new ErgoBoxCandidate(
        bountyErg - maxRefundFee, sponsorTree, expiryHeight.toInt, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(dropBox.id))
      )
      val (okRef, costRef, sigRef) = verifySpend(dropBox, IndexedSeq(refundAtExpiry), expiryHeight.toInt).get
      okRef shouldBe true
      sigRef shouldBe 0
      println(f"[WhistleblowerDeadDrop Expiry Ref]  Proof=${sigRef}%3d B (0-sig!) | BlockCost=$costRef%4d (${costRef / 10000.0}%.2f%% of 1M)")
    }
}
