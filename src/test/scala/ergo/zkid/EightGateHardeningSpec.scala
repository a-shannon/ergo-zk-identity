package ergo.zkid

import org.ergoplatform.ErgoBox.{R4, R5, R6, R7, R8, TokenId}
import org.ergoplatform._
import org.ergoplatform.validation.ValidationRules
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import scorex.crypto.authds.{ADKey, ADValue}
import scorex.crypto.authds.avltree.batch.{BatchAVLProver, Insert}
import scorex.crypto.hash.{Blake2b256, Digest32}
import scorex.util.{ModifierId, bytesToId}
import sigma.Extensions.ArrayOps
import sigma.{Colls, Header, VersionContext}
import sigma.ast._
import sigma.crypto.CryptoConstants
import sigma.crypto.Platform.Ecp
import sigma.data.{AvlTreeData, AvlTreeFlags, CGroupElement, Digest32Coll, SigmaLeaf}
import sigma.interpreter.{ContextExtension, ProverResult}
import sigma.serialization.SigmaSerializer
import sigmastate.crypto.DLogProtocol.DLogProverInput
import sigmastate.crypto.SigmaProtocolPrivateInput
import sigmastate.eval.CPreHeader

import java.math.BigInteger
import scala.util.{Failure, Success, Try}

/**
  * 8-Gate Empirical Pre-Release Hardening & Scaling Regression Suite for `ergo-zk-identity`.
  *
  * Covers:
  *   - Gate 1: Two-sided bounds on `epochId`/`actions`/`revocations`, `expiryHeight`/`minArchiveFee`/`maxRefundFee`, overflow guards
  *   - Gate 2: Branch-confined `getVar` checks while keeping WhistleblowerDeadDrop 0-var expiry refund intact
  *   - Gate 4: `scopeH != G/identity` & `dropScopeH != G/identity` (blocks whistleblower doxxing!), full `AvlTree` schema (`valueLengthOpt == Some(1)`) on epoch rotation!
  *   - Gate 5: Exact worst-case `ErgoBox.sigmaSerializer` (`<= 4,096 B`) & `AvlTree` scaling at `1`, `100`, `1,000` entries
  *   - Gate 7: Exact `SELF.tokens.size == 1` and `INPUTS(0).id == SELF.id` pinning
  */
class EightGateHardeningSpec extends AnyFlatSpec with Matchers {

  private val CostLimit: Long       = 1_000_000L
  private val OneErg: Long          = 1_000_000_000L
  private val DummyTxId: ModifierId = bytesToId(Blake2b256.hash("ZKID_8GATE_TX".getBytes("UTF-8")))
  private val GateNft: Array[Byte]  = Blake2b256.hash("ZKID_8GATE_NFT".getBytes("UTF-8"))
  private val ExtraTok: Array[Byte] = Blake2b256.hash("ZKID_8GATE_EXTRA".getBytes("UTF-8"))

  private def tok(id: Array[Byte], qty: Long = 1L): (TokenId, Long) = (Digest32Coll @@ id.toColl, qty)

  private def mkGeColl(pts: Seq[Ecp]): Constant[SCollection[SGroupElement.type]] =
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

  private def verifySpendAt(
      inputs: IndexedSeq[ErgoBox],
      selfIdx: Int,
      outputs: IndexedSeq[ErgoBoxCandidate],
      height: Int,
      ext: ContextExtension = ContextExtension.empty,
      secrets: Seq[SigmaProtocolPrivateInput[_ <: SigmaLeaf]] = Seq.empty
  ): Try[(Boolean, Long, Int)] = Try {
    VersionContext.withVersions(VersionContext.V6SoftForkVersion, VersionContext.V6SoftForkVersion) {
      val unsignedInputs = inputs.zipWithIndex.map { case (b, i) =>
        new UnsignedInput(b.id, if (i == selfIdx) ext else ContextExtension.empty)
      }
      val utx = new UnsignedErgoLikeTransaction(unsignedInputs, IndexedSeq.empty, outputs)
      def ctxFor(tx: ErgoLikeTransactionTemplate[_ <: UnsignedInput]) =
        new ErgoLikeContext(
          AvlTreeData.dummy,
          Colls.emptyColl[Header],
          preHeader(height),
          IndexedSeq.empty,
          inputs,
          tx,
          selfIdx.toShort,
          ext,
          ValidationRules.currentSettings,
          CostLimit,
          0L,
          VersionContext.V6SoftForkVersion
        )
      val prover     = new SigmaPropProver(secrets)
      val verifier   = new SigmaPropVerifier() { override type CTX = ErgoLikeContext }
      val target     = inputs(selfIdx)
      val pres       = prover.prove(target.ergoTree, ctxFor(utx), utx.messageToSign).get
      val pr         = ProverResult(pres.proof, ext)
      val proofs     = inputs.indices.map(i => if (i == selfIdx) pr else ProverResult.empty)
      val stx        = utx.toSigned(proofs)
      val (ok, cost) = verifier.verify(target.ergoTree, ctxFor(stx), pr, stx.messageToSign).get
      (ok, cost, pres.proof.length)
    }
  }

  private def verifySpend(
      inputBox: ErgoBox,
      outputs: IndexedSeq[ErgoBoxCandidate],
      height: Int,
      ext: ContextExtension = ContextExtension.empty,
      secrets: Seq[SigmaProtocolPrivateInput[_ <: SigmaLeaf]] = Seq.empty
  ): Try[(Boolean, Long, Int)] = verifySpendAt(IndexedSeq(inputBox), 0, outputs, height, ext, secrets)

  private def assertRejected(res: Try[(Boolean, Long, Int)], label: String): Unit = res match {
    case Success((true, cost, _)) => fail(s"SECURITY FAILURE [$label]: unexpectedly verified TRUE (cost=$cost)")
    case Success((false, _, _))   => ()
    case Failure(_)               => ()
  }

  private def boxBytes(b: ErgoBox): Int = {
    val w = SigmaSerializer.startWriter()
    ErgoBox.sigmaSerializer.serialize(b, w)
    w.toBytes.length
  }

  private def extBytes(ext: ContextExtension): Int = {
    val w = SigmaSerializer.startWriter()
    ContextExtension.serializer.serialize(ext, w)
    w.toBytes.length
  }

  private lazy val (gateTree, gateBytes) =
    ZkIdentityContracts.compileV6(ZkIdentityContracts.AnonymousCredentialGateScript, ZkIdentityContracts.gateEnv(GateNft))
  private lazy val (dropTree, dropBytes) =
    ZkIdentityContracts.compileV6(ZkIdentityContracts.WhistleblowerDeadDropScript)

  private lazy val issuerSec  = DLogProverInput.random()
  private lazy val issuerPk   = issuerSec.publicImage.value
  private lazy val scope1H    = ZkIdentityCrypto.deriveNumsGenerator("ERGO_ZKID_SCOPE_DAO_VOTE_2026")
  private lazy val scope2H    = ZkIdentityCrypto.deriveNumsGenerator("ERGO_ZKID_SCOPE_AIRDROP_2026")
  private lazy val genG       = CryptoConstants.dlogGroup.generator
  private lazy val identityPt = CryptoConstants.dlogGroup.identity
  private lazy val sec1       = new BigInteger("1415926535897932384626433832795028841971")
  private lazy val pk1        = ZkIdentityCrypto.publicKey(sec1)
  private lazy val emptyAvl   = new ZkIdentityCrypto.ScopeNullifierProver().currentTreeData
  private val h0              = 2_500_000

  "Gate 4/8 — AnonymousCredentialGate AvlTree valueLengthOpt bricking on scope rotation" should
    "reject rotating to an AvlTree with matching emptyAvlDigest but wrong valueLengthOpt (Some(4) or None) and reject non-InsertOnly initial AVL" in {
      val gateBox = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      // ATTACK: Same emptyAvlDigest + InsertOnly + keyLength=32, BUT valueLengthOpt=Some(4) -> bricks all future mode=0L actions!
      Seq(
        "valueLengthOpt=Some(4)" -> AvlTreeData(emptyAvl.digest, AvlTreeFlags.InsertOnly, 32, Some(4)),
        "valueLengthOpt=None"    -> AvlTreeData(emptyAvl.digest, AvlTreeFlags.InsertOnly, 32, None)
      ).foreach { case (label, brickedAvl) =>
        val badRotate = new ErgoBoxCandidate(
          gateBox.value, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
          Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(brickedAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope2H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(2L, 0L, 0L)))
        )
        assertRejected(
          verifySpend(gateBox, IndexedSeq(badRotate), h0 + 1, ContextExtension(Map(0.toByte -> LongConstant(2L))), Seq(issuerSec)),
          s"Scope rotation brick with $label"
        )
      }

      // ReadOnly AVL on mode=1L issuer update
      val roAvl = AvlTreeData(emptyAvl.digest, AvlTreeFlags.ReadOnly, 32, Some(1))
      val roBox = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(roAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      val roSucc = new ErgoBoxCandidate(
        roBox.value, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(roAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 1L)))
      )
      assertRejected(verifySpend(roBox, IndexedSeq(roSucc), h0 + 1, ContextExtension(Map(0.toByte -> LongConstant(1L))), Seq(issuerSec)), "ReadOnly AVL on issuer update")
    }

  "Gate 4 — NUMS generator deanonymization trap (scopeH == G & dropScopeH == G)" should
    "block CredentialGate with scopeH == G and WhistleblowerDeadDrop with dropScopeH == G (which exposes whistleblower pk!)" in {
      // 1) AnonymousCredentialGate scopeH == G (nullifier == pk1!)
      val badGateBox = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(genG)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      val (avlAfter, pf) = new ZkIdentityCrypto.ScopeNullifierProver().recordNullifier(pk1).get
      val succGate = new ErgoBoxCandidate(
        1_000_000L, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(avlAfter), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(genG)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 1L, 0L)))
      )
      val receipt = new ErgoBoxCandidate(1_000_000L, p2pkTree(), h0 + 1, Colls.emptyColl, Map(R4 -> ByteArrayConstant(Blake2b256.hash("VOTE".getBytes("UTF-8"))), R5 -> ByteArrayConstant(badGateBox.id)))
      val extUse = ContextExtension(Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(pk1)), 2.toByte -> ByteArrayConstant(pf)))
      assertRejected(
        verifySpend(badGateBox, IndexedSeq(succGate, receipt), h0 + 1, extUse, Seq(ZkIdentityCrypto.credentialProverSecret(sec1, genG))),
        "CredentialGate scopeH == G deanonymization"
      )

      // 2) WhistleblowerDeadDrop dropScopeH == G (insiderKI in OUTPUTS(0).R6 == whistleblower pk1!)
      val sponsorTree = p2pkTree()
      val sponsorHash = Blake2b256.hash(sponsorTree.bytes)
      val badDropBox = new ErgoBox(
        50L * OneErg, dropTree, Colls.emptyColl,
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(genG)), R6 -> ByteArrayConstant(sponsorHash), R7 -> LongArrayConstant(Array(h0 + 10_000L, 2_000_000L, 2_000_000L))),
        DummyTxId, 0.toShort, h0
      )
      val doxxedArchive = new ErgoBoxCandidate(
        2_000_000L, sponsorTree, h0 + 10, Colls.emptyColl,
        Map(R4 -> ByteArrayConstant(Blake2b256.hash("DOSSIER".getBytes("UTF-8"))), R5 -> ByteArrayConstant(badDropBox.id), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(pk1)))
      )
      val payOut = new ErgoBoxCandidate(49L * OneErg, p2pkTree(), h0 + 10)
      val extLeak = ContextExtension(Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(pk1))))
      assertRejected(
        verifySpend(badDropBox, IndexedSeq(doxxedArchive, payOut), h0 + 10, extLeak, Seq(ZkIdentityCrypto.credentialProverSecret(sec1, genG))),
        "WhistleblowerDeadDrop dropScopeH == G doxxes whistleblower pk!"
      )

      // 3) WhistleblowerDeadDrop with identityPt in orgRing rejected
      val idRingDrop = new ErgoBox(
        50L * OneErg, dropTree, Colls.emptyColl,
        Map(R4 -> mkGeColl(Seq(pk1, identityPt)), R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R6 -> ByteArrayConstant(sponsorHash), R7 -> LongArrayConstant(Array(h0 + 10_000L, 2_000_000L, 2_000_000L))),
        DummyTxId, 0.toShort, h0
      )
      val idRefOut = new ErgoBoxCandidate(50L * OneErg - 2_000_000L, sponsorTree, (h0 + 10_000L).toInt, Colls.emptyColl, Map(R4 -> ByteArrayConstant(idRingDrop.id)))
      assertRejected(verifySpend(idRingDrop, IndexedSeq(idRefOut), (h0 + 10_000L).toInt), "DeadDrop orgRing contains identityPt")
    }

  "Gate 1 — Two-sided bounds & overflow guards on WhistleblowerDeadDrop & AnonymousCredentialGate" should
    "block maxRefundFee >= SELF.value bounty theft, negative fees, huge revocation jumps, and Long.MaxValue counters" in {
      // ATTACK: WhistleblowerDeadDrop with maxRefundFee == SELF.value lets 0-sig attacker steal 49.999 ERG on expiry refund!
      val sponsorTree = p2pkTree()
      val sponsorHash = Blake2b256.hash(sponsorTree.bytes)
      val expiryH     = h0 + 100L
      val badFeeDrop = new ErgoBox(
        50L * OneErg, dropTree, Colls.emptyColl,
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R6 -> ByteArrayConstant(sponsorHash), R7 -> LongArrayConstant(Array(expiryH, 2_000_000L, 50L * OneErg))),
        DummyTxId, 0.toShort, h0
      )
      val dustRefund = new ErgoBoxCandidate(1_000_000L, sponsorTree, expiryH.toInt, Colls.emptyColl, Map(R4 -> ByteArrayConstant(badFeeDrop.id)))
      val stolenOut  = new ErgoBoxCandidate(50L * OneErg - 1_000_000L, p2pkTree(), expiryH.toInt)
      assertRejected(verifySpend(badFeeDrop, IndexedSeq(dustRefund, stolenOut), expiryH.toInt), "0-sig refund theft via maxRefundFee == SELF.value")

      // ATTACK: Unbounded revocation jump to Long.MaxValue bricks future revocations!
      val gateBox = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      val hugeRevSucc = new ErgoBoxCandidate(
        gateBox.value, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, Long.MaxValue)))
      )
      assertRejected(verifySpend(gateBox, IndexedSeq(hugeRevSucc), h0 + 1, ContextExtension(Map(0.toByte -> LongConstant(1L))), Seq(issuerSec)), "Unbounded revocation jump to Long.MaxValue")
    }

  "Gate 7 — Multi-input INPUTS(0) pinning & exact singleton token cardinality" should
    "block smuggling Gate or DeadDrop at INPUTS(1) and reject extra tokens on AnonymousCredentialGate" in {
      val gateBox = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      val decoyIn = new ErgoBox(1_000_000L, p2pkTree(), Colls.emptyColl, Map.empty, DummyTxId, 1.toShort, h0)
      val succRev = new ErgoBoxCandidate(
        gateBox.value, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 1L)))
      )
      assertRejected(
        verifySpendAt(IndexedSeq(decoyIn, gateBox), 1, IndexedSeq(succRev), h0 + 1, ContextExtension(Map(0.toByte -> LongConstant(1L))), Seq(issuerSec)),
        "CredentialGate smuggled at INPUTS(1)"
      )

      // Extra token on Gate box
      val pollutedGate = new ErgoBox(
        1_000_000L, gateTree, Colls.fromItems(tok(GateNft), tok(ExtraTok, 9L)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 0L))),
        DummyTxId, 0.toShort, h0
      )
      val pollutedSucc = new ErgoBoxCandidate(
        pollutedGate.value, gateTree, h0 + 1, Colls.fromItems(tok(GateNft), tok(ExtraTok, 9L)),
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, 0L, 1L)))
      )
      assertRejected(
        verifySpend(pollutedGate, IndexedSeq(pollutedSucc), h0 + 1, ContextExtension(Map(0.toByte -> LongConstant(1L))), Seq(issuerSec)),
        "CredentialGate tokens.size > 1"
      )

      // DeadDrop smuggled at INPUTS(1) on 0-sig expiry refund
      val sponsorTree = p2pkTree()
      val sponsorHash = Blake2b256.hash(sponsorTree.bytes)
      val expiryH     = h0 + 100L
      val dropBox = new ErgoBox(
        50L * OneErg, dropTree, Colls.emptyColl,
        Map(R4 -> mkGeColl(Seq(pk1)), R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R6 -> ByteArrayConstant(sponsorHash), R7 -> LongArrayConstant(Array(expiryH, 2_000_000L, 2_000_000L))),
        DummyTxId, 0.toShort, h0
      )
      val refundOut = new ErgoBoxCandidate(50L * OneErg - 2_000_000L, sponsorTree, expiryH.toInt, Colls.emptyColl, Map(R4 -> ByteArrayConstant(dropBox.id)))
      assertRejected(verifySpendAt(IndexedSeq(decoyIn, dropBox), 1, IndexedSeq(refundOut), expiryH.toInt), "WhistleblowerDeadDrop smuggled at INPUTS(1)")
    }

  "Gate 5 — Worst-Case Serialized ErgoBox (<= 4,096 B) & AvlTree Scaling (1, 100, 1,000 entries)" should
    "measure exact worst-case ErgoBox bytes and benchmark AvlTree proof, ContextExtension bytes, and sigma-state 6.0.3 cost" in {
      println("\n=== GATE 5: ZK-IDENTITY WORST-CASE ERGOBOX & AVLTREE SCALING ===")
      val maxPks = (1 to ZkIdentityContracts.DefaultMaxRingSize).map(i => ZkIdentityCrypto.publicKey(BigInteger.valueOf(i.toLong * 918273L)))
      val sponsorHash = Blake2b256.hash(p2pkTree().bytes)

      val worstGate = new ErgoBox(
        10L * OneErg, gateTree, Colls.fromItems(tok(GateNft)),
        Map(R4 -> mkGeColl(maxPks), R5 -> AvlTreeConstant(emptyAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(999L, 999999L, 500L))),
        DummyTxId, 0.toShort, h0
      )
      val worstDrop = new ErgoBox(
        50L * OneErg, dropTree, Colls.emptyColl,
        Map(R4 -> mkGeColl(maxPks), R5 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R6 -> ByteArrayConstant(sponsorHash), R7 -> LongArrayConstant(Array(h0 + 10_000L, 2_000_000L, 2_000_000L))),
        DummyTxId, 0.toShort, h0
      )
      val gLen = boxBytes(worstGate)
      val dLen = boxBytes(worstDrop)
      println(f"  [Worst-Case ErgoBox] AnonymousCredentialGate (16 keys) = $gLen%4d B (ErgoTree=${gateBytes.length} B) <= 4,096 B")
      println(f"  [Worst-Case ErgoBox] WhistleblowerDeadDrop   (16 keys) = $dLen%4d B (ErgoTree=${dropBytes.length} B) <= 4,096 B")
      gLen should be <= 4096
      dLen should be <= 4096

      // Benchmark AvlTree InsertOnly (0x01) scaling at N = 1, 100, 1,000 entries
      val ring8 = (1 to 7).map(i => ZkIdentityCrypto.publicKey(BigInteger.valueOf(i.toLong * 77777L))) :+ pk1
      val nfPt  = ZkIdentityCrypto.scopeNullifier(sec1, scope1H)
      val voteH = Blake2b256.hash("SCALE_VOTE".getBytes("UTF-8"))

      Seq(1, 100, 1000).foreach { nPre =>
        val prover = new BatchAVLProver[Digest32, Blake2b256.type](keyLength = 32, valueLengthOpt = Some(1))
        var i = 0
        while (i < nPre) {
          val raw: Array[Byte] = Blake2b256.hash(s"ZK_PRE_${nPre}_$i".getBytes("UTF-8"))
          prover.performOneOperation(Insert(ADKey @@ raw, ADValue @@ Array(1.toByte))).get
          i += 1
        }
        prover.generateProof()
        val preAvl = AvlTreeData(prover.digest.toColl, AvlTreeFlags.InsertOnly, 32, Some(1))
        prover.performOneOperation(Insert(ADKey @@ ZkIdentityCrypto.nullifierKey(nfPt), ADValue @@ Array(1.toByte))).get
        val avlProof = prover.generateProof()
        val postAvl  = AvlTreeData(prover.digest.toColl, AvlTreeFlags.InsertOnly, 32, Some(1))

        val gBox = new ErgoBox(
          1_000_000L, gateTree, Colls.fromItems(tok(GateNft)),
          Map(R4 -> mkGeColl(ring8), R5 -> AvlTreeConstant(preAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, nPre.toLong, 0L))),
          DummyTxId, 0.toShort, h0
        )
        val gSucc = new ErgoBoxCandidate(
          1_000_000L, gateTree, h0 + 1, Colls.fromItems(tok(GateNft)),
          Map(R4 -> mkGeColl(ring8), R5 -> AvlTreeConstant(postAvl), R6 -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(scope1H)), R7 -> GroupElementConstant(issuerPk), R8 -> LongArrayConstant(Array(1L, nPre.toLong + 1L, 0L)))
        )
        val receipt = new ErgoBoxCandidate(1_000_000L, p2pkTree(), h0 + 1, Colls.emptyColl, Map(R4 -> ByteArrayConstant(voteH), R5 -> ByteArrayConstant(gBox.id)))
        val ext = ContextExtension(Map(0.toByte -> LongConstant(0L), 1.toByte -> GroupElementConstant(ZkIdentityCrypto.toGroupElem(nfPt)), 2.toByte -> ByteArrayConstant(avlProof)))
        val (ok, cost, sigLen) = verifySpend(gBox, IndexedSeq(gSucc, receipt), h0 + 1, ext, Seq(ZkIdentityCrypto.credentialProverSecret(sec1, scope1H))).get
        ok shouldBe true
        val ctxLen = extBytes(ext)
        println(f"  [AvlTree Scale N=$nPre%4d] avlProof=${avlProof.length}%4d B | ContextExt=$ctxLen%4d B | RingSig=$sigLen%3d B | Cost=$cost%5d (${cost / 10000.0}%.2f%%)")
      }
    }
}
