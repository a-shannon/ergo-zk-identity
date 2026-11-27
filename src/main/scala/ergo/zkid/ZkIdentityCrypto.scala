package ergo.zkid

import scorex.crypto.authds.{ADKey, ADValue}
import scorex.crypto.authds.avltree.batch.{BatchAVLProver, Insert}
import scorex.crypto.hash.{Blake2b256, Digest32}
import sigma.Extensions.ArrayOps
import sigma.crypto.CryptoConstants
import sigma.crypto.Platform.Ecp
import sigma.data.{AvlTreeData, AvlTreeFlags, CGroupElement, ProveDHTuple}
import sigma.serialization.{GroupElementSerializer, SigmaSerializer}
import sigmastate.crypto.DiffieHellmanTupleProverInput

import java.math.BigInteger
import java.nio.{ByteBuffer, ByteOrder}
import scala.util.Try

/**
  * Zero-SNARK Scoped Anonymous Credential & Whistleblower Cryptography on `secp256k1`.
  *
  * Core construction:
  *   - Each application scope or dead-drop derives a Nothing-Up-My-Sleeve (NUMS) secondary
  *     generator `scopeH = HashToCurve_NUMS(scopeTag)` with unknown `log_G(scopeH)`.
  *   - A credential holder with secret `x` and accredited public key `P = x * G` computes
  *     a deterministic, scope-bound nullifier point `N_scope = x * scopeH`.
  *   - Under Decisional Diffie-Hellman (DDH), `N_scope1 = x * H_1` and `N_scope2 = x * H_2`
  *     are mathematically UNLINKABLE across scopes, while within a single scope `N_scope`
  *     is unique and deterministic (enforced via `AvlTree InsertOnly 0x01`).
  *   - Proof of active credential membership uses Ergo's native Sigma protocol disjunction:
  *       `atLeast(1, activeRing.map(pk => proveDHTuple(G, scopeH, pk, N_scope)))`
  *     No SNARKs, no trusted setup, instant issuer revocation by removing `pk` from `R4`.
  */
object ZkIdentityCrypto {

  val Generator: Ecp = CryptoConstants.dlogGroup.generator

  def be32(v: Int): Array[Byte]  = ByteBuffer.allocate(4).order(ByteOrder.BIG_ENDIAN).putInt(v).array()
  def be64(v: Long): Array[Byte] = ByteBuffer.allocate(8).order(ByteOrder.BIG_ENDIAN).putLong(v).array()

  /**
    * Deterministic Nothing-Up-My-Sleeve (NUMS) Hash-to-Curve on `secp256k1`:
    * Finds the lowest counter `c >= 0` where `0x02 || Blake2b256(scopeTag || be32(c))`
    * decodes to a valid non-identity, non-G curve point.
    */
  def deriveNumsGenerator(scopeTag: String): Ecp = {
    val identity = CryptoConstants.dlogGroup.identity
    var c        = 0
    while (c < 10000) {
      val xBytes = Blake2b256.hash(scopeTag.getBytes("UTF-8") ++ be32(c))
      val comp   = Array(0x02.toByte) ++ xBytes
      val ptOpt  = Try(GroupElementSerializer.parse(SigmaSerializer.startReader(comp))).toOption
      ptOpt match {
        case Some(pt) if pt != identity && pt != Generator => return pt
        case _                                             => c += 1
      }
    }
    throw new IllegalStateException(s"Failed to derive NUMS generator for scope '$scopeTag'")
  }

  def publicKey(secret: BigInteger): Ecp =
    CryptoConstants.dlogGroup.exponentiate(Generator, secret)

  def scopeNullifier(secret: BigInteger, scopeH: Ecp): Ecp =
    CryptoConstants.dlogGroup.exponentiate(scopeH, secret)

  def encodedPoint(p: Ecp): Array[Byte] =
    CGroupElement(p).getEncoded.toArray

  def nullifierKey(nullifierPt: Ecp): Array[Byte] =
    Blake2b256.hash(encodedPoint(nullifierPt))

  def credentialProverSecret(secret: BigInteger, scopeH: Ecp): DiffieHellmanTupleProverInput = {
    val pk = publicKey(secret)
    val nf = scopeNullifier(secret, scopeH)
    DiffieHellmanTupleProverInput(secret, ProveDHTuple(Generator, scopeH, pk, nf))
  }

  def toGroupElem(p: Ecp): CGroupElement = CGroupElement(p)

  /** Canonical 33-byte digest of an empty InsertOnly (0x01) AVL+ tree (key=32B, val=1B). */
  val EmptyInsertOnlyDigest: Array[Byte] = {
    val p = new BatchAVLProver[Digest32, Blake2b256.type](keyLength = 32, valueLengthOpt = Some(1))
    p.digest.toArray
  }

  /**
    * Insert-Only (`0x01`) AVL+ Nullifier Set (`keyLength = 32`, `valueLengthOpt = Some(1)`).
    * Enforces strictly 1 action per credential holder per application scope.
    */
  class ScopeNullifierProver {
    private val prover = new BatchAVLProver[Digest32, Blake2b256.type](keyLength = 32, valueLengthOpt = Some(1))

    def currentTreeData: AvlTreeData =
      AvlTreeData(
        digest = prover.digest.toColl,
        treeFlags = AvlTreeFlags.InsertOnly,
        keyLength = 32,
        valueLengthOpt = Some(1)
      )

    def recordNullifier(nullifierPt: Ecp): Try[(AvlTreeData, Array[Byte])] = Try {
      val key = ADKey @@ nullifierKey(nullifierPt)
      prover.performOneOperation(Insert(key, ADValue @@ Array(1.toByte))).get
      val proof = prover.generateProof()
      (currentTreeData, proof)
    }
  }
}
