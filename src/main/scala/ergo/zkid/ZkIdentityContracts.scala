package ergo.zkid

import org.ergoplatform.ErgoAddressEncoder
import sigma.Extensions.ArrayOps
import sigma.VersionContext
import sigma.ast.ErgoTree
import sigma.ast.syntax._
import sigma.compiler.SigmaCompiler
import sigma.compiler.ir.CompiletimeIRContext
import sigma.data.CAnyValue
import sigma.serialization.ErgoTreeSerializer
import sigmastate.interpreter.Interpreter.ScriptEnv

/**
  * Zero-SNARK Privacy-Preserving Identity & Verified-Insider Primitives on Ergo Sigma v6 (`treeVersion = 3`).
  *
  * Two plain-purpose reference contracts:
  *   1. `AnonymousCredentialGateScript`:
  *        Revocable anonymous membership credentials with per-scope unlinkable nullifiers.
  *        - Active holders prove membership via native 1-of-N `proveDHTuple(G, scopeH, pk, nullifierPt)`.
  *        - `AvlTree InsertOnly (0x01)` enforces strictly 1 verified action per holder per scope.
  *        - Accredited issuer (`issuerPk`) can add/revoke keys instantly or rotate to a fresh NUMS
  *          `scopeH` epoch (resetting the nullifier tree to canonical `emptyAvlDigest` while keeping
  *          every member's new nullifier mathematically unlinkable to prior epochs!).
  *   2. `WhistleblowerDeadDropScript`:
  *        Bounty-funded anonymous verified-insider leak escrow.
  *        - Sponsor locks ERG bounty against an organization's published member ring (`R4`) and unique
  *          NUMS generator (`R5`).
  *        - Any verified insider submits a 32-byte encrypted dossier commitment hash (`OUTPUTS(0).R4`)
  *          bound to `SELF.id` (`OUTPUTS(0).R5`), proves insider status in zero knowledge without
  *          revealing which employee leaked, and routes the ERG bounty to any fresh payout address!
  *        - Unclaimed bounties refund permissionlessly to the sponsor after `expiryHeight` (0 vars, 0 sigs).
  */
object ZkIdentityContracts {

  val DefaultMaxRingSize: Int = 16

  def compileV6(source: String, env: ScriptEnv = Map.empty): (ErgoTree, Array[Byte]) = {
    VersionContext.withVersions(VersionContext.V6SoftForkVersion, VersionContext.V6SoftForkVersion) {
      implicit val IR: CompiletimeIRContext = new CompiletimeIRContext
      val compiler = SigmaCompiler(ErgoAddressEncoder.MainnetNetworkPrefix)
      val compiled = compiler.compile(env, source)
      val prop     = compiled.buildTree.asSigmaProp
      val header   = ErgoTree.headerWithVersion(ErgoTree.ConstantSegregationHeader, VersionContext.V6SoftForkVersion)
      val tree     = ErgoTree.fromProposition(header, prop)
      val bytes    = ErgoTreeSerializer.DefaultSerializer.serializeErgoTree(tree)
      (tree, bytes)
    }
  }

  def p2sAddress(tree: ErgoTree, mainnet: Boolean): String = {
    val prefix = if (mainnet) ErgoAddressEncoder.MainnetNetworkPrefix else ErgoAddressEncoder.TestnetNetworkPrefix
    ErgoAddressEncoder(prefix).fromProposition(tree).get.toString
  }

  // =================================================================================================
  // 1. ANONYMOUS CREDENTIAL GATE (Revocable Zero-SNARK Credentials + Unlinkable Scoped Nullifiers)
  // =================================================================================================
  val AnonymousCredentialGateScript: String =
    """{
      |  // tokens(0): (gateNftId, 1L) — strictly singleton (`tokens.size == 1`), pinned at `INPUTS(0)`
      |  // R4: Coll[GroupElement] — currently active accredited member public keys (<= maxRingSize)
      |  // R5: AvlTree (InsertOnly 0x01, key=32B blake2b256(nullifierPt.getEncoded), val=1B 0x01)
      |  // R6: GroupElement — NUMS generator `scopeH` (!= identity, != G) for active scope/epoch
      |  // R7: GroupElement — accredited `issuerPk` (!= identity)
      |  // R8: Coll(epochId, verifiedActions, totalRevocations)
      |  val hasNft      = SELF.tokens.size == 1 && SELF.tokens(0)._1 == gateNftId && SELF.tokens(0)._2 == 1L
      |  val pinnedIn0   = INPUTS(0).id == SELF.id
      |  val activeRing  = SELF.R4[Coll[GroupElement]].get
      |  val nullifiers  = SELF.R5[AvlTree].get
      |  val scopeH      = SELF.R6[GroupElement].get
      |  val issuerPk    = SELF.R7[GroupElement].get
      |  val meta        = SELF.R8[Coll[Long]].get
      |  val identityPt  = groupGenerator.exp(0.toBigInt)
      |
      |  val epochId     = meta(0)
      |  val actions     = meta(1)
      |  val revocations = meta(2)
      |  val maxCounter  = 1000000000000L
      |  val avlOk       = nullifiers.enabledOperations == 1.toByte && nullifiers.keyLength == 32 && nullifiers.valueLengthOpt.getOrElse(0) == 1
      |  val keysOk      = scopeH != identityPt && scopeH != groupGenerator && issuerPk != identityPt
      |  val metaOk      =
      |    meta.size == 3 &&
      |    epochId >= 0L && epochId < maxCounter &&
      |    actions >= 0L && actions < maxCounter &&
      |    revocations >= 0L && revocations < maxCounter
      |
      |  val stateOk     = hasNft && pinnedIn0 && avlOk && keysOk && metaOk && OUTPUTS.size >= 1
      |  val succ        = OUTPUTS(0)
      |  val succCoreOk  =
      |    stateOk &&
      |    succ.propositionBytes == SELF.propositionBytes &&
      |    succ.tokens == SELF.tokens &&
      |    succ.value >= SELF.value &&
      |    succ.R4[Coll[GroupElement]].isDefined &&
      |    succ.R5[AvlTree].isDefined &&
      |    succ.R6[GroupElement].isDefined &&
      |    succ.R7[GroupElement].isDefined &&
      |    succ.R7[GroupElement].get == issuerPk &&
      |    succ.R8[Coll[Long]].isDefined
      |
      |  val mode        = getVar[Long](0).getOrElse(-1L)
      |  val nfOpt       = getVar[GroupElement](1)
      |  val nullifierPt = nfOpt.getOrElse(identityPt)
      |
      |  // Branch 0: Anonymous Scoped Credential Verification (1-of-N proveDHTuple + InsertOnly AVL+ + R4/R5 Receipt)
      |  val useStateOk = if (succCoreOk && mode == 0L && nfOpt.isDefined && activeRing.size >= 1 && OUTPUTS.size >= 2) {
      |    val proofOpt   = getVar[Coll[Byte]](2)
      |    val receiptOut = OUTPUTS(1)
      |    val payloadOpt = receiptOut.R4[Coll[Byte]]
      |    val boundOpt   = receiptOut.R5[Coll[Byte]]
      |    if (proofOpt.isDefined && payloadOpt.isDefined && boundOpt.isDefined) {
      |      val paramsOk = nullifierPt != identityPt && payloadOpt.get.size == 32 && boundOpt.get == SELF.id
      |      if (paramsOk) {
      |        val nfKey     = blake2b256(nullifierPt.getEncoded)
      |        val nextTreeO = nullifiers.insert(Coll((nfKey, Coll(1.toByte))), proofOpt.get)
      |        nextTreeO.isDefined &&
      |        succ.R4[Coll[GroupElement]].get == activeRing &&
      |        succ.R5[AvlTree].get == nextTreeO.get &&
      |        succ.R6[GroupElement].get == scopeH &&
      |        succ.R8[Coll[Long]].get == Coll(epochId, actions + 1L, revocations)
      |      } else false
      |    } else false
      |  } else false
      |
      |  val holderRingProp =
      |    if (useStateOk) {
      |      atLeast(1, activeRing.map({ (pk: GroupElement) =>
      |        proveDHTuple(groupGenerator, scopeH, pk, nullifierPt)
      |      }))
      |    } else sigmaProp(false)
      |
      |  // Branch 1: Accredited Issuer Adds or Instantly Revokes Members (preserves current nullifier set!)
      |  val issuerUpdateOk = if (succCoreOk && mode == 1L) {
      |    val nextRing = succ.R4[Coll[GroupElement]].get
      |    val nextMeta = succ.R8[Coll[Long]].get
      |    nextRing.size <= maxRingSize &&
      |    !(nextRing.exists({ (p: GroupElement) => p == identityPt })) &&
      |    succ.R5[AvlTree].get == nullifiers &&
      |    succ.R6[GroupElement].get == scopeH &&
      |    nextMeta.size == 3 &&
      |    nextMeta(0) == epochId &&
      |    nextMeta(1) == actions &&
      |    nextMeta(2) >= revocations &&
      |    nextMeta(2) <= revocations + maxRingSize.toLong
      |  } else false
      |
      |  // Branch 2: Accredited Issuer Rotates to a Fresh Unlinkable Scope Epoch (enforces full canonical empty AVL+ schema!)
      |  val issuerRotateOk = if (succCoreOk && mode == 2L) {
      |    val nextTree   = succ.R5[AvlTree].get
      |    val nextScopeH = succ.R6[GroupElement].get
      |    nextScopeH != scopeH &&
      |    nextScopeH != identityPt &&
      |    nextScopeH != groupGenerator &&
      |    succ.R4[Coll[GroupElement]].get == activeRing &&
      |    nextTree.digest == emptyAvlDigest &&
      |    nextTree.enabledOperations == 1.toByte &&
      |    nextTree.keyLength == 32 &&
      |    nextTree.valueLengthOpt.getOrElse(0) == 1 &&
      |    succ.R8[Coll[Long]].get == Coll(epochId + 1L, actions, revocations)
      |  } else false
      |
      |  holderRingProp || (sigmaProp(issuerUpdateOk || issuerRotateOk) && proveDlog(issuerPk))
      |}""".stripMargin

  // =================================================================================================
  // 2. WHISTLEBLOWER DEAD DROP (Bounty-Funded Anonymous Verified-Insider Leak Escrow)
  // =================================================================================================
  val WhistleblowerDeadDropScript: String =
    """{
      |  // R4: Coll[GroupElement] — published organization member ring (1..32 verified insiders, non-identity)
      |  // R5: GroupElement — unique NUMS generator `dropScopeH` (!= identity, != G) for this dead-drop bounty
      |  // R6: Coll[Byte] — `sponsorPayHash` = 32B blake2b256(sponsorPropBytes)
      |  // R7: Coll(expiryHeight, minArchiveFee, maxRefundMinerFee)
      |  val orgRing        = SELF.R4[Coll[GroupElement]].get
      |  val dropScopeH     = SELF.R5[GroupElement].get
      |  val sponsorPayHash = SELF.R6[Coll[Byte]].get
      |  val cfg            = SELF.R7[Coll[Long]].get
      |  val identityPt     = groupGenerator.exp(0.toBigInt)
      |
      |  val pinnedIn0      = INPUTS(0).id == SELF.id
      |  val expiryHeight   = cfg(0)
      |  val minArchiveFee  = cfg(1)
      |  val maxRefundFee   = cfg(2)
      |  val cfgOk          =
      |    pinnedIn0 &&
      |    cfg.size == 3 &&
      |    sponsorPayHash.size == 32 &&
      |    dropScopeH != identityPt && dropScopeH != groupGenerator &&
      |    orgRing.size >= 1 && orgRing.size <= 32 &&
      |    !(orgRing.exists({ (p: GroupElement) => p == identityPt })) &&
      |    expiryHeight > 0L && expiryHeight <= 1000000000L &&
      |    minArchiveFee >= 100000L && minArchiveFee < SELF.value &&
      |    maxRefundFee >= 0L && maxRefundFee < SELF.value && maxRefundFee <= 100000000L &&
      |    OUTPUTS.size >= 1
      |
      |  val mode           = getVar[Long](0).getOrElse(1L)
      |  val kiOpt          = getVar[GroupElement](1)
      |  val insiderKI      = kiOpt.getOrElse(identityPt)
      |
      |  // Branch 0: Anonymous Verified-Insider Leak Submission & Bounty Claim
      |  //   OUTPUTS(0): immutable leak commitment anchor delivered to sponsorPayHash
      |  //               R4 = 32B leakDossierHash, R5 = SELF.id (anti-double-satisfaction), R6 = insiderKeyImage
      |  //   OUTPUTS(1): whistleblower bounty payout to ANY fresh address (no link to org identity!)
      |  val leakStateOk = if (cfgOk && mode == 0L && kiOpt.isDefined && HEIGHT.toLong < expiryHeight && OUTPUTS.size >= 2) {
      |    val archiveOut = OUTPUTS(0)
      |    val dOpt       = archiveOut.R4[Coll[Byte]]
      |    val bOpt       = archiveOut.R5[Coll[Byte]]
      |    val tOpt       = archiveOut.R6[GroupElement]
      |    insiderKI != identityPt &&
      |    archiveOut.value >= minArchiveFee &&
      |    blake2b256(archiveOut.propositionBytes) == sponsorPayHash &&
      |    dOpt.isDefined && dOpt.get.size == 32 &&
      |    bOpt.isDefined && bOpt.get == SELF.id &&
      |    tOpt.isDefined && tOpt.get == insiderKI
      |  } else false
      |
      |  val insiderRingProp =
      |    if (leakStateOk) {
      |      atLeast(1, orgRing.map({ (pk: GroupElement) =>
      |        proveDHTuple(groupGenerator, dropScopeH, pk, insiderKI)
      |      }))
      |    } else sigmaProp(false)
      |
      |  // Branch 1: Permissionless Sponsor Expiry Refund (0 context vars, 0 signatures needed!)
      |  val isRefund = if (cfgOk && mode == 1L && HEIGHT.toLong >= expiryHeight) {
      |    val refundOut = OUTPUTS(0)
      |    refundOut.value >= SELF.value - maxRefundFee &&
      |    blake2b256(refundOut.propositionBytes) == sponsorPayHash &&
      |    refundOut.R4[Coll[Byte]].isDefined &&
      |    refundOut.R4[Coll[Byte]].get == SELF.id
      |  } else false
      |
      |  insiderRingProp || sigmaProp(isRefund)
      |}""".stripMargin

  def gateEnv(
      gateNftId: Array[Byte],
      maxRingSize: Int = DefaultMaxRingSize,
      emptyAvlDigest: Array[Byte] = ZkIdentityCrypto.EmptyInsertOnlyDigest
  ): ScriptEnv =
    Map(
      "gateNftId"      -> CAnyValue(gateNftId.toColl),
      "maxRingSize"    -> CAnyValue(maxRingSize),
      "emptyAvlDigest" -> CAnyValue(emptyAvlDigest.toColl)
    )
}
