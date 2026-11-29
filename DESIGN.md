# Architecture & Cryptographic Design — Ergo ZK Identity

## 1. Zero-SNARK Scoped Nullifiers via NUMS `proveDHTuple`

Traditional anonymous credential protocols (Semaphore, Rate-Limiting Nullifiers) rely on arithmetic circuits and SNARK verifiers. On Ergo, the exact same cryptographic primitive compiles directly into native Sigma protocols over `secp256k1`:

1. **Accredited Identity Keypair:** Holder `i` generates secret scalar `x_i` and registers public key `P_i = x_i · G`.
2. **Nothing-Up-My-Sleeve (NUMS) Scope Generator:** For each application scope or dead-drop tag `S` (e.g. `"ERGO_ZKID_SCOPE_DAO_VOTE_2026"`), `ZkIdentityCrypto.deriveNumsGenerator(S)` finds the lowest counter `c >= 0` such that `0x02 || Blake2b256(S || be32(c))` decodes to a valid non-identity, non-`G` point `scopeH` on `secp256k1`. Because nobody knows `log_G(scopeH)`, nobody can correlate discrete logs across generators.
3. **Deterministic Scoped Nullifier:** Holder `i` derives `N_{i,S} = x_i · scopeH`.
4. **Native 1-of-N Disjunction:** The contract enforces:
   ```scala
   atLeast(1, activeRing.map({ (pk: GroupElement) =>
     proveDHTuple(groupGenerator, scopeH, pk, nullifierPt)
   }))
   ```
   - **Soundness:** A prover can satisfy `proveDHTuple(G, scopeH, P_i, N)` only if they know `x_i` such that `P_i = x_i · G` AND `N = x_i · scopeH`.
   - **Zero-Knowledge Anonymity:** Sigma protocol OR-composition simulates the `n - 1` non-held branches, hiding which `P_i` in `activeRing` was used (`56 B` per ring member -> `448 B` for 1-of-8).
   - **Unlinkability Across Scopes:** Given `(G, H_1, H_2, x·G, x·H_1, x·H_2)`, linking `x·H_1` to `x·H_2` reduces directly to Decisional Diffie-Hellman (DDH) on `secp256k1`.

---

## 2. `AnonymousCredentialGate` (`953 B`) State Machine

| Register / Token | Type | Meaning |
| :--- | :--- | :--- |
| `tokens(0)` | `(gateNftId, 1L)` | Singleton identity token preserving box continuity |
| `R4` | `Coll[GroupElement]` | Currently active accredited member public keys (`<= maxRingSize`) |
| `R5` | `AvlTree` (`InsertOnly 0x01`) | Spent scoped nullifiers (`key = Blake2b256(N.getEncoded)`, `val = 0x01`) |
| `R6` | `GroupElement` | Active NUMS generator `scopeH` |
| `R7` | `GroupElement` | Accredited `issuerPk` |
| `R8` | `Coll[Long]` | `Coll(epochId, verifiedActions, totalRevocations)` |

### Security Invariants
- **Strict 1-Action-Per-Scope:** `R5` uses `AvlTreeFlags.InsertOnly (0x01)`. Duplicate insertion of `Blake2b256(N.getEncoded)` fails at the AVL+ verifier layer.
- **Anti-Double-Satisfaction:** Every `mode == 0L` credential proof requires an explicit receipt output `OUTPUTS(1)` with a 32-byte `R4` payload hash and `R5 == SELF.id`, preventing a single transaction from reusing one receipt across two credential gates.
- **Instant Cryptographic Revocation (`mode == 1L`):** `proveDlog(issuerPk)` updates `R4` while **strictly preserving `R5` and `R6`** (the issuer cannot erase used nullifiers mid-epoch). Removing a compromised `pk` immediately blocks that key from forming any future `proveDHTuple` proof.
- **Canonical Empty-Tree Scope Rotation (`mode == 2L`):** Rotating to a fresh `nextScopeH != scopeH` requires `nextTree.digest == emptyAvlDigest && nextTree.enabledOperations == 1 && nextTree.keyLength == 32 && nextTree.valueLengthOpt.getOrElse(0) == 1`, preventing both pre-poisoned nullifiers and `valueLengthOpt` schema-mismatch bricking.

---

## 3. `WhistleblowerDeadDrop` (`469 B`) Escrow

| Register | Type | Meaning |
| :--- | :--- | :--- |
| `R4` | `Coll[GroupElement]` | Published organization insider ring (`P_1 .. P_n`) |
| `R5` | `GroupElement` | Dead-drop unique NUMS generator `dropScopeH` |
| `R6` | `Coll[Byte]` | `blake2b256(sponsorPropBytes)` |
| `R7` | `Coll[Long]` | `Coll(expiryHeight, minArchiveFee, maxRefundMinerFee)` |

### Execution Paths
- **Branch 0 (`mode == 0L`, `HEIGHT < expiryHeight`):** An anonymous verified insider proves `atLeast(1, orgRing.map(pk => proveDHTuple(G, dropScopeH, pk, insiderKI)))`, delivers an immutable archive anchor box (`OUTPUTS(0)`) to `sponsorPayHash` carrying `R4 = 32B leakDossierHash`, `R5 = SELF.id`, and `R6 = insiderKI`, and routes the remaining ERG bounty to **any** fresh destination address (`OUTPUTS(1)`).
- **Branch 1 (`mode == 1L`, `HEIGHT >= expiryHeight`, default when `var 0` omitted):** Permissionless sponsor refund with **zero context variables and zero signatures** (`204` BlockCost = `0.02%`), enforcing `OUTPUTS(0).value >= SELF.value - maxRefundMinerFee`, `sponsorPayHash`, and `R4 == SELF.id`.

---

## 4. Honest Limitations & Ring Sizing

- **Ring Size Bound:** Native Sigma OR-proof size and evaluation cost scale linearly (`56 B` and `~750` cost units per ring key). Rings of `4`–`32` members fit comfortably under `2%` of an Ergo block (`1M` cost limit); larger anonymity sets (`1000+` members) should shard credentials across epoch cohorts or combine with Merkle/SNARK accumulators.
- **Off-Chain Dossier Encryption:** `WhistleblowerDeadDrop` anchors a 32-byte commitment hash (`R4`) on-chain; the actual dossier ciphertext (e.g., encrypted to the sponsor's public key and pinned to IPFS/Arweave) is transferred out-of-band.
