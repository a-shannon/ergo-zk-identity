# Ergo ZK Identity — Revocable Zero-SNARK Anonymous Credentials & Whistleblower Dead Drop (Sigma v6)

[![CI](https://github.com/a-shannon/ergo-zk-identity/actions/workflows/ci.yml/badge.svg)](https://github.com/a-shannon/ergo-zk-identity/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Live Interactive Lab:** [https://a-shannon.github.io/ergo-zk-identity/](https://a-shannon.github.io/ergo-zk-identity/)

Zero-SNARK, zero-trusted-setup privacy-preserving identity primitives built natively on **Ergo Sigma v6 (`treeVersion = 3`)** using `atLeast(1, ring.map(proveDHTuple))`, Nothing-Up-My-Sleeve (NUMS) domain-separated generators, and `AvlTree InsertOnly (0x01)` nullifiers.

Both reference contracts are verified **100% byte-for-byte** against the official Ergo v6 reference node (`ergo-6.0.3.jar`).

---

## Why This Matters (Plain English)

Most blockchains need heavyweight zk-SNARK circuits (Semaphore / WorldID / Polygon ID) with trusted setups and expensive pairing precompiles just to prove *"I am a verified member of group X, I haven't been revoked, and I haven't acted twice in this vote/airdrop — without telling you who I am."*

On **Ergo**, Sigma protocols are built directly into consensus. By pairing a per-scope NUMS secondary generator `scopeH` (where nobody knows `log_G(scopeH)`) with Ergo's native `proveDHTuple(G, scopeH, pk, nullifierPt)` disjunction and an `InsertOnly` AVL+ tree:
- **Zero SNARKs & Zero Trusted Setup** — pure `secp256k1` Sigma proofs (`448 B` for a 1-of-8 ring).
- **Scoped & Unlinkable Across Apps/Epochs** — the same user produces `N_1 = x · H_1` in Epoch 1 and `N_2 = x · H_2` in Epoch 2, mathematically unlinkable under Decisional Diffie-Hellman (DDH).
- **Strictly 1 Action Per Scope** — `AvlTree InsertOnly (0x01)` rejects any replay of `blake2b256(N_scope)` inside the same scope.
- **Instant Cryptographic Revocation** — removing a compromised key from `R4` immediately invalidates future proofs without exposing historical actions.

---

## Contracts & Measured Benchmarks (`sigma-state 6.0.3`)

| Contract | Purpose | ErgoTree Size | Worst-Case `ErgoBox` | Measured Execution Cost (1M Block Limit) |
| :--- | :--- | :---: | :---: | :--- |
| **`AnonymousCredentialGate`** | Singleton revocable credential ring (`R4`), `InsertOnly (0x01)` AVL+ scoped nullifiers (`R5`, full schema `keyLen=32, valLen=Some(1)`), non-`G`/non-identity NUMS `scopeH` (`R6`), accredited `issuerPk` (`R7`), `INPUTS(0)` pinning, and epoch rotation enforcing full canonical empty AVL+ schema. | **953 B** | **1,675 B** (`<= 4,096 B`) | **6,388** (`0.64%`, `448 B` 1-of-8 proof) · Revoke: **1,052** (`0.11%`) · Scope Rotate: **957** (`0.10%`) · Epoch 2 Unlinkable (1-of-7): **5,669** (`0.57%`, `392 B` proof) |
| **`WhistleblowerDeadDrop`** | Bounty-funded anonymous verified-insider leak escrow. Any verified member of an organization's non-identity ring (`R4`) with non-`G`/non-identity `dropScopeH` commits a 32-byte encrypted dossier hash (`R4`) + `SELF.id` receipt (`R5`) + insider key-image (`R6`) to the sponsor's archive inbox (`OUTPUTS(0)`) and routes the ERG bounty to any fresh address (`OUTPUTS(1)`). Permissionless 0-sig sponsor refund after `expiryHeight` with bounded `maxRefundFee < SELF.value`. | **469 B** | **1,126 B** (`<= 4,096 B`) | **6,301** (`0.63%`, `448 B` 1-of-8 proof) · Expiry Refund: **483** (`0.05%`, **0 B proof / 0 sigs!**) |

> **8-Gate Hardening & Scaling Benchmarks:**
> - **AST Verification (`ErgoTreeAstAnalyzer`):** `0 ERROR(s)` across both compiled contracts (`7/7` tests passing).
> - **`AvlTree` Scaling (1-of-8 `AnonymousCredentialGate` Action):** `N=1`: `102 B` proof / `144 B` ContextExt / `6,388` cost (`0.64%`); `N=100`: `306 B` proof / `349 B` ContextExt / `6,401` cost (`0.64%`); `N=1,000`: `443 B` proof / `486 B` ContextExt / `6,409` cost (`0.64%`).

---

## Adversarial Test Coverage (`sbt test`)

All 17 positive and adversarial scenarios execute directly on `sigma-state 6.0.3`:
- **AnonymousCredentialGate:**
  - 1-of-8 zero-SNARK anonymous scoped action with `R4` payload + `R5 == SELF.id` receipt binding (**PASSED**, `448 B` proof, `0.63%` cost)
  - Double-action replay in same scope (**REJECTED** by `InsertOnly 0x01` AVL+)
  - Forged alternative nullifier point `N' != x · scopeH` (**REJECTED** by `proveDHTuple`)
  - Cross-gate double-satisfaction with mismatched `R5` box ID (**REJECTED**)
  - Accredited issuer instant key revocation (`8 -> 7` members, preserving `R5`) (**PASSED**, `0.09%`)
  - Unauthorized non-issuer ring edit (**REJECTED**)
  - Issuer attempting to wipe `R5` nullifiers during ring edit (**REJECTED**)
  - Revoked member attempting to prove membership (**INSTANTLY REJECTED**)
  - Issuer scope rotation to fresh NUMS `scope2H` + canonical `emptyAvlDigest` (**PASSED**, `0.08%`)
  - Issuer sneaking a pre-poisoned non-empty AVL+ tree into Epoch 2 (**REJECTED**)
  - Member #4 seamlessly acting in Epoch 2 with unlinkable `N_2 != N_1` (**PASSED**, `392 B` proof, `0.55%`)
- **WhistleblowerDeadDrop:**
  - 1-of-8 verified insider submitting 32-byte encrypted dossier hash & claiming `49.995 ERG` to a fresh address (**PASSED**, `448 B` proof, `0.61%`)
  - Outsider attempting to claim insider bounty (**REJECTED**)
  - Missing/short dossier hash (**REJECTED**)
  - Hijacking archive commitment receipt away from `sponsorPayHash` (**REJECTED**)
  - Early sponsor clawback before `expiryHeight` (**REJECTED**)
  - Permissionless sponsor expiry refund with 0 context variables & 0 signatures (**PASSED**, `0 B` proof, `0.02%`)

---

## Quick Start

```bash
# Run full Sigma v6 test suite and contract compiler demo
sbt "test" "run demo"

# Verify 2/2 byte-for-byte parity against an Ergo v6 reference node (treeVersion = 3)
sbt "run node-parity http://127.0.0.1:9052"
```

See [DESIGN.md](DESIGN.md) for the cryptographic model, NUMS derivation, DDH unlinkability bounds, and eUTXO state-transition invariants.

---

## Scope & Disclaimer

This repository provides open-source MIT reference implementations, executable `sigma-state 6.0.3` test suites, and an educational browser simulator. It has not undergone an external third-party security audit and is not deployed with live mainnet funds.
