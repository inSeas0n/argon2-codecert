# Blind Adversarial Deep Review Report — Argon2CodeCert v1.0.0

## Verdict: ACCEPT

## Executive Summary

Re-inspection of the revised repository confirms that **all four moderate defects (`D1`–`D4`) identified in the initial adversarial Deep Review have been cleanly and accurately resolved** across `docs/REPORT.md`, `assets/hero-dark.svg`, and `assets/hero-light.svg` (pure LF endings preserved, `0` Lean/Rust/Python code regressions, `0` host/temp/ASLR/sibling leaks).

**Argon2CodeCert v1.0.0** (Pure-`Init` Lean `4.37.0` verification of live `RustCrypto/password-hashes` `argon2 v0.6.0` pinned at `b26f94fc39afe15839caef7d5dd1a505f2d10a4a`) meets every soundness, Kernel #6 stratification, BugInjection non-vacuity, live safe-Rust parity, Anti-Goodhart Dual-TCB, citation accuracy, and reproducibility hygiene criterion for acceptance.

### Resolution Verification of Prior Defects (`D1`–`D4`)

| ID | File & Line | Verified Resolution |
| :--- | :--- | :--- |
| `D1` | `docs/REPORT.md:46` | Updated `Argon2CodeCert.Proofs.golden_corpus_balanced_160` axiom attribution to `within [propext] (with all five per-category *_counts lemmas proved zero-axiom [])`, matching `lean/VerifyAxioms.lean:119-121` and `lean/Challenge.lean:150-152`. |
| `D2` | `assets/hero-dark.svg:37`, `assets/hero-light.svg:37` | Updated both hero SVG banners from `85 / 5,347 LOC` to `85 / 5,362 LOC · 0 unpatched`, matching `artifacts/trust_boundary_report.json:14`, `README.md:31`, `docs/TRUSTED_BASE.md:16`, `docs/REPORT.md:17`, and `llms.txt:9`. |
| `D3` | `docs/REPORT.md:71` | Corrected Reference #5 to sole author `P. Hayden` and exact title *Robust Passive Quantum Memory in Three Dimensions, Part I: Thermal and Zero-Temperature Perturbative Stability*, `arXiv:2611.21749`, 2026, with accompanying Palomar repository link. |
| `D4` | `docs/REPORT.md:27` | Aligned `Rfc9106ParamsSegmentSpec` description with exact Tier-1 clauses (`m < 8 * p`, `t < 1`, `p < 1`, `p > 2^24 - 1`, `tag < 4`) vs. Tier-2 `validateParamsErr` `u32` upper bounds (`m, t, tag <= 2^32 - 1`), and added an explicit pointer to `docs/TRUSTED_BASE.md` §6. |

## Detailed Audit Findings by Category

### 1. Lean Soundness & Kernel #6
- **Pure-`Init` Axiom Ceiling**: Independent read-only kernel execution of `lean/VerifyAxioms.lean` and `lean/Challenge.lean` under `-DwarningAsError=true -Dwarn.sorry=true` succeeds (`rc = 0`). All **`79` public theorems** sit strictly within `<= {propext}` (`46` `[]`, `33` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`), mirrored 1:1 with `79` anonymous `example` blocks in `lean/Challenge.lean`.
- **Kernel #6 Stratification**: `lean/Argon2CodeCert/Proofs/*.lean` contains `0` local definitions. Tier-1 `lean/Argon2CodeCert/Spec/SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle` (zero project-owned Tier-2 imports).
- **Negative Kernel Controls**: All `6/6` lowercase controls (`lean/neg/neg_01..06_*.lean`) are rejected by the Lean kernel with genuine semantic refutations.

### 2. BugInjection & Live Parity
- **Direct Crate Linkage & Zero `unsafe`**: `rust_harness/Cargo.toml:9` links directly to `../third_party/password-hashes/argon2` (`0` inline re-implementations). Every Rust harness file enforces `#![forbid(unsafe_code)]`.
- **Non-Vacuous BugInjection Mutants (`M01..M04`)**: Every slot proves clean satisfaction, non-vacuity (`clean ≠ buggy`), and universal Tier-1 disproof (`¬ Spec buggy`), aggregated via `ConstellationCore.BugCert.allSlotsPass`. All `4/4` unified diffs (`mutants/m01..m04.diff`) pass `git apply --check` and match SHA-256 pins.
- **Balanced Differential Parity (`160/160`)**: `emit_golden_vectors --stdout` matches `artifacts/golden_vectors.json` byte-for-byte (`80` accept / `80` reject), verified live against `argon2 v0.6.0` with fail-closed Diffo planted-mutant controls.

### 3. Dual-TCB & Security Boundary
- Stratum 1 (`lean/Argon2CodeCert/Spec/SecuritySpec.lean`): `85` LOC = **`1.5852%` (`1.59%`)** ex-vendor (transitive project-owned closure = `85` LOC = `1.59% <= 5.0%`).
- 4-Strata Project-Owned Sum (Ex-Vendor): `85 + 1,135 + 1,674 + 2,468 = 5,362` LOC (`100.00%`).
- 5-Strata Full-Repo Sum: `5,362 + 22,500` (vendored `ConstellationCoreSingle.lean` `v3.0.0`, SHA-256 verified) `= 27,862` LOC (`100.00%`).
- Live upstream pin (`9/9` files) and live security audit (`8/8` RFC 9106 guards intact, `unpatched_count = 0`, `auto_embargo_latched = false`) verified with `0` leaks, `0` CR bytes, and `0` remotes.

### 4. Documentation & Reproducibility Hygiene
- All five references in `docs/REPORT.md:67-71` and `formalization.yaml:22-48` are accurate and properly attributed.
- `comparator.json == comparator/argon2.json`, executable scripts (`100755`), and metadata consistency verified.
