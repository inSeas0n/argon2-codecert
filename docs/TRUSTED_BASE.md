# Trusted Computing Base (TCB) & Modeling Boundaries

`Argon2CodeCert` enforces an **Anti-Goodhart Dual-TCB** accounting discipline in which the human-audited Tier-1 normative security specification (`lean/Argon2CodeCert/Spec/SecuritySpec.lean`) and its transitive project-owned import closure are strictly capped at `<= 5.0%` of project-owned LOC, **excluding** vendored canonical proof libraries (`lean/Vendor/ConstellationCoreSingle.lean`).

## 1. Anti-Goodhart 4-Strata Project-Owned TCB (Ex-Vendor = 100.00%)

Computed post-freeze by `python -B scripts/trust_audit.py boundary --write artifacts/trust_boundary_report.json` (`files_scanned = 40`, `lean_holes_total = 0`, `lean_axioms_total = 0`, `rust_unsafe_total = 0`, `python_ast_violations = {}`):

| Stratum | Scope | Code LOC | Share of Project-Owned | Human-Audit Status |
| :--- | :--- | ---: | ---: | :--- |
| **Stratum 1** | Tier-1 Normative Security Spec (`lean/Argon2CodeCert/Spec/SecuritySpec.lean`) | `85` | **`1.59%`** (`1.5852%`) | **Human-Audited Spec (`<= 5.0%` Gate PASS)** |
| **Stratum 2** | Tier-2 Executable Formal Models (`Spec/{ParamsSegment,H0AndHPrime,AddressingMode,RefBlockIndex,VectorSchema}.lean`) | `1,135` | `21.17%` | Machine-Checked + Live 160/160 Rust Parity |
| **Stratum 3** | Disjoint Lean Proofs, BugInjection Witnesses/Disproofs, Drivers | `1,674` | `31.22%` | Kernel-Checked (`46 []`, `33 [propext]`, `0` Choice/Quot) |
| **Stratum 4** | Safe Host (`#![forbid(unsafe_code)]` Rust Harness + Python Auditors/Tests) | `2,468` | `46.03%` | `#![forbid(unsafe_code)]` + AST-Scanned (`0` unsafe, `0` ESC-02) |
| **Total (4-Strata)** | **Project-Owned Codebase (Ex-Vendor)** | **`5,362`** | **`100.00%`** | **`strata_4_sum_matches = true`** |

- **Dynamic BFS Tier-1 Transitive Import Closure (Ex-Vendor)**: `lean/Argon2CodeCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (zero project-owned Tier-2 imports). Consequently, `tier1_transitive_closure_loc = 85` LOC (`1.59% <= 5.0%`), verified by hard-negative `reject_tier1_transitive_import_closure_breach` in `scripts/trust_audit.py self-test`.
- **Anti-Goodhart Vendor Exclusion Proof**: `scripts/trust_audit.py self-test` locks `anti_goodhart_vendor_excluded` (`14/14` hard-negative scanner tests passing), proving a `5,000`-LOC vendored library cannot mask a `> 5.0%` project-owned Tier-1 breach.

## 2. Transparent 5-Strata Full-Repository Breakdown

| Stratum | Scope | Code LOC | Share of Full Repo |
| :--- | :--- | ---: | ---: |
| **Strata 1–4** | Project-Owned Codebase (Tier-1 + Tier-2 + Proofs + Safe Host) | `5,362` | `19.24%` |
| **Stratum 5** | Vendored `lean/Vendor/ConstellationCoreSingle.lean` (`v3.0.0`, `feat/v3.0.0-verirefine-grand-unification@f0c9789`, SHA-256 pinned) | `22,500` | `80.76%` |
| **Total (5-Strata)** | **Full Repository (`strata_5_sum_matches = true`)** | **`27,862`** | **`100.00%`** |

Full-repo Tier-1 share is `85 / 27,862 = 0.31%` (`0.3051%`, reported solely for transparency; the `<= 5.0%` gate is enforced strictly ex-vendor).

## 3. Exact Per-File Tier-1 & Tier-2 LOC Table

| File | Stratum | Code LOC |
| :--- | :--- | ---: |
| `lean/Argon2CodeCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Normative Spec) | `85` |
| `lean/Argon2CodeCert/Spec/ParamsSegment.lean` | Stratum 2 (Tier-2 Model) | `47` |
| `lean/Argon2CodeCert/Spec/H0AndHPrime.lean` | Stratum 2 (Tier-2 Model) | `41` |
| `lean/Argon2CodeCert/Spec/AddressingMode.lean` | Stratum 2 (Tier-2 Model) | `49` |
| `lean/Argon2CodeCert/Spec/RefBlockIndex.lean` | Stratum 2 (Tier-2 Model) | `45` |
| `lean/Argon2CodeCert/Spec/VectorSchema.lean` | Stratum 2 (Tier-2 Model) | `953` |

## 4. Reconciliation: `scripts/trust_audit.py` vs. `rc trust-audit boundary`

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary` | Delta & Cause |
| :--- | ---: | ---: | :--- |
| Files Scanned | `40` | `40` | `0` (exact match) |
| Total Code LOC | `27,862` | `27,791` | `+71` LOC (Python multiline docstring counting in `scripts/trust_audit.py` vs. `rc` docstring stripping) |
| Lean Holes / `sorry` | `0` | `0` | `0` |
| Rust `unsafe` / Boundary Items | `0` | `0` (`beta_audit = 0.0`) | `0` |

## 5. Direct Crate Linkage

`rust_harness/Cargo.toml` links directly to `../third_party/password-hashes/argon2` (`default-features = false, features = ["alloc", "password-hash"]`) with `100%` direct public crate API linkage (`0` `build.rs` source extractions, `0` inline Argon2 re-implementations, `#![forbid(unsafe_code)]` across every harness `.rs` file).

## 6. Modeling Boundaries & Explicit Assumptions

1. **Cryptographic Primitive Idealization**: Our Lean 4.37.0 models verify RFC 9106 parameter validation, segment/lane/memory alignment, `H_0` length-prefixed serialization injectivity, `H'` variable-length BLAKE2b output chunking, Argon2d/Argon2i/Argon2id Pass-0 addressing mode separation, and quadratic `(J_1, J_2)` reference-block window safety + parallel slice isolation. The underlying BLAKE2b-512 compression function and Argon2 `G` (BlaMka) block permutation are treated as idealized cryptographic primitives in Lean and exercised concretely against live `argon2 v0.6.0` (`blake2 0.11.0`) across all `160/160` parity vectors (including RFC 9106 §5.1–§5.3 and PHC Known Answer Tests) and `4/4` BugInjection mutant runs.
2. **Upstream Internal `unsafe` Surface**: All `Argon2CodeCert` harness crates compile under `#![forbid(unsafe_code)]` with `0` `unsafe` blocks. Inside the upstream `argon2 v0.6.0` crate itself, `argon2/src/lib.rs` (AVX2 target-feature dispatch), `argon2/src/block.rs` (`Blocks` custom aligned heap allocator), and `argon2/src/memory.rs` (`SegmentView` raw pointer arithmetic guarded by runtime `assert!` checks) contain documented upstream `unsafe` blocks; our `RefBlockWindowNoOverwriteSpec` and `segmentIsolation_always_ok` formally prove that the RFC 9106 §3.4.2 reference-block index generator always satisfies the exact bounds and concurrent-slice isolation preconditions checked by `SegmentView::get_block`.
3. **32-bit vs. 64-bit Platform Bounds**: Upstream `argon2` restricts builds to 32-bit and 64-bit pointer widths (`compile_error!` otherwise). On 64-bit hosts, `usize` holds `MAX_OUTPUT_LEN = 2^32 - 1` and `MAX_OUTPUT_LEN + 1` cleanly (exercised by `PS-32`); our Lean parameter theorems are proved over unbounded mathematical `Nat` with explicit RFC 9106 bounds (`m, t, tag <= 2^32 - 1`, `p <= 2^24 - 1`).
4. **PHC Legacy Version Default**: Upstream `argon2/tests/kat.rs` notes an upstream TODO regarding PHC strings that omit `v=` defaulting to `V0x13` instead of `V0x10`; all `Argon2CodeCert` PHC verification vectors specify explicit `v=16` or `v=19` parameters per RFC 9106 / PHC string format recommendations.
5. **Strict Pure-`Init` Kernel & Axiom Boundary**: Zero Mathlib dependencies; 100% of `79` public theorems stay strictly within `<= {propext}` (`46` `[]`, `33` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`).
