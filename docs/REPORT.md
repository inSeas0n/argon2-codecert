# Argon2CodeCert Technical Verification Report

**Version:** `1.0.0` · **Date:** `2026-12-29` · **Author:** Jordan D. Endres (`ORCID 0009-0007-1081-324X`)  
**Target Implementation:** `RustCrypto/password-hashes` crate `argon2` `v0.6.0` (pinned read-only at commit `b26f94fc39afe15839caef7d5dd1a505f2d10a4a`, `MIT OR Apache-2.0`)  
**Proof Assistant:** Pure-`Init` Lean `4.37.0` (`leanprover/lean4:v4.37.0`, `0` Mathlib, `0 sorryAx`, `0 Classical.choice`, `0 Quot.sound`)

## 1. Executive Summary

`Argon2CodeCert` provides a machine-checked formal specification, constructive proof suite, live safe-Rust differential parity harness, and isolated `TemporaryDirectory()` mutant-reintroduction suite for the RFC 9106 Argon2 memory-hard password-hashing function as implemented by the RustCrypto `argon2` crate (`v0.6.0`, `b26f94fc`).

Key verified outcomes:

- **Phase 0 Z3 SMT Pre-Lock (`W92I-01..04`)**: `4/4` universal safety laws proved `UNSAT` with `4/4` non-vacuity `SAT` checks, `4/4` guard-ablation counterexamples (`NECESSARY_SAT`), and `0` AST `Implies` (`artifacts/wave92i_z3_receipts.json`, parent Wave 92I receipt SHA-256 `7a3066104aefd19c9bb6d1992e12728324db6c1198f277f049d27d7eac2bf099`).
- **Pure-`Init` Lean 4.37.0 Theorem Suite**: **`79` audited public theorems** (`46` zero-axiom `[]`, `33` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`), 100% pinned in `lean/VerifyAxioms.lean` and mirrored 1:1 with `79` anonymous `example` blocks in `lean/Challenge.lean`.
- **Negative Kernel Controls**: **`6/6`** lowercase failing controls under `lean/neg/neg_01..06_*.lean` invoking live Tier-2 predicates and rejected by the Lean kernel with genuine semantic refutations.
- **Anti-Goodhart Dual-TCB**: Tier-1 normative security specification (`lean/Argon2CodeCert/Spec/SecuritySpec.lean`) is **`85` LOC = `1.59%` ex-vendor** (`5,362` project-owned LOC; transitive project-owned import closure `85` LOC = `1.59% <= 5.0%`), excluding vendored `ConstellationCoreSingle.lean` (`v3.0.0`, `22,500` LOC; full-repo total `27,862` LOC).
- **Live Safe-Rust Differential Parity**: **`160/160`** balanced accept+reject vectors (`80` accept, `80` reject; `agreement_rate = 1.000000`, `pearson_r = 1.000000`, `0` mismatches) executed directly against `third_party/password-hashes/argon2` under `#![forbid(unsafe_code)]`, plus Diffo planted-mutant live rejection controls.
- **Isolated `TemporaryDirectory()` Mutant Reintroduction**: **`4/4 PASS_BUG_CAUGHT`** (`M01..M04`, `live_repo_unchanged = true`, `0` compile errors), verified by both `scripts/run_cve_reintro.py` and `rc trust-audit cve-reintro`.
- **Live Upstream Security Audit**: `8/8` RFC 9106 security guards confirmed intact in `RustCrypto/password-hashes@b26f94fc` (`unpatched_count = 0`, `auto_embargo_latched = false`; zero unpatched upstream vulnerabilities found).

## 2. Formal Architecture & Kernel #6 Stratification

To satisfy Palomar Kernel #6 strict specification stratification, 100% of definitions referenced by theorem statements reside in `lean/Argon2CodeCert/Spec/*.lean`, while `lean/Argon2CodeCert/Proofs/*.lean` contains strictly theorems (`0` local `def`/`abbrev`/`structure`/`inductive` declarations). `lean/Argon2CodeCert/Spec/SecuritySpec.lean` imports only `Vendor.ConstellationCoreSingle` (zero project-owned Tier-2 imports), keeping its transitive ex-vendor import closure identical to its own `85` LOC.

### 2.1 Four Normative Tier-1 Security Contracts (`Spec/SecuritySpec.lean`)

1. **`Rfc9106ParamsSegmentSpec` (`W92I-01`, RFC 9106 §3.1)**:
   - Rejects `m < 8 * p`, `t < 1`, `p < 1`, `p > 2^24 - 1`, and `tag < 4` in Tier-1 `SecuritySpec.lean`, while Tier-2 `validateParamsErr` also enforces `u32` upper bounds (`m, t, tag <= 2^32 - 1`); constructively accepts every valid parameter tuple (bidirectional liveness). See `docs/TRUSTED_BASE.md` §6 for explicit modeling boundaries.
   - Proves exact segment/lane/memory alignment: `segmentLength m p = m / (4 * p) >= 2`, `laneLength m p = 4 * segmentLength m p >= 8`, and `blockCount m p = p * laneLength m p <= m`.
   - Proved in `Argon2CodeCert.Proofs.rfc9106_params_segment_spec_sound`, `Argon2CodeCert.Proofs.params_rejects_m_lt_8p`, `Argon2CodeCert.Proofs.params_rejects_zero_t`, `Argon2CodeCert.Proofs.segmentLength_ge_two`, `Argon2CodeCert.Proofs.blockCount_le_m`.
2. **`H0AndHPrimeBindingSpec` (`W92I-02`, RFC 9106 §3.2–§3.3)**:
   - Proves injectivity of length-prefixed `H_0` serialization (`Argon2CodeCert.Proofs.encodeH0Pair_injective`, `Argon2CodeCert.Proofs.encodeH0Full_injective_pwd_salt`, and concrete separation `Argon2CodeCert.Proofs.h0_no_ab_cd_abc_d_collision` preventing `("ab","cd") == ("abc","d")` domain collisions) together with exact 32-bit little-endian codec invertibility (`Argon2CodeCert.Proofs.le32_roundtrip`).
   - Proves exact variable-length BLAKE2b `H'` output sizing: rejects `T = 0` and `T > 2^32 - 1`; emits `1` BLAKE2b call for `1 <= T <= 64` (`Argon2CodeCert.Proofs.hPrime_short_exact_len`); and for `64 < T <= 2^32 - 1` emits `r + 1 >= 2` blocks with final chunk length strictly in `[33, 64]` (`Argon2CodeCert.Proofs.hPrime_long_final_chunk_in_33_64`, `Argon2CodeCert.Proofs.hPrime_long_exact_len`), proving `Blake2bVarCore::new(out.len()).expect(...)` in `argon2/src/blake2b_long.rs` cannot panic.
3. **`Argon2idSideChannelSplitSpec` & `Argon2idPass0TraceSafe` (`W92I-03`, RFC 9106 §3.4.1.3)**:
   - Proves Argon2d (`algId = 0`) is always data-dependent (`Argon2CodeCert.Proofs.argon2d_never_data_independent`), Argon2i (`algId = 1`) is always data-independent (`Argon2CodeCert.Proofs.argon2i_always_data_independent`), and Argon2id (`algId = 2`) uses data-independent addressing on Pass 0 slices `0` and `1` (`Argon2CodeCert.Proofs.argon2id_pass0_first_half_data_independent`) and switches to data-dependent addressing for `pass > 0` or `slice >= 2` (`Argon2CodeCert.Proofs.argon2id_post_first_half_data_dependent`).
   - Proves reachability-level Pass-0 trace preservation via `ConstellationCore.Protocol.TransSys` (`Argon2CodeCert.Proofs.argon2id_pass0_trace_safe`).
4. **`RefBlockWindowNoOverwriteSpec` (`W92I-04`, RFC 9106 §3.4.2)**:
   - Proves non-empty reference area `|W| >= 1` (`Argon2CodeCert.Proofs.referenceAreaSize_pos`), non-underflow and `u64` non-overflow of the quadratic mapping `z = |W| - 1 - floor(|W| * floor(J_1^2 / 2^32) / 2^32)` (`Argon2CodeCert.Proofs.mapQuadratic_no_underflow`, `Argon2CodeCert.Proofs.mapQuadratic_u64_no_overflow`, `Argon2CodeCert.Proofs.mapQuadratic_exact_partition`), strict in-lane and global bounds (`Argon2CodeCert.Proofs.refGlobalIndex_lt_blockCount`), zero self-overwrite (`Argon2CodeCert.Proofs.refLaneIndex_ne_cur_sameLane`, `Argon2CodeCert.Proofs.refGlobalIndex_ne_curGlobalIndex`), and strict cross-lane concurrent-slice isolation matching `SegmentView::get_block` in `argon2/src/memory.rs` (`Argon2CodeCert.Proofs.refLaneIndex_slice_ne_cur_otherLane`, `Argon2CodeCert.Proofs.segmentIsolation_always_ok`).

### 2.2 Compositional Crown & Non-Vacuity

- `Argon2CodeCert.Proofs.argon2_end_to_end_security_sound` binds all four Tier-1 contracts plus Pass-0 `TransSys` reachability into `Argon2EndToEndSafe`.
- `Argon2CodeCert.Proofs.argon2_nonvacuity_full_spec_inhabited` constructively inhabits `Argon2EndToEndSafe`, ruling out vacuous satisfaction (ESC-05).
- `Argon2CodeCert.Proofs.golden_corpus_balanced_160` proves `allGoldenVectors.length = 160`, `80` accept, `80` reject, and `allLeanAgree = true` within `[propext]` (with all five per-category `*_counts` lemmas proved zero-axiom `[]`).

## 3. BugInjection Mutant Disproofs & Isolated `TemporaryDirectory()` Reintroduction

All 4 BugInjection slots (`M01..M04`) include a Lean mutant witness (`Witness.lean`), non-vacuity separation (`NonVacuity.lean`), universal Tier-1 disproof (`Disproof.lean`), metadata (`witness.json`), unified diff (`mutants/m01..m04.diff`), and live Rust witness test (`rust_harness/tests/bug_injection_witnesses.rs`). `Argon2CodeCert.BugInjection.all_bug_slots_pass` certifies all 4 dynamically computed slots via `ConstellationCore.BugCert.allSlotsPass`.

| Slot | Diff (`mutants/`) | Upstream Target | Lean Disproof Theorem | Canonical Witness Token | Isolated Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `M01` | `m01_params_allow_m_lt_8p_or_zero_t.diff` | `argon2/src/params.rs` | `Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.disproof_buggy_violates_spec` | `WITNESS_M01_PARAMS_FLOOR_BYPASSED` | `PASS_BUG_CAUGHT` |
| `M02` | `m02_argon2id_skip_pass0_data_independent.diff` | `argon2/src/lib.rs` | `Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.disproof_buggy_violates_spec` | `WITNESS_M02_ARGON2ID_PASS0_SIDECHANNEL_EXPOSED` | `PASS_BUG_CAUGHT` |
| `M03` | `m03_h0_drop_salt_len_prefix.diff` | `argon2/src/lib.rs` | `Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.disproof_buggy_violates_spec` | `WITNESS_M03_H0_DOMAIN_COLLISION` | `PASS_BUG_CAUGHT` |
| `M04` | `m04_index_alpha_oob_or_wrong_window.diff` | `argon2/src/lib.rs` | `Argon2CodeCert.BugInjection.M04_RefWindowOob.disproof_buggy_violates_spec` | `WITNESS_M04_REF_WINDOW_MAPPING_VIOLATED` | `PASS_BUG_CAUGHT` |

Notable runtime evidence observed during isolated `TemporaryDirectory()` runs:
- `M03` triggers an exact live Argon2 digest collision between `("ab", "cdefghijkl")` and `("abc", "defghijkl")` (`0950013fefc324b27df8358b9f25c13857dd96049c0f715e258cb8be44fe8add`).
- `M04` triggers `SegmentView::get_block`'s concurrent-slice isolation panic (`slice_of(index) != self.slice`), caught deterministically via `std::panic::catch_unwind`.

## 4. Differential Golden-Vector Parity (`160/160`)

`lean/EmitGoldenVectors.lean` emits `160` balanced vectors (`80` accept, `80` reject) across five 32-vector categories (`params_segment`, `h0_hprime`, `addressing_mode`, `ref_window`, `rfc9106_kat`). `rust_harness/tests/golden_vectors_parity.rs` (`#![forbid(unsafe_code)]`) executes every vector directly against the linked `argon2 v0.6.0` crate (`Params::new`, `Params::block_count`, `AssociatedData::new`, `KeyId::new`, `Algorithm::new`, `Version::try_from`, `Argon2::new`, `Argon2::new_with_secret`, `Argon2::hash_password_into`, `Argon2::hash_password_into_with_memory`, `PasswordHash::new`, `Argon2::verify_password`), achieving `160/160` agreement (`agreement_rate = 1.000000`, `pearson_r = 1.000000`, `0` mismatches). `tests/test_diffo_golden_parity.py` further flips both `lean_accept` and `expected_accept` on live accept (`PS-01`) and reject (`PS-19`) rows to verify fail-closed mismatch detection (`FAIL_PARITY_MISMATCH`).

## 5. References

1. A. Biryukov, D. Dinu, D. Khovratovich, and S. Josefsson, *Argon2 Memory-Hard Function for Password Hashing and Proof-of-Work Applications*, IETF RFC 9106, September 2021. https://datatracker.ietf.org/doc/html/rfc9106
2. A. Biryukov, D. Dinu, and D. Khovratovich, "Argon2: New Generation of Memory-Hard Functions for Password Hashing and Other Applications," in *Proceedings of the 2016 IEEE European Symposium on Security and Privacy (EuroS&P)*, Saarbrücken, Germany, March 2016, pp. 292–302. https://doi.org/10.1109/EuroSP.2016.31
3. M.-J. Saarinen and J.-P. Aumasson, *The BLAKE2 Cryptographic Hash and Message Authentication Code (MAC)*, IETF RFC 7693, November 2015. https://datatracker.ietf.org/doc/html/rfc7693
4. RustCrypto Developers, *RustCrypto `password-hashes` (`argon2` crate v0.6.0)*, commit `b26f94fc39afe15839caef7d5dd1a505f2d10a4a`. https://github.com/RustCrypto/password-hashes
5. P. Hayden, *Robust Passive Quantum Memory in Three Dimensions, Part I: Thermal and Zero-Temperature Perturbative Stability*, arXiv:2611.21749, 2026. https://arxiv.org/abs/2611.21749 (accompanying Palomar Lean 4 repository: https://github.com/pmhayden/passive-quantum-memory)
