<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Argon2CodeCert Formal Verification Banner" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification](https://jordanendres.com/systems) · [Constellation Core](https://github.com/inSeas0n/constellation-core) · [Agent Index](llms.txt) · [Security](SECURITY.md)
<!-- fleet:constellation:end -->

# Argon2CodeCert

> **Pure-`Init` Lean 4.37.0 formal verification, live `#![forbid(unsafe_code)]` Rust differential parity (`160/160`), and isolated `TemporaryDirectory()` mutant reintroduction (`4/4`) for RustCrypto `argon2` (`v0.6.0`, `b26f94fc`, RFC 9106).**

## Verification At-a-Glance

| Metric | Verified Result | Artifact / Gate |
| :--- | :--- | :--- |
| **Upstream Target** | `RustCrypto/password-hashes` `argon2` `v0.6.0` (`b26f94fc`, `MIT OR Apache-2.0`, `9` core files SHA-256 pinned) | `artifacts/upstream_pin.json` |
| **Phase 0 Z3 SMT Pre-Lock** | `4/4` UNSAT (`W92I-01..04`) · `4/4` SAT non-vacuity · `4/4` ablation SAT · `0` AST `Implies` | `artifacts/wave92i_z3_receipts.json` |
| **Lean 4.37.0 Theorems** | **`79` public theorems** (`46` `[]`, `33` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`) | `lean/VerifyAxioms.lean` |
| **Palomar `Challenge.lean`** | **`79` flagship theorems** mirrored 1:1 with `79` anonymous `example` blocks + `#guard_msgs` | `lean/Challenge.lean` |
| **Negative Controls** | **`6/6`** lowercase `lean/neg/neg_01..06_*.lean` semantic kernel refutations | `lean/neg/` |
| **Live Safe-Rust Parity** | **`160/160`** (`80` accept / `80` reject; `agreement_rate = 1.0`, `pearson_r = 1.0`, `#![forbid(unsafe_code)]`) | `artifacts/golden_vectors.json` |
| **Isolated TempDir `cve-reintro`** | **`4/4 PASS_BUG_CAUGHT`** (`M01`–`M04`; `live_repo_unchanged = true`) | `artifacts/rc_cve_reintro_receipt.json` |
| **Live Upstream Security Audit** | **`8/8` RFC 9106 guards intact** (`0` unpatched live upstream defects; `auto_embargo_latched = false`) | `artifacts/live_audit_report.json` |
| **Anti-Goodhart Dual-TCB** | Tier-1 `85` LOC = **`1.59%` ex-vendor** (`<= 5.0%`; transitive closure `85` LOC = `1.59%`) | `docs/TRUSTED_BASE.md` |

## Anti-Goodhart Dual-TCB Breakdown

### 4-Strata Project-Owned TCB (Ex-Vendor = `5,362` LOC = `100.00%`)

| Stratum | Scope | Code LOC | Share |
| :--- | :--- | ---: | ---: |
| **Stratum 1** | Tier-1 Normative Spec (`lean/Argon2CodeCert/Spec/SecuritySpec.lean`) | `85` | **`1.59%`** |
| **Stratum 2** | Tier-2 Executable Models (`Spec/{ParamsSegment,H0AndHPrime,AddressingMode,RefBlockIndex,VectorSchema}.lean`) | `1,135` | `21.17%` |
| **Stratum 3** | Disjoint Lean Proofs, BugInjection Witnesses/Disproofs, Drivers | `1,674` | `31.22%` |
| **Stratum 4** | Safe Host (`#![forbid(unsafe_code)]` Rust Harness + Python Verifiers/Tests) | `2,468` | `46.03%` |

### 5-Strata Full-Repository Breakdown (`27,862` LOC = `100.00%`)

- **Strata 1–4 (Project-Owned)**: `5,362` LOC (`19.24%`)
- **Stratum 5 (Vendored `ConstellationCoreSingle.lean` `v3.0.0`, `feat/v3.0.0-verirefine-grand-unification@f0c9789`)**: `22,500` LOC (`80.76%`)
- Full-repo Tier-1 share: `85 / 27,862 = 0.31%` (non-binding; `<= 5.0%` gate is enforced strictly ex-vendor).

## Headline Proved Theorems

- `Argon2CodeCert.Proofs.rfc9106_params_segment_spec_sound` (`[propext]`) — enforces `m >= 8*p`, `t >= 1`, `p >= 1`, `tag >= 4`, `m' = 4*p*(m/(4*p))`, `q = 4*segment_len >= 8`.
- `Argon2CodeCert.Proofs.encodeH0Pair_injective` (`[]`) & `Argon2CodeCert.Proofs.h0_no_ab_cd_abc_d_collision` (`[]`) — proves length-prefixed `H_0` domain separation (`("ab","cd") != ("abc","d")`).
- `Argon2CodeCert.Proofs.hPrime_long_final_chunk_in_33_64` (`[propext]`) & `Argon2CodeCert.Proofs.h0_and_hprime_binding_spec_sound` (`[propext]`) — proves `H'` exact output length `T` across `<= 64 B` and `> 64 B` chains with panic-free final chunk in `[33, 64]`.
- `Argon2CodeCert.Proofs.argon2id_side_channel_split_spec_sound` (`[]`) & `Argon2CodeCert.Proofs.argon2id_pass0_trace_safe` (`[]`) — proves Argon2id Pass-0 (`pass == 0 && slice < 2`) data-independent addressing split and `TransSys` trace preservation.
- `Argon2CodeCert.Proofs.ref_block_window_no_overwrite_spec_sound` (`[propext]`) & `Argon2CodeCert.Proofs.segmentIsolation_always_ok` (`[propext]`) — proves RFC 9106 §3.4.2 quadratic reference-block mapping stays strictly in `[0, |W|)` with zero self-overwrite and parallel slice isolation.
- `Argon2CodeCert.Proofs.argon2_end_to_end_security_sound` (`[propext]`) & `Argon2CodeCert.Proofs.argon2_nonvacuity_full_spec_inhabited` (`[propext]`) — compositional crown and full-spec ESC-05 non-vacuity witness.
- `Argon2CodeCert.BugInjection.all_bug_slots_pass` (`[]`) — certifies all 4 live-computed mutant disproof slots (`M01..M04`).

## Reproducible Verification

```bash
# Run from the repository root (argon2-codecert/)
python -B scripts/pin_upstream.py --verify
(cd lean && lake build && lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean && lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean)
cargo test --release --manifest-path rust_harness/Cargo.toml --offline --locked -- --nocapture --test-threads=1
python -B scripts/trust_audit.py self-test
python -B scripts/verify_all.py --strict
pytest tests/ -v -p no:cacheprovider
```

## Documentation, Affiliation Disclaimer & License

- Full verification report & citations: [`docs/REPORT.md`](docs/REPORT.md)
- Dual-TCB & modeling boundaries: [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)
- Security policy & upstream contacts: [`SECURITY.md`](SECURITY.md)
- Machine-readable Palomar metadata: [`formalization.yaml`](formalization.yaml) · [`comparator.json`](comparator.json) · [`llms.txt`](llms.txt)
- Licensed under the [MIT License](LICENSE) (upstream `RustCrypto/password-hashes` `argon2` is `MIT OR Apache-2.0`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
