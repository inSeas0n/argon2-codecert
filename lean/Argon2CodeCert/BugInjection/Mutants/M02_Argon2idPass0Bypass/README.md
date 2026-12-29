# M02 — Argon2id Pass-0 Data-Independent Addressing Bypass

- **Mutant Diff**: `mutants/m02_argon2id_skip_pass0_data_independent.diff`
- **Upstream Target**: `argon2/src/lib.rs` (`Argon2::fill_blocks`)
- **Violation**: Removes the `self.algorithm == Algorithm::Argon2id && pass == 0 && slice < SYNC_POINTS / 2` branch, exposing Pass-0 slices `0` and `1` of Argon2id to cache-timing side channels.
- **Lean Disproof**: `Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.disproof_buggy_violates_spec`
- **Rust Witness**: `witness_m02_argon2id_pass0_data_independent` (`WITNESS_M02_ARGON2ID_PASS0_SIDECHANNEL_EXPOSED`)
