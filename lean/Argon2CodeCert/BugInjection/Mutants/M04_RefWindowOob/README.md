# M04 — Reference-Block Quadratic Mapping Out-of-Window Corruption

- **Mutant Diff**: `mutants/m04_index_alpha_oob_or_wrong_window.diff`
- **Upstream Target**: `argon2/src/lib.rs` (`Argon2::fill_blocks`)
- **Violation**: Drops `- 1` from `reference_area_size - 1 - ((reference_area_size as u64 * map) >> 32)`, allowing `relative_position == |W|` out of `[0, |W|)` and violating cross-lane slice isolation.
- **Lean Disproof**: `Argon2CodeCert.BugInjection.M04_RefWindowOob.disproof_buggy_violates_spec`
- **Rust Witness**: `witness_m04_ref_block_window_mapping` (`WITNESS_M04_REF_WINDOW_MAPPING_VIOLATED`)
