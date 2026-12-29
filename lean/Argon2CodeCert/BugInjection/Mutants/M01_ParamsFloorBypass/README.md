# M01 — Parameter Floor Bypass (`m < 8*p` or `t == 0`)

- **Mutant Diff**: `mutants/m01_params_allow_m_lt_8p_or_zero_t.diff`
- **Upstream Target**: `argon2/src/params.rs` (`Params::new`)
- **Violation**: Weakens `m_cost < p_cost * 8` to `m_cost < p_cost * 4` and drops `t_cost < Params::MIN_T_COST`.
- **Lean Disproof**: `Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.disproof_buggy_violates_spec`
- **Rust Witness**: `witness_m01_params_floor_bypass` (`WITNESS_M01_PARAMS_FLOOR_BYPASSED`)
