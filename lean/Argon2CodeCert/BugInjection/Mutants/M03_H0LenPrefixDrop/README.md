# M03 — `H_0` Length-Prefix Drop Domain Collision

- **Mutant Diff**: `mutants/m03_h0_drop_salt_len_prefix.diff`
- **Upstream Target**: `argon2/src/lib.rs` (`Argon2::initial_hash`)
- **Violation**: Drops LE32 length prefixes on password and salt in `H_0`, causing distinct inputs `("ab","cdefghijkl")` and `("abc","defghijkl")` to collide to identical Argon2 digests.
- **Lean Disproof**: `Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.disproof_buggy_violates_spec`
- **Rust Witness**: `witness_m03_h0_len_prefix_collision` (`WITNESS_M03_H0_DOMAIN_COLLISION`)
