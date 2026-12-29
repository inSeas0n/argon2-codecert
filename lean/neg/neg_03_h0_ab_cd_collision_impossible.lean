import Argon2CodeCert.Spec.H0AndHPrime

open Argon2CodeCert.Spec

/-- Negative control 03: length-prefixed `H_0` MUST NOT collide on `("ab","cd")` vs `("abc","d")`. -/
theorem neg_03_h0_ab_cd_collision_impossible :
    encodeH0Pair sampleAb sampleCd = encodeH0Pair sampleAbc sampleD := by decide
