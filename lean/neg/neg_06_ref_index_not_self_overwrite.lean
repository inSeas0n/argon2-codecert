import Argon2CodeCert.Spec.RefBlockIndex

open Argon2CodeCert.Spec

/-- Negative control 06: quadratic reference mapping MUST NOT self-overwrite `cur = 2`. -/
theorem neg_06_ref_index_not_self_overwrite :
    refLaneIndex 0 0 4 2 true 0 = 2 := by decide
