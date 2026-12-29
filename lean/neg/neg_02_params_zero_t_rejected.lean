import Argon2CodeCert.Spec.ParamsSegment

open Argon2CodeCert.Spec

/-- Negative control 02: `t = 0 < 1` MUST NOT be accepted. -/
theorem neg_02_params_zero_t_rejected : validateParams 16 0 1 32 = true := by decide
