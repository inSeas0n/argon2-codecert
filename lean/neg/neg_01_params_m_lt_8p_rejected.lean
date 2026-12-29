import Argon2CodeCert.Spec.ParamsSegment

open Argon2CodeCert.Spec

/-- Negative control 01: `m = 15 < 8 * p = 16` MUST NOT be accepted. -/
theorem neg_01_params_m_lt_8p_rejected : validateParams 15 1 2 32 = true := by decide
