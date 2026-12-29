import Vendor.ConstellationCoreSingle
import Argon2CodeCert.BugInjection.Mutants.M01_ParamsFloorBypass.Witness

namespace Argon2CodeCert.BugInjection.M01_ParamsFloorBypass

open ConstellationCore.BugCert

private theorem m01_clean_rejects_m :
    cleanValidateParams witnessM witnessT witnessP witnessTag = false := rfl

private theorem m01_buggy_accepts_m :
    buggyValidateParams witnessM witnessT witnessP witnessTag = true := rfl

private theorem m01_clean_rejects_zero_t :
    cleanValidateParams witnessZeroTM witnessZeroTT witnessZeroTP witnessTag = false := rfl

private theorem m01_buggy_accepts_zero_t :
    buggyValidateParams witnessZeroTM witnessZeroTT witnessZeroTP witnessTag = true := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanValidateParams witnessM witnessT witnessP witnessTag = false ∧
    buggyValidateParams witnessM witnessT witnessP witnessTag = true ∧
    cleanValidateParams witnessZeroTM witnessZeroTT witnessZeroTP witnessTag = false ∧
    buggyValidateParams witnessZeroTM witnessZeroTT witnessZeroTP witnessTag = true ∧
    cleanValidateParams ≠ buggyValidateParams := by
  refine ⟨m01_clean_rejects_m, m01_buggy_accepts_m,
          m01_clean_rejects_zero_t, m01_buggy_accepts_zero_t, ?_⟩
  intro heq
  have h := congrArg (fun f => f witnessM witnessT witnessP witnessTag) heq
  rw [m01_clean_rejects_m, m01_buggy_accepts_m] at h
  exact Bool.noConfusion h

end Argon2CodeCert.BugInjection.M01_ParamsFloorBypass
