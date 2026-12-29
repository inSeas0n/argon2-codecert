import Argon2CodeCert.BugInjection.Mutants.M04_RefWindowOob.Witness

namespace Argon2CodeCert.BugInjection.M04_RefWindowOob

open Argon2CodeCert.Spec

private theorem m04_clean_in_window :
    cleanMapQuadratic (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1 = 3 := rfl

private theorem m04_buggy_oob :
    buggyMapQuadratic (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1 = 4 := rfl

private theorem m04_buggy_hits_current_slice :
    buggyRefLaneIndex witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane witnessJ1 / witnessSegLen = witnessSlice := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanMapQuadratic (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1 = 3 ∧
    buggyMapQuadratic (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1 = 4 ∧
    buggyRefLaneIndex witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane witnessJ1 / witnessSegLen = witnessSlice ∧
    cleanMapQuadratic ≠ buggyMapQuadratic := by
  refine ⟨m04_clean_in_window, m04_buggy_oob, m04_buggy_hits_current_slice, ?_⟩
  intro heq
  have h := congrArg (fun f => f (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1) heq
  rw [m04_clean_in_window, m04_buggy_oob] at h
  exact (by decide : (3 : Nat) ≠ 4) h

end Argon2CodeCert.BugInjection.M04_RefWindowOob
