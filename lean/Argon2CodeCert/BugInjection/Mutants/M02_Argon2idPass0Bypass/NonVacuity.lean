import Argon2CodeCert.BugInjection.Mutants.M02_Argon2idPass0Bypass.Witness

namespace Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass

private theorem m02_clean_indep_s0 :
    cleanDataIndependentAddressing witnessAlg witnessPass witnessSlice0 = true := rfl

private theorem m02_buggy_dep_s0 :
    buggyDataIndependentAddressing witnessAlg witnessPass witnessSlice0 = false := rfl

private theorem m02_clean_indep_s1 :
    cleanDataIndependentAddressing witnessAlg witnessPass witnessSlice1 = true := rfl

private theorem m02_buggy_dep_s1 :
    buggyDataIndependentAddressing witnessAlg witnessPass witnessSlice1 = false := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanDataIndependentAddressing witnessAlg witnessPass witnessSlice0 = true ∧
    buggyDataIndependentAddressing witnessAlg witnessPass witnessSlice0 = false ∧
    cleanDataIndependentAddressing witnessAlg witnessPass witnessSlice1 = true ∧
    buggyDataIndependentAddressing witnessAlg witnessPass witnessSlice1 = false ∧
    cleanDataIndependentAddressing ≠ buggyDataIndependentAddressing := by
  refine ⟨m02_clean_indep_s0, m02_buggy_dep_s0, m02_clean_indep_s1, m02_buggy_dep_s1, ?_⟩
  intro heq
  have h := congrArg (fun f => f witnessAlg witnessPass witnessSlice0) heq
  rw [m02_clean_indep_s0, m02_buggy_dep_s0] at h
  exact Bool.noConfusion h

end Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass
