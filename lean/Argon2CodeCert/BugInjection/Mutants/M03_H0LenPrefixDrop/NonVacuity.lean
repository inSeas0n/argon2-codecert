import Argon2CodeCert.BugInjection.Mutants.M03_H0LenPrefixDrop.Witness

namespace Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop

private theorem m03_buggy_collides :
    buggyEncodeH0Pair witnessPwd1 witnessSalt1 = buggyEncodeH0Pair witnessPwd2 witnessSalt2 := rfl

private theorem m03_clean_separates :
    cleanEncodeH0Pair witnessPwd1 witnessSalt1 ≠ cleanEncodeH0Pair witnessPwd2 witnessSalt2 := by
  decide

theorem nonvacuity_clean_ne_buggy :
    cleanEncodeH0Pair witnessPwd1 witnessSalt1 ≠ cleanEncodeH0Pair witnessPwd2 witnessSalt2 ∧
    buggyEncodeH0Pair witnessPwd1 witnessSalt1 = buggyEncodeH0Pair witnessPwd2 witnessSalt2 ∧
    cleanEncodeH0Pair ≠ buggyEncodeH0Pair := by
  refine ⟨m03_clean_separates, m03_buggy_collides, ?_⟩
  intro heq
  have h1 := congrArg (fun f => f witnessPwd1 witnessSalt1) heq
  have h2 := congrArg (fun f => f witnessPwd2 witnessSalt2) heq
  apply m03_clean_separates
  rw [h1, h2]
  exact m03_buggy_collides

end Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop
