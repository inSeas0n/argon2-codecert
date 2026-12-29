/-
  Argon2CodeCert.BugInjection.All — Aggregated Re-Export & Dynamically Computed Slot Summary
  for all 4 BugInjection Mutant Slots (M01..M04) via `ConstellationCore.BugCert`.
  Pure-Init Lean 4.37.0; strictly <= {propext}.
-/

import Vendor.ConstellationCoreSingle
import Argon2CodeCert.BugInjection.Mutants.M01_ParamsFloorBypass.Witness
import Argon2CodeCert.BugInjection.Mutants.M01_ParamsFloorBypass.NonVacuity
import Argon2CodeCert.BugInjection.Mutants.M01_ParamsFloorBypass.Disproof
import Argon2CodeCert.BugInjection.Mutants.M02_Argon2idPass0Bypass.Witness
import Argon2CodeCert.BugInjection.Mutants.M02_Argon2idPass0Bypass.NonVacuity
import Argon2CodeCert.BugInjection.Mutants.M02_Argon2idPass0Bypass.Disproof
import Argon2CodeCert.BugInjection.Mutants.M03_H0LenPrefixDrop.Witness
import Argon2CodeCert.BugInjection.Mutants.M03_H0LenPrefixDrop.NonVacuity
import Argon2CodeCert.BugInjection.Mutants.M03_H0LenPrefixDrop.Disproof
import Argon2CodeCert.BugInjection.Mutants.M04_RefWindowOob.Witness
import Argon2CodeCert.BugInjection.Mutants.M04_RefWindowOob.NonVacuity
import Argon2CodeCert.BugInjection.Mutants.M04_RefWindowOob.Disproof

namespace Argon2CodeCert.BugInjection

open ConstellationCore.BugCert
open Argon2CodeCert.Spec

/-- Convert a live computed separation boolean into a `ConstellationCore.BugCert.ClauseResult`. -/
def argon2SlotClause (ok : Bool) (code : Nat) : ClauseResult :=
  match ok with
  | true => .pass
  | false => .fail code

/-- Dynamically computed `ConstellationCore.BugCert.SlotSummary` list across all 4 mutant slots. -/
def allBugSlotSummaries : List SlotSummary :=
  [ { slotId := 1, clauses := [
      argon2SlotClause
        (!M01_ParamsFloorBypass.cleanValidateParams
            M01_ParamsFloorBypass.witnessM M01_ParamsFloorBypass.witnessT
            M01_ParamsFloorBypass.witnessP M01_ParamsFloorBypass.witnessTag &&
         M01_ParamsFloorBypass.buggyValidateParams
            M01_ParamsFloorBypass.witnessM M01_ParamsFloorBypass.witnessT
            M01_ParamsFloorBypass.witnessP M01_ParamsFloorBypass.witnessTag &&
         !M01_ParamsFloorBypass.cleanValidateParams
            M01_ParamsFloorBypass.witnessZeroTM M01_ParamsFloorBypass.witnessZeroTT
            M01_ParamsFloorBypass.witnessZeroTP M01_ParamsFloorBypass.witnessTag &&
         M01_ParamsFloorBypass.buggyValidateParams
            M01_ParamsFloorBypass.witnessZeroTM M01_ParamsFloorBypass.witnessZeroTT
            M01_ParamsFloorBypass.witnessZeroTP M01_ParamsFloorBypass.witnessTag) 201 ] }
  , { slotId := 2, clauses := [
      argon2SlotClause
        (M02_Argon2idPass0Bypass.cleanDataIndependentAddressing
            M02_Argon2idPass0Bypass.witnessAlg M02_Argon2idPass0Bypass.witnessPass
            M02_Argon2idPass0Bypass.witnessSlice0 &&
         !M02_Argon2idPass0Bypass.buggyDataIndependentAddressing
            M02_Argon2idPass0Bypass.witnessAlg M02_Argon2idPass0Bypass.witnessPass
            M02_Argon2idPass0Bypass.witnessSlice0) 202 ] }
  , { slotId := 3, clauses := [
      argon2SlotClause
        (decide (M03_H0LenPrefixDrop.cleanEncodeH0Pair M03_H0LenPrefixDrop.witnessPwd1 M03_H0LenPrefixDrop.witnessSalt1 ≠
                 M03_H0LenPrefixDrop.cleanEncodeH0Pair M03_H0LenPrefixDrop.witnessPwd2 M03_H0LenPrefixDrop.witnessSalt2) &&
         decide (M03_H0LenPrefixDrop.buggyEncodeH0Pair M03_H0LenPrefixDrop.witnessPwd1 M03_H0LenPrefixDrop.witnessSalt1 =
                 M03_H0LenPrefixDrop.buggyEncodeH0Pair M03_H0LenPrefixDrop.witnessPwd2 M03_H0LenPrefixDrop.witnessSalt2)) 203 ] }
  , { slotId := 4, clauses := [
      argon2SlotClause
        (decide (M04_RefWindowOob.cleanMapQuadratic
            (referenceAreaSize M04_RefWindowOob.witnessPass M04_RefWindowOob.witnessSlice
              M04_RefWindowOob.witnessSegLen M04_RefWindowOob.witnessBlock M04_RefWindowOob.witnessSameLane)
            M04_RefWindowOob.witnessJ1 <
            referenceAreaSize M04_RefWindowOob.witnessPass M04_RefWindowOob.witnessSlice
              M04_RefWindowOob.witnessSegLen M04_RefWindowOob.witnessBlock M04_RefWindowOob.witnessSameLane) &&
         decide (referenceAreaSize M04_RefWindowOob.witnessPass M04_RefWindowOob.witnessSlice
              M04_RefWindowOob.witnessSegLen M04_RefWindowOob.witnessBlock M04_RefWindowOob.witnessSameLane ≤
            M04_RefWindowOob.buggyMapQuadratic
              (referenceAreaSize M04_RefWindowOob.witnessPass M04_RefWindowOob.witnessSlice
                M04_RefWindowOob.witnessSegLen M04_RefWindowOob.witnessBlock M04_RefWindowOob.witnessSameLane)
              M04_RefWindowOob.witnessJ1)) 204 ] }
  ]

/-- All 4 live-computed BugInjection mutant slots pass via `ConstellationCore.BugCert.allSlotsPass`. -/
theorem all_bug_slots_pass : allSlotsPass allBugSlotSummaries = true := by decide

/-- Exact BugInjection slot count (`4` live mutants `M01..M04`). -/
theorem all_bug_slots_count_4 : allBugSlotSummaries.length = 4 := rfl

end Argon2CodeCert.BugInjection
