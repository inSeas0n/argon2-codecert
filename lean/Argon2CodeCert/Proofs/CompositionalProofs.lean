/-
  Argon2CodeCert.Proofs.CompositionalProofs — End-to-End Crown, ESC-05 Non-Vacuity & Corpus Balance
  Pure-Init Lean 4.37.0; strictly definition-free (Kernel #6 PASS_TRUSTED_CLOSURE); <= {propext}.
-/

import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.ParamsSegment
import Argon2CodeCert.Spec.H0AndHPrime
import Argon2CodeCert.Spec.AddressingMode
import Argon2CodeCert.Spec.RefBlockIndex
import Argon2CodeCert.Spec.VectorSchema
import Argon2CodeCert.Proofs.ParamsSegmentProofs
import Argon2CodeCert.Proofs.H0AndHPrimeProofs
import Argon2CodeCert.Proofs.AddressingModeProofs
import Argon2CodeCert.Proofs.RefBlockIndexProofs

namespace Argon2CodeCert.Proofs

open Argon2CodeCert.Spec

/-- Compositional end-to-end crown theorem binding all four RFC 9106 Argon2 security pillars
    plus `ConstellationCore.Protocol.TransSys` Pass-0 trace preservation. -/
theorem argon2_end_to_end_security_sound :
    Argon2EndToEndSafe
      validateParams segmentLength laneLength blockCount
      encodeH0Pair hPrimeTotalLen hPrimeBlockCount
      dataIndependentAddressing argon2idPass0Sys pass0StateIndep
      referenceAreaSize mapQuadratic refLaneIndex :=
  ⟨rfc9106_params_segment_spec_sound,
   h0_and_hprime_binding_spec_sound,
   argon2id_side_channel_split_spec_sound,
   argon2id_pass0_trace_safe,
   ref_block_window_no_overwrite_spec_sound⟩

/-- Full-spec ESC-05 non-vacuity inhabitant simultaneously instantiating every Tier-1 predicate
    with constructive executable functions. -/
theorem argon2_nonvacuity_full_spec_inhabited :
    ∃ (vp : Nat → Nat → Nat → Nat → Bool)
      (sl ll bc : Nat → Nat → Nat)
      (eh0 : List Nat → List Nat → List Nat)
      (hpl : Nat → Option Nat)
      (hpb : Nat → Nat)
      (idi : Nat → Nat → Nat → Bool)
      (ra : Nat → Nat → Nat → Nat → Bool → Nat)
      (mq : Nat → Nat → Nat)
      (rli : Nat → Nat → Nat → Nat → Bool → Nat → Nat),
      Argon2EndToEndSafe vp sl ll bc eh0 hpl hpb idi argon2idPass0Sys pass0StateIndep ra mq rli :=
  ⟨validateParams, segmentLength, laneLength, blockCount,
   encodeH0Pair, hPrimeTotalLen, hPrimeBlockCount,
   dataIndependentAddressing, referenceAreaSize, mapQuadratic, refLaneIndex,
   argon2_end_to_end_security_sound⟩

private theorem countAccept_append (xs ys : List Argon2Vector) :
    countAccept (xs ++ ys) = countAccept xs + countAccept ys := by
  induction xs with
  | nil => simp [countAccept]
  | cons _ tl ih => simp [countAccept, ih, Nat.add_assoc]

private theorem countReject_append (xs ys : List Argon2Vector) :
    countReject (xs ++ ys) = countReject xs + countReject ys := by
  induction xs with
  | nil => simp [countReject]
  | cons _ tl ih => simp [countReject, ih, Nat.add_assoc]

private theorem allLeanAgree_append (xs ys : List Argon2Vector) :
    allLeanAgree (xs ++ ys) = (allLeanAgree xs && allLeanAgree ys) := by
  induction xs with
  | nil => simp [allLeanAgree]
  | cons _ tl ih => simp [allLeanAgree, ih, Bool.and_assoc]

theorem paramsSegmentVectors_counts :
    paramsSegmentVectors.length = 32 ∧
    countAccept paramsSegmentVectors = 16 ∧
    countReject paramsSegmentVectors = 16 ∧
    allLeanAgree paramsSegmentVectors = true := by decide

theorem h0HPrimeVectors_counts :
    h0HPrimeVectors.length = 32 ∧
    countAccept h0HPrimeVectors = 16 ∧
    countReject h0HPrimeVectors = 16 ∧
    allLeanAgree h0HPrimeVectors = true := by decide

theorem addressingModeVectors_counts :
    addressingModeVectors.length = 32 ∧
    countAccept addressingModeVectors = 16 ∧
    countReject addressingModeVectors = 16 ∧
    allLeanAgree addressingModeVectors = true := by decide

theorem refWindowVectors_counts :
    refWindowVectors.length = 32 ∧
    countAccept refWindowVectors = 16 ∧
    countReject refWindowVectors = 16 ∧
    allLeanAgree refWindowVectors = true := by decide

theorem rfc9106KatVectors_counts :
    rfc9106KatVectors.length = 32 ∧
    countAccept rfc9106KatVectors = 16 ∧
    countReject rfc9106KatVectors = 16 ∧
    allLeanAgree rfc9106KatVectors = true := by decide

theorem golden_corpus_balanced_160 :
    allGoldenVectors.length = 160 ∧
    countAccept allGoldenVectors = 80 ∧
    countReject allGoldenVectors = 80 ∧
    allLeanAgree allGoldenVectors = true := by
  have h1 := paramsSegmentVectors_counts
  have h2 := h0HPrimeVectors_counts
  have h3 := addressingModeVectors_counts
  have h4 := refWindowVectors_counts
  have h5 := rfc9106KatVectors_counts
  unfold allGoldenVectors
  simp only [List.length_append, countAccept_append, countReject_append, allLeanAgree_append,
             h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
             h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
             h3.1, h3.2.1, h3.2.2.1, h3.2.2.2,
             h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
             h5.1, h5.2.1, h5.2.2.1, h5.2.2.2]
  decide

end Argon2CodeCert.Proofs
