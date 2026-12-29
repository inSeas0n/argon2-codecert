/-
  Argon2CodeCert.Proofs.AddressingModeProofs — Constructive Proofs for Argon2id Pass-0 Split
  Pure-Init Lean 4.37.0; strictly definition-free (Kernel #6 PASS_TRUSTED_CLOSURE); zero Classical.choice/Quot.sound.
-/

import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.AddressingMode

namespace Argon2CodeCert.Proofs

open ConstellationCore.Protocol
open Argon2CodeCert.Spec

theorem argon2d_never_data_independent (pass slice : Nat) :
    dataIndependentAddressing 0 pass slice = false := by
  unfold dataIndependentAddressing ARGON2_SYNC_POINTS
  apply decide_eq_false
  intro h
  rcases h with h1 | ⟨h2, _, _⟩
  · exact (by decide : (0 : Nat) ≠ 1) h1
  · exact (by decide : (0 : Nat) ≠ 2) h2

theorem argon2i_always_data_independent (pass slice : Nat) :
    dataIndependentAddressing 1 pass slice = true := by
  unfold dataIndependentAddressing ARGON2_SYNC_POINTS
  exact decide_eq_true (Or.inl rfl)

theorem argon2id_pass0_first_half_data_independent (slice : Nat) (h : slice < 2) :
    dataIndependentAddressing 2 0 slice = true := by
  unfold dataIndependentAddressing ARGON2_SYNC_POINTS
  exact decide_eq_true (Or.inr ⟨rfl, rfl, h⟩)

theorem argon2id_pass0_second_half_data_dependent (slice : Nat) (h : 2 ≤ slice) :
    dataIndependentAddressing 2 0 slice = false := by
  unfold dataIndependentAddressing ARGON2_SYNC_POINTS
  apply decide_eq_false
  intro hc
  rcases hc with h1 | ⟨_, _, hlt⟩
  · exact (by decide : (2 : Nat) ≠ 1) h1
  · exact Nat.not_lt_of_ge h hlt

theorem argon2id_later_pass_data_dependent (pass slice : Nat) (h : 0 < pass) :
    dataIndependentAddressing 2 pass slice = false := by
  unfold dataIndependentAddressing ARGON2_SYNC_POINTS
  apply decide_eq_false
  intro hc
  rcases hc with h1 | ⟨_, hp0, _⟩
  · exact (by decide : (2 : Nat) ≠ 1) h1
  · exact Nat.ne_of_gt h hp0

theorem argon2id_post_first_half_data_dependent (pass slice : Nat) (h : 0 < pass ∨ 2 ≤ slice) :
    dataIndependentAddressing 2 pass slice = false := by
  rcases h with hp | hs
  · exact argon2id_later_pass_data_dependent pass slice hp
  · unfold dataIndependentAddressing ARGON2_SYNC_POINTS
    apply decide_eq_false
    intro hc
    rcases hc with h1 | ⟨_, _, hlt⟩
    · exact (by decide : (2 : Nat) ≠ 1) h1
    · exact Nat.not_lt_of_ge hs hlt

theorem argon2id_pass0_trace_safe :
    Argon2idPass0TraceSafe argon2idPass0Sys pass0StateIndep := by
  apply inv_holds_all_reachable argon2idPass0Sys (fun s => pass0StateIndep s = true)
  constructor
  · intro s hinit
    unfold pass0StateIndep
    rcases hinit with ⟨ha, hp, hs⟩
    rw [ha, hp, hs]
    exact argon2id_pass0_first_half_data_independent 0 (by decide)
  · intro s s' _ hstep
    unfold pass0StateIndep
    rcases hstep with ⟨_, _, _, ha', hp', hs'⟩
    rw [ha', hp', hs']
    exact argon2id_pass0_first_half_data_independent 1 (by decide)

theorem version_0x13_pass_gt0_xors (pass : Nat) (h : 0 < pass) :
    xorOverwriteMode 19 pass = true := by
  unfold xorOverwriteMode
  exact decide_eq_true ⟨rfl, h⟩

theorem version_0x10_never_xors (pass : Nat) :
    xorOverwriteMode 16 pass = false := by
  unfold xorOverwriteMode
  apply decide_eq_false
  intro h
  exact (by decide : (16 : Nat) ≠ 19) h.1

theorem version_pass0_always_overwrites (ver : Nat) :
    xorOverwriteMode ver 0 = false := by
  unfold xorOverwriteMode
  apply decide_eq_false
  intro h
  exact Nat.lt_irrefl 0 h.2

theorem parseAlgName_roundtrip (a : Argon2Alg) :
    match a with
    | .argon2d => parseAlgName "argon2d" = some .argon2d
    | .argon2i => parseAlgName "argon2i" = some .argon2i
    | .argon2id => parseAlgName "argon2id" = some .argon2id := by
  cases a <;> rfl

theorem parseVerCode_roundtrip (v : Argon2Ver) :
    parseVerCode (verToNat v) = some v := by
  cases v <;> rfl

theorem argon2id_side_channel_split_spec_sound :
    Argon2idSideChannelSplitSpec dataIndependentAddressing :=
  ⟨argon2d_never_data_independent, argon2i_always_data_independent,
   argon2id_pass0_first_half_data_independent, argon2id_post_first_half_data_dependent⟩

end Argon2CodeCert.Proofs
