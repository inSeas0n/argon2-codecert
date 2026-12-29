/-
  Argon2CodeCert.Proofs.RefBlockIndexProofs — Constructive Proofs for RFC 9106 §3.4 Reference Indexing
  Pure-Init Lean 4.37.0; strictly definition-free (Kernel #6 PASS_TRUSTED_CLOSURE); zero Classical.choice/Quot.sound.
-/

import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.RefBlockIndex

namespace Argon2CodeCert.Proofs

open ConstellationCore.CryptoPrim
open Argon2CodeCert.Spec

private theorem sub_one_sub_lt {w y : Nat} (hw : 1 ≤ w) : w - 1 - y < w := by
  have h1 : w - 1 - y ≤ w - 1 := Nat.sub_le (w - 1) y
  have h2 : w - 1 < w := Nat.sub_lt hw (by decide : 0 < 1)
  exact Nat.lt_of_le_of_lt h1 h2

private theorem sub_one_sub_add_one_add {w y : Nat} (hy : y < w) : w - 1 - y + 1 + y = w := by
  have hle : y ≤ w - 1 := Nat.le_sub_one_of_lt hy
  have hw : 1 ≤ w := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  calc w - 1 - y + 1 + y
    _ = w - 1 - y + y + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 y, ← Nat.add_assoc]
    _ = w - 1 + 1 := by rw [Nat.sub_add_cancel hle]
    _ = w := Nat.sub_add_cancel hw

private theorem ge_one_of_ne_zero {n : Nat} (h : n ≠ 0) : 1 ≤ n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

private theorem le_two_of_lt_four_ne_three {s : Nat} (h4 : s < 4) (h3 : s ≠ 3) : s < 3 := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h4) with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (h3 heq)

private theorem div_mod_unique_rb {b q1 r1 q2 r2 : Nat}
    (hr1 : r1 < b) (hr2 : r2 < b) (h : b * q1 + r1 = b * q2 + r2) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    cases Nat.lt_trichotomy q1 q2 with
    | inl hlt =>
      have h1 : b * q1 + r1 < b * (q1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left hr1 _
      have h2 : b * (q1 + 1) ≤ b * q2 := Nat.mul_le_mul_left b hlt
      have h3 : b * q1 + r1 < b * q2 + r2 :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)
      rw [h] at h3
      exact False.elim (Nat.lt_irrefl _ h3)
    | inr hor =>
      cases hor with
      | inl heq => exact heq
      | inr hgt =>
        have h1 : b * q2 + r2 < b * (q2 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.add_lt_add_left hr2 _
        have h2 : b * (q2 + 1) ≤ b * q1 := Nat.mul_le_mul_left b hgt
        have h3 : b * q2 + r2 < b * q1 + r1 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)
        rw [h] at h3
        exact False.elim (Nat.lt_irrefl _ h3)
  subst hq
  exact ⟨rfl, Nat.add_left_cancel h⟩

private theorem div_lt_of_lt_mul_rb {n a b : Nat} (_hb : 0 < b) (h : n < a * b) : n / b < a := by
  cases Nat.decLt (n / b) a with
  | isTrue hlt => exact hlt
  | isFalse hge =>
    have hle : a ≤ n / b := Nat.le_of_not_lt hge
    have hmul : a * b ≤ n := by
      rw [Nat.mul_comm a b]
      exact Nat.le_trans (Nat.mul_le_mul_left b hle) (Nat.mul_div_le n b)
    exact False.elim (Nat.not_lt_of_ge hmul h)

private theorem mul_add_div_lt_rb {b q r : Nat} (hb : 0 < b) (hr : r < b) :
    (q * b + r) / b = q := by
  have h : b * q + r = b * ((q * b + r) / b) + (q * b + r) % b := by
    rw [Nat.mul_comm b q]
    exact (Nat.div_add_mod (q * b + r) b).symm
  exact (div_mod_unique_rb hr (Nat.mod_lt _ hb) h).1.symm

private theorem mul_add_div_gen_rb {b q r : Nat} (hb : 0 < b) :
    (b * q + r) / b = q + r / b := by
  have h1 : b * (q + r / b) + r % b = b * q + r := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod r b]
  have h2 : b * (q + r / b) + r % b = b * ((b * q + r) / b) + (b * q + r) % b :=
    h1.trans (Nat.div_add_mod (b * q + r) b).symm
  exact (div_mod_unique_rb (Nat.mod_lt r hb) (Nat.mod_lt _ hb) h2).1.symm

private theorem mul_add_mod_lt_rb {b q r : Nat} (hb : 0 < b) (hr : r < b) :
    (q * b + r) % b = r := by
  have h : b * q + r = b * ((q * b + r) / b) + (q * b + r) % b := by
    rw [Nat.mul_comm b q]
    exact (Nat.div_add_mod (q * b + r) b).symm
  exact (div_mod_unique_rb hr (Nat.mod_lt _ hb) h).2.symm

private theorem sq_div_pow32_lt_pow32 (j1 : Nat) (hj1 : j1 < POW32) :
    (j1 * j1) / POW32 < POW32 := by
  have hpos : 0 < POW32 := by unfold POW32; decide
  have hsq : j1 * j1 < POW32 * POW32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j1 (Nat.le_of_lt hj1))
      (Nat.mul_lt_mul_of_pos_right hj1 hpos)
  exact div_lt_of_lt_mul_rb hpos hsq

theorem mapQuadratic_no_underflow (w j1 : Nat) (hw : 1 ≤ w) (hj1 : j1 < POW32) :
    (w * ((j1 * j1) / POW32)) / POW32 < w := by
  have hposP : 0 < POW32 := by unfold POW32; decide
  have hx : (j1 * j1) / POW32 < POW32 := sq_div_pow32_lt_pow32 j1 hj1
  have hprod : w * ((j1 * j1) / POW32) < w * POW32 := Nat.mul_lt_mul_of_pos_left hx hw
  exact div_lt_of_lt_mul_rb hposP hprod

theorem mapQuadratic_u64_no_overflow (w j1 : Nat) (hw : w < POW32) (hj1 : j1 < POW32) :
    w * ((j1 * j1) / POW32) < POW64 := by
  have hx : (j1 * j1) / POW32 < POW32 := sq_div_pow32_lt_pow32 j1 hj1
  have hposP : 0 < POW32 := by unfold POW32; decide
  have hmul : w * ((j1 * j1) / POW32) < POW32 * POW32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left w (Nat.le_of_lt hx))
      (Nat.mul_lt_mul_of_pos_right hw hposP)
  have hpow : POW32 * POW32 = POW64 := by unfold POW32 POW64; decide
  rw [hpow] at hmul
  exact hmul

theorem mapQuadratic_lt_w (w j1 : Nat) (hw : 1 ≤ w) (_hj1 : j1 < POW32) :
    mapQuadratic w j1 < w :=
  sub_one_sub_lt hw

theorem mapQuadratic_exact_partition (w j1 : Nat) (hw : 1 ≤ w) (hj1 : j1 < POW32) :
    mapQuadratic w j1 + 1 + (w * ((j1 * j1) / POW32)) / POW32 = w :=
  sub_one_sub_add_one_add (mapQuadratic_no_underflow w j1 hw hj1)

theorem referenceAreaSize_pos (pass slice segLen block : Nat) (sameLane : Bool)
    (hseg : 2 ≤ segLen) (_hslice : slice < ARGON2_SYNC_POINTS) (_hblk : block < segLen)
    (hp0s0 : pass = 0 → slice = 0 → 2 ≤ block ∧ sameLane = true) :
    1 ≤ referenceAreaSize pass slice segLen block sameLane := by
  unfold referenceAreaSize
  cases Nat.decEq pass 0 with
  | isTrue hp =>
    simp only [hp, ↓reduceIte]
    cases Nat.decEq slice 0 with
    | isTrue hs =>
      simp only [hs, ↓reduceIte]
      exact Nat.le_sub_of_add_le (hp0s0 hp hs).1
    | isFalse hs =>
      simp only [hs, ↓reduceIte]
      have hge1 : 1 ≤ slice := ge_one_of_ne_zero hs
      have h2 : 2 ≤ slice * segLen := by
        have h1 : 1 * 2 ≤ slice * segLen := Nat.mul_le_mul hge1 hseg
        simpa using h1
      cases sameLane with
      | true =>
        simp only [↓reduceIte]
        exact Nat.le_sub_of_add_le (Nat.le_trans h2 (Nat.le_add_right _ block))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases Nat.decEq block 0 with
        | isTrue hb => simp only [hb, ↓reduceIte]; exact Nat.le_sub_of_add_le h2
        | isFalse hb => simp only [hb, ↓reduceIte, Nat.sub_zero]; exact Nat.le_trans (by decide : 1 ≤ 2) h2
  | isFalse hp =>
    simp only [hp, ↓reduceIte]
    have h6 : 6 ≤ 3 * segLen := Nat.mul_le_mul_left 3 hseg
    cases sameLane with
    | true =>
      simp only [↓reduceIte]
      exact Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 ≤ 6) (Nat.le_trans h6 (Nat.le_add_right _ block)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.decEq block 0 with
      | isTrue hb => simp only [hb, ↓reduceIte]; exact Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 ≤ 6) h6)
      | isFalse hb => simp only [hb, ↓reduceIte, Nat.sub_zero]; exact Nat.le_trans (by decide : 1 ≤ 6) h6

theorem refLaneIndex_lt_laneLen (pass slice segLen block : Nat) (sameLane : Bool) (j1 : Nat)
    (hseg : 2 ≤ segLen) :
    refLaneIndex pass slice segLen block sameLane j1 < 4 * segLen := by
  dsimp only [refLaneIndex, ARGON2_SYNC_POINTS]
  exact Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hseg))

theorem refLaneOf_lt_p (pass slice lane p j2 : Nat) (hp : 1 ≤ p) (hlane : lane < p) :
    refLaneOf pass slice lane p j2 < p := by
  unfold refLaneOf
  split
  · exact hlane
  · exact Nat.mod_lt j2 hp

theorem refGlobalIndex_lt_blockCount (p pass slice lane segLen block j1 j2 : Nat)
    (hp : 1 ≤ p) (hlane : lane < p) (hseg : 2 ≤ segLen) :
    refGlobalIndex p pass slice lane segLen block j1 j2 < p * (4 * segLen) := by
  dsimp only [refGlobalIndex, ARGON2_SYNC_POINTS]
  have hrl : refLaneOf pass slice lane p j2 < p := refLaneOf_lt_p pass slice lane p j2 hp hlane
  have hli : refLaneIndex pass slice segLen block (decide (refLaneOf pass slice lane p j2 = lane)) j1 < 4 * segLen :=
    refLaneIndex_lt_laneLen pass slice segLen block _ j1 hseg
  have hmul : (refLaneOf pass slice lane p j2 + 1) * (4 * segLen) ≤ p * (4 * segLen) :=
    Nat.mul_le_mul_right (4 * segLen) hrl
  rw [Nat.add_mul, Nat.one_mul] at hmul
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hli _) hmul

private theorem mod_ne_of_between_lt (x cur L : Nat) (hgt : cur < x) (hlt : x < L + cur) (hcur : cur < L) :
    x % L ≠ cur := by
  cases Nat.decLt x L with
  | isTrue hxL =>
    rw [Nat.mod_eq_of_lt hxL]
    exact Nat.ne_of_gt hgt
  | isFalse hxGe =>
    have hle : L ≤ x := Nat.le_of_not_lt hxGe
    have hsubLtCur : x - L < cur := by
      have h1 : x - L + L < cur + L := by
        rw [Nat.sub_add_cancel hle, Nat.add_comm cur L]
        exact hlt
      exact Nat.lt_of_add_lt_add_right h1
    have hsubLtL : x - L < L := Nat.lt_trans hsubLtCur hcur
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsubLtL]
    exact Nat.ne_of_lt hsubLtCur

private theorem cur_lt_laneLen (slice segLen block : Nat) (hslice : slice < 4) (hblk : block < segLen) :
    slice * segLen + block < 4 * segLen := by
  have h1 : slice * segLen + block < slice * segLen + segLen := Nat.add_lt_add_left hblk _
  have h2 : slice * segLen + segLen = (slice + 1) * segLen := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (slice + 1) * segLen ≤ 4 * segLen := Nat.mul_le_mul_right segLen hslice
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 h3

theorem refLaneIndex_ne_cur_sameLane (pass slice segLen block j1 : Nat)
    (hseg : 2 ≤ segLen) (hslice : slice < ARGON2_SYNC_POINTS) (hblk : block < segLen)
    (hp0s0 : pass = 0 → slice = 0 → 2 ≤ block ∧ true = true)
    (hj1 : j1 < POW32) :
    refLaneIndex pass slice segLen block true j1 ≠ slice * segLen + block := by
  have hwPos : 1 ≤ referenceAreaSize pass slice segLen block true :=
    referenceAreaSize_pos pass slice segLen block true hseg hslice hblk hp0s0
  have hzLt : mapQuadratic (referenceAreaSize pass slice segLen block true) j1 <
      referenceAreaSize pass slice segLen block true :=
    mapQuadratic_lt_w _ j1 hwPos hj1
  have hcurLt : slice * segLen + block < 4 * segLen := cur_lt_laneLen slice segLen block hslice hblk
  dsimp only [refLaneIndex, startPosition, referenceAreaSize, ARGON2_SYNC_POINTS] at hzLt ⊢
  cases Nat.decEq pass 0 with
  | isTrue hp =>
    simp only [hp, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hzLt ⊢
    cases Nat.decEq slice 0 with
    | isTrue hs =>
      simp only [hs, ↓reduceIte] at hzLt ⊢
      have hzLtBlk : mapQuadratic (block - 1) j1 < block :=
        Nat.lt_of_lt_of_le hzLt (Nat.sub_le block 1)
      have hzLtL : 0 + mapQuadratic (block - 1) j1 < 4 * segLen := by
        rw [Nat.zero_add]
        exact Nat.lt_of_lt_of_le hzLtBlk (Nat.le_of_lt (by simpa [hs] using hcurLt))
      rw [Nat.mod_eq_of_lt hzLtL, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
      exact Nat.ne_of_lt hzLtBlk
    | isFalse hs =>
      simp only [hs, ↓reduceIte] at hzLt ⊢
      have hzLtCur : mapQuadratic (slice * segLen + block - 1) j1 < slice * segLen + block :=
        Nat.lt_of_lt_of_le hzLt (Nat.sub_le _ 1)
      have hzLtL : 0 + mapQuadratic (slice * segLen + block - 1) j1 < 4 * segLen := by
        rw [Nat.zero_add]
        exact Nat.lt_trans hzLtCur hcurLt
      rw [Nat.mod_eq_of_lt hzLtL, Nat.zero_add]
      exact Nat.ne_of_lt hzLtCur
  | isFalse hp =>
    simp only [hp, ↓reduceIte] at hzLt ⊢
    cases Nat.decEq slice 3 with
    | isTrue hs3 =>
      simp only [hs3, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      have hzLtCur : mapQuadratic (3 * segLen + block - 1) j1 < 3 * segLen + block :=
        Nat.lt_of_lt_of_le hzLt (Nat.sub_le _ 1)
      have hzLtL : 0 + mapQuadratic (3 * segLen + block - 1) j1 < 4 * segLen := by
        rw [Nat.zero_add]
        exact Nat.lt_trans hzLtCur (by simpa [hs3] using hcurLt)
      rw [Nat.mod_eq_of_lt hzLtL, Nat.zero_add]
      exact Nat.ne_of_lt hzLtCur
    | isFalse hs3 =>
      simp only [hp, hs3, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have hgt : slice * segLen + block <
          (slice + 1) * segLen + mapQuadratic (3 * segLen + block - 1) j1 := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hblk _) (Nat.le_add_right _ _)
      have hlt : (slice + 1) * segLen + mapQuadratic (3 * segLen + block - 1) j1 <
          4 * segLen + (slice * segLen + block) := by
        have h1 : mapQuadratic (3 * segLen + block - 1) j1 < 3 * segLen + block :=
          Nat.lt_of_lt_of_le hzLt (Nat.sub_le _ 1)
        have h2 : (slice + 1) * segLen + mapQuadratic (3 * segLen + block - 1) j1 <
            (slice + 1) * segLen + (3 * segLen + block) := Nat.add_lt_add_left h1 _
        have h3 : (slice + 1) * segLen + (3 * segLen + block) = 4 * segLen + (slice * segLen + block) := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← Nat.add_assoc]
          have h4 : slice * segLen + segLen + 3 * segLen = 4 * segLen + slice * segLen := by
            rw [Nat.add_assoc, Nat.add_comm segLen (3 * segLen), ← Nat.succ_mul 3 segLen]
            exact Nat.add_comm _ _
          rw [h4, Nat.add_assoc]
        rw [h3] at h2
        exact h2
      exact mod_ne_of_between_lt _ (slice * segLen + block) (4 * segLen) hgt hlt hcurLt

private theorem shifted_mod_div_ne_slice (slice segLen z : Nat)
    (hseg : 2 ≤ segLen) (hslice : slice < 3) (hz : z < 3 * segLen) :
    ((slice + 1) * segLen + z) % (4 * segLen) / segLen ≠ slice := by
  have hsegPos : 0 < segLen := Nat.lt_of_lt_of_le (by decide : 0 < 2) hseg
  cases Nat.decLt ((slice + 1) * segLen + z) (4 * segLen) with
  | isTrue hxL =>
    rw [Nat.mod_eq_of_lt hxL]
    have hge : (slice + 1) * segLen ≤ (slice + 1) * segLen + z := Nat.le_add_right _ _
    have hdivGe : slice + 1 ≤ ((slice + 1) * segLen + z) / segLen :=
      (Nat.le_div_iff_mul_le hsegPos).2 hge
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self slice) hdivGe)
  | isFalse hxGe =>
    have hle : 4 * segLen ≤ (slice + 1) * segLen + z := Nat.le_of_not_lt hxGe
    have hsumLt : (slice + 1) * segLen + z < slice * segLen + 4 * segLen := by
      have h1 : (slice + 1) * segLen + z < (slice + 1) * segLen + 3 * segLen :=
        Nat.add_lt_add_left hz _
      have h2 : (slice + 1) * segLen + 3 * segLen = slice * segLen + 4 * segLen := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm segLen (3 * segLen), ← Nat.succ_mul 3 segLen]
      rw [h2] at h1
      exact h1
    have hsubLt : (slice + 1) * segLen + z - 4 * segLen < slice * segLen := by
      have h1 : ((slice + 1) * segLen + z - 4 * segLen) + 4 * segLen < slice * segLen + 4 * segLen := by
        rw [Nat.sub_add_cancel hle]
        exact hsumLt
      exact Nat.lt_of_add_lt_add_right h1
    have hsubL : (slice + 1) * segLen + z - 4 * segLen < 4 * segLen :=
      Nat.lt_of_lt_of_le hsubLt (Nat.mul_le_mul_right segLen (Nat.le_trans (Nat.le_of_lt hslice) (by decide)))
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsubL]
    have hdivLt : ((slice + 1) * segLen + z - 4 * segLen) / segLen < slice :=
      (Nat.div_lt_iff_lt_mul hsegPos).2 hsubLt
    exact Nat.ne_of_lt hdivLt

theorem refLaneIndex_slice_ne_cur_otherLane (pass slice segLen block j1 : Nat)
    (hseg : 2 ≤ segLen) (hslice : slice < ARGON2_SYNC_POINTS) (hblk : block < segLen)
    (hp0s0 : pass = 0 → slice = 0 → 2 ≤ block ∧ false = true)
    (hj1 : j1 < POW32) :
    refLaneIndex pass slice segLen block false j1 / segLen ≠ slice := by
  have hwPos : 1 ≤ referenceAreaSize pass slice segLen block false :=
    referenceAreaSize_pos pass slice segLen block false hseg hslice hblk hp0s0
  have hzLt : mapQuadratic (referenceAreaSize pass slice segLen block false) j1 <
      referenceAreaSize pass slice segLen block false :=
    mapQuadratic_lt_w _ j1 hwPos hj1
  have hsegPos : 0 < segLen := Nat.lt_of_lt_of_le (by decide : 0 < 2) hseg
  dsimp only [refLaneIndex, startPosition, referenceAreaSize, ARGON2_SYNC_POINTS] at hzLt ⊢
  cases Nat.decEq pass 0 with
  | isTrue hp =>
    have hsNe0 : slice ≠ 0 := fun hs0 => Bool.noConfusion (hp0s0 hp hs0).2
    simp only [hp, hsNe0, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hzLt ⊢
    have hltSlice : mapQuadratic (slice * segLen - if block = 0 then 1 else 0) j1 < slice * segLen :=
      Nat.lt_of_lt_of_le hzLt (Nat.sub_le _ _)
    have hltL : 0 + mapQuadratic (slice * segLen - if block = 0 then 1 else 0) j1 < 4 * segLen := by
      rw [Nat.zero_add]
      exact Nat.lt_of_lt_of_le hltSlice (Nat.mul_le_mul_right segLen (Nat.le_of_lt hslice))
    rw [Nat.mod_eq_of_lt hltL, Nat.zero_add]
    exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hsegPos).2 hltSlice)
  | isFalse hp =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hzLt ⊢
    have hlt3 : mapQuadratic (3 * segLen - if block = 0 then 1 else 0) j1 < 3 * segLen :=
      Nat.lt_of_lt_of_le hzLt (Nat.sub_le _ _)
    cases Nat.decEq slice 3 with
    | isTrue hs3 =>
      simp only [hs3, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      have hltL : 0 + mapQuadratic (3 * segLen - if block = 0 then 1 else 0) j1 < 4 * segLen := by
        rw [Nat.zero_add]
        exact Nat.lt_of_lt_of_le hlt3 (Nat.mul_le_mul_right segLen (by decide))
      rw [Nat.mod_eq_of_lt hltL, Nat.zero_add]
      exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hsegPos).2 hlt3)
    | isFalse hs3 =>
      simp only [hp, hs3, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact shifted_mod_div_ne_slice slice segLen _ hseg (le_two_of_lt_four_ne_three hslice hs3) hlt3

theorem refGlobalIndex_ne_curGlobalIndex (p pass slice lane segLen block j1 j2 : Nat)
    (_hp : 1 ≤ p) (_hlane : lane < p) (hseg : 2 ≤ segLen) (hslice : slice < ARGON2_SYNC_POINTS)
    (hblk : block < segLen) (hp0s0 : pass = 0 → slice = 0 → 2 ≤ block) (hj1 : j1 < POW32) :
    refGlobalIndex p pass slice lane segLen block j1 j2 ≠ curGlobalIndex lane slice segLen block := by
  dsimp only [refGlobalIndex, curGlobalIndex, ARGON2_SYNC_POINTS] at *
  have hli : refLaneIndex pass slice segLen block (decide (refLaneOf pass slice lane p j2 = lane)) j1 < 4 * segLen :=
    refLaneIndex_lt_laneLen pass slice segLen block _ j1 hseg
  have hcur : slice * segLen + block < 4 * segLen := cur_lt_laneLen slice segLen block hslice hblk
  cases Nat.decEq (refLaneOf pass slice lane p j2) lane with
  | isTrue hrlEq =>
    have hdecT : decide (refLaneOf pass slice lane p j2 = lane) = true := decide_eq_true hrlEq
    rw [hdecT, hrlEq]
    intro heq
    rw [Nat.add_assoc] at heq
    have heqIdx : refLaneIndex pass slice segLen block true j1 = slice * segLen + block :=
      Nat.add_left_cancel heq
    exact refLaneIndex_ne_cur_sameLane pass slice segLen block j1 hseg hslice hblk
      (fun hp0 hs0 => ⟨hp0s0 hp0 hs0, rfl⟩) hj1 heqIdx
  | isFalse hrlEq =>
    intro heq
    have hposL : 0 < 4 * segLen := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hseg)
    have hdivEq := congrArg (· / (4 * segLen)) heq
    have hleft : (refLaneOf pass slice lane p j2 * (4 * segLen) +
        refLaneIndex pass slice segLen block (decide (refLaneOf pass slice lane p j2 = lane)) j1) / (4 * segLen) =
        refLaneOf pass slice lane p j2 :=
      mul_add_div_lt_rb hposL hli
    have hright : (lane * (4 * segLen) + slice * segLen + block) / (4 * segLen) = lane := by
      rw [Nat.add_assoc]
      exact mul_add_div_lt_rb hposL hcur
    rw [hleft, hright] at hdivEq
    exact hrlEq hdivEq

theorem segmentIsolation_always_ok (p pass slice lane segLen block j1 j2 : Nat)
    (hp : 1 ≤ p) (hlane : lane < p) (hseg : 2 ≤ segLen) (hslice : slice < ARGON2_SYNC_POINTS)
    (hblk : block < segLen) (_hp0s0 : pass = 0 → slice = 0 → 2 ≤ block) (hj1 : j1 < POW32) :
    segmentIsolationOk p lane slice segLen (refGlobalIndex p pass slice lane segLen block j1 j2) = true := by
  have hlt := refGlobalIndex_lt_blockCount p pass slice lane segLen block j1 j2 hp hlane hseg
  dsimp only [segmentIsolationOk, refGlobalIndex, ARGON2_SYNC_POINTS] at *
  apply decide_eq_true
  refine ⟨hlt, ?_⟩
  have hli : refLaneIndex pass slice segLen block (decide (refLaneOf pass slice lane p j2 = lane)) j1 < 4 * segLen :=
    refLaneIndex_lt_laneLen pass slice segLen block _ j1 hseg
  have hposL : 0 < 4 * segLen := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hseg)
  have hposS : 0 < segLen := Nat.lt_of_lt_of_le (by decide : 0 < 2) hseg
  have hrlDiv : (refLaneOf pass slice lane p j2 * (4 * segLen) +
      refLaneIndex pass slice segLen block (decide (refLaneOf pass slice lane p j2 = lane)) j1) / (4 * segLen) =
      refLaneOf pass slice lane p j2 :=
    mul_add_div_lt_rb hposL hli
  cases Nat.decEq (refLaneOf pass slice lane p j2) lane with
  | isTrue hrlEq =>
    left
    rw [hrlDiv, hrlEq]
  | isFalse hrlEq =>
    right
    have hdecF : decide (refLaneOf pass slice lane p j2 = lane) = false := decide_eq_false hrlEq
    rw [hdecF]
    have hneSlice : refLaneIndex pass slice segLen block false j1 / segLen ≠ slice := by
      apply refLaneIndex_slice_ne_cur_otherLane pass slice segLen block j1 hseg hslice hblk _ hj1
      intro hp0 hs0
      exfalso
      apply hrlEq
      unfold refLaneOf
      simp only [hp0, hs0, and_self, ↓reduceIte]
    have hliLt4 : refLaneIndex pass slice segLen block false j1 / segLen < 4 :=
      (Nat.div_lt_iff_lt_mul hposS).2 (refLaneIndex_lt_laneLen pass slice segLen block false j1 hseg)
    have hmul4 : refLaneOf pass slice lane p j2 * (4 * segLen) =
        segLen * (refLaneOf pass slice lane p j2 * 4) := by
      rw [Nat.mul_comm 4 segLen, ← Nat.mul_assoc,
          Nat.mul_comm (refLaneOf pass slice lane p j2) segLen, Nat.mul_assoc]
    have hdivS : (refLaneOf pass slice lane p j2 * (4 * segLen) +
        refLaneIndex pass slice segLen block false j1) / segLen =
        refLaneOf pass slice lane p j2 * 4 + refLaneIndex pass slice segLen block false j1 / segLen := by
      rw [hmul4]
      exact mul_add_div_gen_rb hposS
    rw [hdivS, mul_add_mod_lt_rb (by decide : 0 < 4) hliLt4]
    exact hneSlice

theorem ref_block_window_no_overwrite_spec_sound :
    RefBlockWindowNoOverwriteSpec referenceAreaSize mapQuadratic refLaneIndex := by
  intro pass slice segLen block sameLane j1 hseg hslice hblk hp0s0 hj1
  have hwPos := referenceAreaSize_pos pass slice segLen block sameLane hseg hslice hblk hp0s0
  refine ⟨hwPos, mapQuadratic_lt_w _ j1 hwPos hj1,
          refLaneIndex_lt_laneLen pass slice segLen block sameLane j1 hseg, ?_, ?_⟩
  · intro hsT
    subst hsT
    exact refLaneIndex_ne_cur_sameLane pass slice segLen block j1 hseg hslice hblk hp0s0 hj1
  · intro hsF
    subst hsF
    exact refLaneIndex_slice_ne_cur_otherLane pass slice segLen block j1 hseg hslice hblk hp0s0 hj1

end Argon2CodeCert.Proofs
