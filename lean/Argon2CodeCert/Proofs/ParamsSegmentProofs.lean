/-
  Argon2CodeCert.Proofs.ParamsSegmentProofs — Universal Constructive Proofs for RFC 9106 Parameters & Segments
  Pure-Init Lean 4.37.0; strictly definition-free (Kernel #6 PASS_TRUSTED_CLOSURE); zero Classical.choice/Quot.sound.
-/

import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.ParamsSegment

namespace Argon2CodeCert.Proofs

open Argon2CodeCert.Spec

private theorem eq_zero_of_lt_one {n : Nat} (h : n < 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h))

theorem params_rejects_m_lt_8p (m t p tag : Nat) (h : m < 8 * p) :
    validateParams m t p tag = false := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rfl

theorem params_rejects_m_lt_8 (m t p tag : Nat) (h : m < ARGON2_MIN_M_COST) :
    validateParams m t p tag = false := by
  unfold validateParams validateParamsErr
  simp only [h, ↓reduceIte]; rfl

theorem params_rejects_zero_t (m p tag : Nat) :
    validateParams m 0 p tag = false := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rfl

theorem params_rejects_t_lt_1 (m t p tag : Nat) (h : t < ARGON2_MIN_T_COST) :
    validateParams m t p tag = false := by
  rw [eq_zero_of_lt_one h]
  exact params_rejects_zero_t m p tag

theorem params_rejects_zero_p (m t tag : Nat) :
    validateParams m t 0 tag = false := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN
  split
  · rfl
  · split
    · rfl
    · rfl

theorem params_rejects_p_lt_1 (m t p tag : Nat) (h : p < ARGON2_MIN_P_COST) :
    validateParams m t p tag = false := by
  rw [eq_zero_of_lt_one h]
  exact params_rejects_zero_p m t tag

theorem params_rejects_p_gt_max (m t p tag : Nat) (h : ARGON2_MAX_P_COST < p) :
    validateParams m t p tag = false := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN at *
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

theorem params_rejects_tag_lt_4 (m t p tag : Nat) (h : tag < ARGON2_MIN_TAG_LEN) :
    validateParams m t p tag = false := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN at *
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rfl

theorem params_accepts_valid (m t p tag : Nat)
    (hmLo : 8 * p ≤ m) (hmHi : m ≤ ARGON2_MAX_M_COST)
    (htLo : ARGON2_MIN_T_COST ≤ t) (htHi : t ≤ ARGON2_MAX_T_COST)
    (hpLo : ARGON2_MIN_P_COST ≤ p) (hpHi : p ≤ ARGON2_MAX_P_COST)
    (htagLo : ARGON2_MIN_TAG_LEN ≤ tag) (htagHi : tag ≤ ARGON2_MAX_TAG_LEN) :
    validateParams m t p tag = true := by
  unfold validateParams validateParamsErr ARGON2_MIN_M_COST ARGON2_MAX_M_COST
    ARGON2_MIN_P_COST ARGON2_MAX_P_COST ARGON2_MIN_T_COST ARGON2_MAX_T_COST
    ARGON2_MIN_TAG_LEN ARGON2_MAX_TAG_LEN at *
  have hm8 : ¬ (m < 8) := Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 8 hpLo) hmLo)
  have hmMax : ¬ (4294967295 < m) := Nat.not_lt_of_ge hmHi
  have hp1 : ¬ (p < 1) := Nat.not_lt_of_ge hpLo
  have hpMax : ¬ (16777215 < p) := Nat.not_lt_of_ge hpHi
  have hm8p : ¬ (m < 8 * p) := Nat.not_lt_of_ge hmLo
  have ht1 : ¬ (t < 1) := Nat.not_lt_of_ge htLo
  have htMax : ¬ (4294967295 < t) := Nat.not_lt_of_ge htHi
  have htag4 : ¬ (tag < 4) := Nat.not_lt_of_ge htagLo
  have htagMax : ¬ (4294967295 < tag) := Nat.not_lt_of_ge htagHi
  simp only [hm8, hmMax, hp1, hpMax, hm8p, ht1, htMax, htag4, htagMax, ↓reduceIte]
  rfl

theorem segmentLength_ge_two (m p : Nat) (hp : ARGON2_MIN_P_COST ≤ p) (hm : 8 * p ≤ m) :
    2 ≤ segmentLength m p := by
  unfold segmentLength ARGON2_SYNC_POINTS ARGON2_MIN_P_COST at *
  have hpos : 0 < 4 * p := Nat.mul_pos (by decide) hp
  have hmul : 2 * (4 * p) ≤ m := by
    rw [← Nat.mul_assoc]
    exact hm
  exact (Nat.le_div_iff_mul_le hpos).2 hmul

theorem segmentLengthClamped_eq_segmentLength (m p : Nat) (hm : 8 * p ≤ m) :
    segmentLengthClamped m p = segmentLength m p := by
  dsimp only [segmentLengthClamped, segmentLength, ARGON2_SYNC_POINTS]
  have hnot : ¬ (m < 2 * 4 * p) := Nat.not_lt_of_ge hm
  simp only [hnot, ↓reduceIte, Nat.mul_comm p 4]

theorem laneLength_eq_four_mul_seg (m p : Nat) :
    laneLength m p = 4 * segmentLength m p := rfl

theorem laneLength_ge_eight (m p : Nat) (hp : ARGON2_MIN_P_COST ≤ p) (hm : 8 * p ≤ m) :
    8 ≤ laneLength m p := by
  unfold laneLength ARGON2_SYNC_POINTS
  exact Nat.mul_le_mul_left 4 (segmentLength_ge_two m p hp hm)

theorem blockCount_eq_p_mul_lane (m p : Nat) :
    blockCount m p = p * laneLength m p := rfl

theorem blockCount_le_m (m p : Nat) :
    blockCount m p ≤ m := by
  unfold blockCount laneLength segmentLength ARGON2_SYNC_POINTS
  have hre : p * (4 * (m / (4 * p))) = (4 * p) * (m / (4 * p)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 4]
  rw [hre]
  exact Nat.mul_div_le m (4 * p)

theorem blockCount_ge_8p (m p : Nat) (hp : ARGON2_MIN_P_COST ≤ p) (hm : 8 * p ≤ m) :
    8 * p ≤ blockCount m p := by
  unfold blockCount
  rw [Nat.mul_comm 8 p]
  exact Nat.mul_le_mul_left p (laneLength_ge_eight m p hp hm)

theorem rfc9106_params_segment_spec_sound :
    Rfc9106ParamsSegmentSpec validateParams segmentLength laneLength blockCount := by
  refine ⟨params_rejects_m_lt_8p, params_rejects_t_lt_1, params_rejects_p_lt_1,
          params_rejects_p_gt_max, params_rejects_tag_lt_4, params_accepts_valid, ?_⟩
  intro m p hp hm
  exact ⟨rfl, segmentLength_ge_two m p hp hm, rfl, laneLength_ge_eight m p hp hm,
         rfl, blockCount_le_m m p⟩

end Argon2CodeCert.Proofs
