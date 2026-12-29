/-
  Argon2CodeCert.Proofs.H0AndHPrimeProofs — Constructive Proofs for H_0 Domain Separation & H' Lengths
  Pure-Init Lean 4.37.0; strictly definition-free (Kernel #6 PASS_TRUSTED_CLOSURE); zero Classical.choice/Quot.sound.
-/

import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.H0AndHPrime

namespace Argon2CodeCert.Proofs

open ConstellationCore.CryptoPrim
open Argon2CodeCert.Spec

private theorem list_append_eq_split {α : Type} :
    ∀ {a b c d : List α}, a.length = c.length → a ++ b = c ++ d → a = c ∧ b = d
  | [], _, [], _, _, h => ⟨rfl, h⟩
  | [], _, _ :: _, _, hlen, _ => nomatch hlen
  | _ :: _, _, [], _, hlen, _ => nomatch hlen
  | x :: xs, b, y :: ys, d, hlen, h => by
    have hxy : x = y := (List.cons.inj h).1
    have htl : xs ++ b = ys ++ d := (List.cons.inj h).2
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have ih := list_append_eq_split hlen' htl
    exact ⟨by rw [hxy, ih.1], ih.2⟩

private theorem div_lt_of_lt_mul_zero_ax {n a b : Nat} (h : n < a * b) : n / b < a := by
  cases Nat.decLt (n / b) a with
  | isTrue hlt => exact hlt
  | isFalse hge =>
    have hle : a ≤ n / b := Nat.le_of_not_lt hge
    have hmul : a * b ≤ n := by
      rw [Nat.mul_comm a b]
      exact Nat.le_trans (Nat.mul_le_mul_left b hle) (Nat.mul_div_le n b)
    exact False.elim (Nat.not_lt_of_ge hmul h)

private theorem mod_add_div_zero_ax (m k : Nat) : m % k + k * (m / k) = m :=
  (Nat.add_comm _ _).trans (Nat.div_add_mod m k)

theorem le32_roundtrip (n : Nat) (hn : n < POW32) :
    readLE32 (writeLE32 n) = some n := by
  have hq3 : n / 16777216 < 256 := div_lt_of_lt_mul_zero_ax hn
  have hd2 : n / 16777216 = (n / 65536) / 256 := by rw [Nat.div_div_eq_div_mul]
  have hd1 : n / 65536 = (n / 256) / 256 := by rw [Nat.div_div_eq_div_mul]
  show some (n % 256 + 256 * ((n / 256) % 256 + 256 * ((n / 65536) % 256 + 256 * ((n / 16777216) % 256)))) = some n
  rw [Nat.mod_eq_of_lt hq3, hd2, mod_add_div_zero_ax (n / 65536) 256, hd1,
      mod_add_div_zero_ax (n / 256) 256, mod_add_div_zero_ax n 256]

theorem writeLE32_length (n : Nat) : (writeLE32 n).length = 4 := rfl

theorem writeLE32_injective (a b : Nat) (ha : a < POW32) (hb : b < POW32)
    (h : writeLE32 a = writeLE32 b) : a = b := by
  have hr := congrArg readLE32 h
  rw [le32_roundtrip a ha, le32_roundtrip b hb] at hr
  cases hr
  rfl

theorem encodeLengthPrefixed_prefix_injective (a b c d : List Nat)
    (h : encodeLengthPrefixed a ++ b = encodeLengthPrefixed c ++ d) :
    a = c ∧ b = d := by
  unfold encodeLengthPrefixed at h
  have hlen : a.length = c.length := (List.cons.inj h).1
  have htl : a ++ b = c ++ d := (List.cons.inj h).2
  exact list_append_eq_split hlen htl

theorem encodeH0Pair_injective (p1 s1 p2 s2 : List Nat)
    (h : encodeH0Pair p1 s1 = encodeH0Pair p2 s2) :
    p1 = p2 ∧ s1 = s2 := by
  unfold encodeH0Pair at h
  have h1 := encodeLengthPrefixed_prefix_injective p1 (encodeLengthPrefixed s1) p2 (encodeLengthPrefixed s2) h
  have h2 : s1 = s2 := (List.cons.inj h1.2).2
  exact ⟨h1.1, h2⟩

theorem h0_no_ab_cd_abc_d_collision :
    encodeH0Pair sampleAb sampleCd ≠ encodeH0Pair sampleAbc sampleD := by
  intro h
  have heq := (encodeH0Pair_injective sampleAb sampleCd sampleAbc sampleD h).1
  exact (by decide : sampleAb ≠ sampleAbc) heq

theorem encodeLE32Prefixed_prefix_injective (a b c d : List Nat)
    (ha : a.length < POW32) (hc : c.length < POW32)
    (h : encodeLE32Prefixed a ++ b = encodeLE32Prefixed c ++ d) :
    a = c ∧ b = d := by
  unfold encodeLE32Prefixed at h
  rw [List.append_assoc, List.append_assoc] at h
  have hhdr := list_append_eq_split (by rfl : (writeLE32 a.length).length = (writeLE32 c.length).length) h
  have hlen := writeLE32_injective a.length c.length ha hc hhdr.1
  exact list_append_eq_split hlen hhdr.2

theorem encodeH0Full_injective_pwd_salt (p tag m t ver alg : Nat)
    (pwd1 salt1 pwd2 salt2 secret ad : List Nat)
    (hp1 : pwd1.length < POW32) (hp2 : pwd2.length < POW32)
    (hs1 : salt1.length < POW32) (hs2 : salt2.length < POW32)
    (h : encodeH0Full p tag m t ver alg pwd1 salt1 secret ad =
         encodeH0Full p tag m t ver alg pwd2 salt2 secret ad) :
    pwd1 = pwd2 ∧ salt1 = salt2 := by
  unfold encodeH0Full at h
  simp only [List.append_assoc] at h
  have h0 := (list_append_eq_split (by rfl : (writeLE32 p).length = (writeLE32 p).length) h).2
  have h1 := (list_append_eq_split (by rfl : (writeLE32 tag).length = (writeLE32 tag).length) h0).2
  have h2 := (list_append_eq_split (by rfl : (writeLE32 m).length = (writeLE32 m).length) h1).2
  have h3 := (list_append_eq_split (by rfl : (writeLE32 t).length = (writeLE32 t).length) h2).2
  have h4 := (list_append_eq_split (by rfl : (writeLE32 ver).length = (writeLE32 ver).length) h3).2
  have h5 := (list_append_eq_split (by rfl : (writeLE32 alg).length = (writeLE32 alg).length) h4).2
  have hp := encodeLE32Prefixed_prefix_injective pwd1 _ pwd2 _ hp1 hp2 h5
  have hs := encodeLE32Prefixed_prefix_injective salt1 _ salt2 _ hs1 hs2 hp.2
  exact ⟨hp.1, hs.1⟩

theorem hPrime_rejects_zero : hPrimeTotalLen 0 = none := rfl

theorem hPrime_rejects_gt_max (tLen : Nat) (h : ARGON2_MAX_TAG_LEN < tLen) :
    hPrimeTotalLen tLen = none := by
  unfold hPrimeTotalLen
  have hor : tLen = 0 ∨ ARGON2_MAX_TAG_LEN < tLen := Or.inr h
  simp only [hor, ↓reduceIte]

theorem hPrime_short_exact_len (tLen : Nat) (h1 : 1 ≤ tLen) (h64 : tLen ≤ ARGON2_HPRIME_SHORT_MAX) :
    hPrimeTotalLen tLen = some tLen ∧ hPrimeBlockCount tLen = 1 := by
  unfold hPrimeTotalLen hPrimeBlockCount hPrimeFinalChunkLen
    ARGON2_HPRIME_SHORT_MAX ARGON2_MAX_TAG_LEN at *
  have hnz : tLen ≠ 0 := Nat.ne_of_gt h1
  have hleMax : ¬ (4294967295 < tLen) := Nat.not_lt_of_ge (Nat.le_trans h64 (by decide))
  simp only [hnz, hleMax, or_self, h64, ↓reduceIte, and_self]

private theorem long_chunk_eq_mod_add_33 (tLen : Nat) (h65 : 64 < tLen) :
    tLen - 32 * ((tLen - 33) / 32) = (tLen - 33) % 32 + 33 := by
  have h33 : 33 ≤ tLen := Nat.le_trans (by decide) h65
  have hdm : 32 * ((tLen - 33) / 32) + (tLen - 33) % 32 = tLen - 33 :=
    Nat.div_add_mod (tLen - 33) 32
  have htot : tLen = 32 * ((tLen - 33) / 32) + ((tLen - 33) % 32 + 33) := by
    calc tLen
      _ = (tLen - 33) + 33 := (Nat.sub_add_cancel h33).symm
      _ = (32 * ((tLen - 33) / 32) + (tLen - 33) % 32) + 33 := by rw [hdm]
      _ = 32 * ((tLen - 33) / 32) + ((tLen - 33) % 32 + 33) := Nat.add_assoc _ _ _
  conv => lhs; arg 1; rw [htot]
  exact Nat.add_sub_cancel_left _ _

theorem hPrime_long_final_chunk_in_33_64 (tLen : Nat) (h65 : ARGON2_HPRIME_SHORT_MAX < tLen) :
    33 ≤ hPrimeFinalChunkLen tLen ∧ hPrimeFinalChunkLen tLen ≤ 64 := by
  unfold hPrimeFinalChunkLen hPrimePrefixBlocks ARGON2_HPRIME_SHORT_MAX at *
  have hnz : tLen ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 64) h65)
  have hgt : ¬ (tLen ≤ 64) := Nat.not_le_of_gt h65
  simp only [hnz, hgt, ↓reduceIte]
  rw [long_chunk_eq_mod_add_33 tLen h65]
  have hmod : (tLen - 33) % 32 ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt (tLen - 33) (by decide : 0 < 32))
  exact ⟨Nat.le_add_left 33 _, Nat.add_le_add_right hmod 33⟩

theorem hPrime_long_exact_len (tLen : Nat)
    (h65 : ARGON2_HPRIME_SHORT_MAX < tLen) (hMax : tLen ≤ ARGON2_MAX_TAG_LEN) :
    hPrimeTotalLen tLen = some tLen ∧ 2 ≤ hPrimeBlockCount tLen := by
  unfold hPrimeTotalLen hPrimeBlockCount hPrimeFinalChunkLen hPrimePrefixBlocks
    ARGON2_HPRIME_SHORT_MAX ARGON2_MAX_TAG_LEN at *
  have hnz : tLen ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 64) h65)
  have hleMax : ¬ (4294967295 < tLen) := Nat.not_lt_of_ge hMax
  have hgt : ¬ (tLen ≤ 64) := Nat.not_le_of_gt h65
  simp only [hnz, hleMax, or_self, hgt, ↓reduceIte]
  constructor
  · apply congrArg some
    have hmulLe : 32 * ((tLen - 33) / 32) ≤ tLen :=
      Nat.le_trans (Nat.mul_div_le (tLen - 33) 32) (Nat.sub_le tLen 33)
    exact Nat.add_sub_of_le hmulLe
  · have h32 : 32 ≤ tLen - 33 := Nat.le_sub_of_add_le h65
    have hge1 : 1 ≤ (tLen - 33) / 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).2 h32
    exact Nat.succ_le_succ hge1

theorem h0_and_hprime_binding_spec_sound :
    H0AndHPrimeBindingSpec encodeH0Pair hPrimeTotalLen hPrimeBlockCount := by
  refine ⟨encodeH0Pair_injective, hPrime_rejects_zero, hPrime_rejects_gt_max,
          hPrime_short_exact_len, hPrime_long_exact_len⟩

end Argon2CodeCert.Proofs
