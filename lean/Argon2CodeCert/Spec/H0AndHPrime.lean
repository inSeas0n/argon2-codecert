/-
  Argon2CodeCert.Spec.H0AndHPrime — Tier-2 Executable Model of RFC 9106 §3.2 H_0 & §3.3 H'
  Mirrors `Argon2::initial_hash` (`argon2/src/lib.rs`) and `blake2b_long` (`argon2/src/blake2b_long.rs`).
-/

import Argon2CodeCert.Spec.SecuritySpec

namespace Argon2CodeCert.Spec

open ConstellationCore.CryptoPrim

/-- Encode a natural number modulo `2^32` into 4 little-endian byte values (`u32::to_le_bytes`). -/
def writeLE32 (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

/-- Decode 4 little-endian byte values from the head of a byte list (explicit cases avoid sparse-match choice). -/
def readLE32 : List Nat → Option Nat
  | [] => none
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | b0 :: b1 :: b2 :: b3 :: _ => some (b0 + 256 * (b1 + 256 * (b2 + 256 * b3)))

/-- Canonical length-prefixed framing `len(x) :: x` for collision-free domain separation. -/
def encodeLengthPrefixed (bs : List Nat) : List Nat :=
  bs.length :: bs

/-- Pairwise length-prefixed `H_0` encoding of `(password, salt)`. -/
def encodeH0Pair (pwd salt : List Nat) : List Nat :=
  encodeLengthPrefixed pwd ++ encodeLengthPrefixed salt

/-- Byte-level LE32 length-prefixed field encoding `LE32(len(x)) || x`. -/
def encodeLE32Prefixed (bs : List Nat) : List Nat :=
  writeLE32 bs.length ++ bs

/-- Complete RFC 9106 §3.2 `H_0` pre-hash message serialization mirroring `Argon2::initial_hash`. -/
def encodeH0Full (p tag m t ver alg : Nat) (pwd salt secret ad : List Nat) : List Nat :=
  writeLE32 p ++ writeLE32 tag ++ writeLE32 m ++ writeLE32 t ++
  writeLE32 ver ++ writeLE32 alg ++
  encodeLE32Prefixed pwd ++ encodeLE32Prefixed salt ++
  encodeLE32Prefixed secret ++ encodeLE32Prefixed ad

/-- Canonical concrete byte lists for the classic `("ab","cd")` vs `("abc","d")` collision witness. -/
def sampleAb : List Nat := [97, 98]
def sampleCd : List Nat := [99, 100]
def sampleAbc : List Nat := [97, 98, 99]
def sampleD : List Nat := [100]

/-- Number of 32-byte prefix half-blocks `r = ceil(T/32) - 2 = (T - 33) / 32` for `T > 64`
    (RFC 9106 §3.3 and `while out.len() > 64` loop in `argon2/src/blake2b_long.rs`). -/
def hPrimePrefixBlocks (tLen : Nat) : Nat :=
  if tLen ≤ ARGON2_HPRIME_SHORT_MAX then 0 else (tLen - 33) / 32

/-- Final variable-length BLAKE2b output length (`T` for `T <= 64`, `T - 32 * r ∈ [33, 64]` for `T > 64`). -/
def hPrimeFinalChunkLen (tLen : Nat) : Nat :=
  if tLen = 0 then 0
  else if tLen ≤ ARGON2_HPRIME_SHORT_MAX then tLen
  else tLen - 32 * hPrimePrefixBlocks tLen

/-- Total BLAKE2b compression calls executed by `H'^T` (`1` for `1 <= T <= 64`, `r + 1 >= 2` for `T > 64`). -/
def hPrimeBlockCount (tLen : Nat) : Nat :=
  if tLen = 0 ∨ ARGON2_MAX_TAG_LEN < tLen then 0
  else if tLen ≤ ARGON2_HPRIME_SHORT_MAX then 1
  else hPrimePrefixBlocks tLen + 1

/-- Total bytes produced by `H'^T` (`none` for `T = 0` or `T > 2^32 - 1`, `some (32*r + final)` otherwise). -/
def hPrimeTotalLen (tLen : Nat) : Option Nat :=
  if tLen = 0 ∨ ARGON2_MAX_TAG_LEN < tLen then none
  else if tLen ≤ ARGON2_HPRIME_SHORT_MAX then some (hPrimeFinalChunkLen tLen)
  else some (32 * hPrimePrefixBlocks tLen + hPrimeFinalChunkLen tLen)

end Argon2CodeCert.Spec
