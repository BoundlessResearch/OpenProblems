import Boundless.Problems.Curated.BinaryCodeA21Ten
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Binary Code A(21, 10) >= 42

Constructive proof of `Boundless.Problems.Curated.BinaryCodeA21Ten.Lower`:
there exists a binary code of length 21, minimum Hamming distance at least 10,
and cardinality 42.

The code is constructed as the parity-extended lift of a length-20 minimum-distance-9
quasi-cyclic code invariant under `Z / 5Z` acting simultaneously on four 5-bit blocks
(two fixed codewords together with eight orbits of size 5, totaling `2 + 8 * 5 = 42`
even-weight codewords in `{0, 1}^21`).
-/

namespace BinaryCodeA21TenLower

open Boundless.Problems.Curated.BinaryCodeA21Ten

/-- Cyclic left shift by `k` within a 5-bit block. -/
private def rot5Block (x k : Nat) : Nat :=
  ((x <<< k) ||| (x >>> (5 - k))) &&& 31

/-- Simultaneous cyclic shift by `k` on four 5-bit blocks (bits `0..19`). -/
private def rot5x4 (w k : Nat) : Nat :=
  let s := k % 5
  rot5Block (w &&& 31) s |||
  (rot5Block ((w >>> 5) &&& 31) s <<< 5) |||
  (rot5Block ((w >>> 10) &&& 31) s <<< 10) |||
  (rot5Block ((w >>> 15) &&& 31) s <<< 15)

/-- Popcount of the lowest `k` bits of `n`. -/
private def popBits (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.testBit n k then 1 else 0) + popBits n k

/-- Parity extension of a 20-bit word to an even-weight 21-bit word. -/
private def extendParity (w20 : Nat) : Nat :=
  w20 ||| ((popBits w20 20 &&& 1) <<< 20)

/-- Eight `Z / 5Z` orbit generators in `{0, 1}^20`. -/
private def gen20 : Nat → Nat
  | 0 => 501806
  | 1 => 91350
  | 2 => 467793
  | 3 => 897778
  | 4 => 432343
  | 5 => 813560
  | 6 => 114013
  | _ => 620328

/-- The 42 even-weight codewords of length 21 packed as 21-bit natural numbers. -/
private def codeAt (idx : Nat) : Nat :=
  if idx = 0 then 0
  else if idx = 1 then 1023
  else
    let m := idx - 2
    extendParity (rot5x4 (gen20 (m / 5)) (m % 5))

/-- Unpack a natural number to its length-21 binary word. -/
private def wordOfNat (w : Nat) : Fin 21 → Bool :=
  fun i => Nat.testBit w i.val

private lemma popBits_eq_card (n : Nat) :
    ∀ k : Nat,
      popBits n k = ((Finset.range k).filter (fun i => Nat.testBit n i = true)).card
  | 0 => by simp [popBits]
  | k + 1 => by
    rw [popBits, popBits_eq_card n k, Finset.range_add_one, Finset.filter_insert]
    have hnot : k ∉ (Finset.range k).filter (fun i => Nat.testBit n i = true) := by
      simp
    cases hbit : Nat.testBit n k
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.add_comm]

private lemma hamming_wordOfNat (u v : Nat) :
    hamming (wordOfNat u) (wordOfNat v) = popBits (u ^^^ v) 21 := by
  rw [popBits_eq_card, hamming]
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    have hne : wordOfNat u i ≠ wordOfNat v i := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨i.isLt, ?_⟩
    rw [Nat.testBit_xor]
    dsimp [wordOfNat] at hne
    cases hu : Nat.testBit u i.val <;> cases hv : Nat.testBit v i.val <;> simp_all
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [wordOfNat]
    have hxor := hx.2
    rw [Nat.testBit_xor] at hxor
    cases hu : Nat.testBit u x <;> cases hv : Nat.testBit v x <;> simp_all

/-- Pairwise distance check for indices `i < j`. -/
private def pairOk (i j : Nat) : Bool :=
  decide (10 ≤ popBits (codeAt i ^^^ codeAt j) 21)

private def checkRow (i : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => pairOk i (i + 1 + k) && checkRow i k

private def checkAll : Nat → Bool
  | 0 => true
  | i + 1 => checkRow i (41 - i) && checkAll i

private lemma checkRow_sound (i : Nat) :
    ∀ m : Nat, checkRow i m = true → ∀ k : Nat, k < m → pairOk i (i + 1 + k) = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, h, k, hk => by
    simp only [checkRow, Bool.and_eq_true] at h
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact checkRow_sound i m h.2 k (by omega)

private lemma checkAll_sound :
    ∀ n : Nat, checkAll n = true →
      ∀ i : Nat, i < n → ∀ k : Nat, k < 41 - i → pairOk i (i + 1 + k) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin; exact checkRow_sound i (41 - i) h.1
    · exact checkAll_sound n h.2 i (by omega)

private lemma all_pairs_ok : checkAll 41 = true := by
  decide

private lemma dist_ge_ten_of_lt {i j : Fin 42} (hij : i.val < j.val) :
    10 ≤ hamming (wordOfNat (codeAt i.val)) (wordOfNat (codeAt j.val)) := by
  have h1 := checkAll_sound 41 all_pairs_ok i.val (by omega) (j.val - i.val - 1) (by omega)
  have hidx : i.val + 1 + (j.val - i.val - 1) = j.val := by omega
  rw [hidx] at h1
  rw [hamming_wordOfNat]
  exact of_decide_eq_true h1

private lemma dist_ge_ten_of_ne {i j : Fin 42} (hne : i ≠ j) :
    10 ≤ hamming (wordOfNat (codeAt i.val)) (wordOfNat (codeAt j.val)) := by
  have hlt : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt with h | h
  · exact dist_ge_ten_of_lt h
  · have hsym : hamming (wordOfNat (codeAt i.val)) (wordOfNat (codeAt j.val)) =
        hamming (wordOfNat (codeAt j.val)) (wordOfNat (codeAt i.val)) := by
      unfold hamming
      congr 1
      ext k
      simp [ne_comm]
    rw [hsym]
    exact dist_ge_ten_of_lt h

private lemma wordOfNat_codeAt_injective :
    Function.Injective (fun i : Fin 42 => wordOfNat (codeAt i.val)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hd := dist_ge_ten_of_ne hne
  rw [hij] at hd
  have hzero : hamming (wordOfNat (codeAt j.val)) (wordOfNat (codeAt j.val)) = 0 := by
    simp [hamming]
  omega

/-- The explicit 42-word binary code of length 21 and minimum distance 10. -/
private def code42 : Finset (Fin 21 → Bool) :=
  Finset.univ.image (fun i : Fin 42 => wordOfNat (codeAt i.val))

end BinaryCodeA21TenLower

theorem BR.solution : Boundless.Problems.Curated.BinaryCodeA21Ten.Lower := by
  refine ⟨BinaryCodeA21TenLower.code42, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [BinaryCodeA21TenLower.code42, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hne : i ≠ j := fun h => hxy (by subst h; rfl)
    exact BinaryCodeA21TenLower.dist_ge_ten_of_ne hne
  · rw [BinaryCodeA21TenLower.code42,
        Finset.card_image_of_injective _ BinaryCodeA21TenLower.wordOfNat_codeAt_injective,
        Finset.card_univ, Fintype.card_fin]
