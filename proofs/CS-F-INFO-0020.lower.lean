import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Boundless.Problems.Curated.SnakeInTheBoxNine

namespace CS_F_INFO_0020_Lower

open Boundless.Problems.Curated.SnakeInTheBoxNine

private def pow2 : Fin 9 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 16
  | ⟨5, _⟩ => 32
  | ⟨6, _⟩ => 64
  | ⟨7, _⟩ => 128
  | ⟨8, _⟩ => 256

private lemma pow2_eq (k : Fin 9) : pow2 k = 2 ^ k.val := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl

private def bitAt (n : ℕ) (k : Fin 9) : Bool :=
  (n / pow2 k) % 2 == 1

private def bitNat (b : Bool) : ℕ :=
  if b then 1 else 0

private lemma bitNat_mod2 (m : ℕ) : bitNat (m % 2 == 1) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [bitNat, h]

private def decode (n : ℕ) : Fin 9 → Bool :=
  fun k => bitAt n k

private def encode (w : Fin 9 → Bool) : ℕ :=
  bitNat (w 0) +
  2 * (bitNat (w 1) +
  2 * (bitNat (w 2) +
  2 * (bitNat (w 3) +
  2 * (bitNat (w 4) +
  2 * (bitNat (w 5) +
  2 * (bitNat (w 6) +
  2 * (bitNat (w 7) +
  2 * bitNat (w 8))))))))

private lemma encode_decode (n : ℕ) (hn : n < 512) : encode (decode n) = n := by
  unfold encode decode bitAt pow2
  dsimp only
  simp only [Nat.div_one, bitNat_mod2]
  omega

private def flipBit (n : ℕ) (k : Fin 9) : ℕ :=
  n ^^^ (2 ^ k.val)

private lemma flipBit_lt (n : ℕ) (hn : n < 512) (k : Fin 9) : flipBit n k < 512 := by
  unfold flipBit
  have h1 : n < 2 ^ 9 := hn
  have h2 : 2 ^ k.val < 2 ^ 9 := Nat.pow_lt_pow_right (by decide) k.isLt
  exact Nat.xor_lt_two_pow h1 h2

private lemma decode_eq_testBit (m : ℕ) (j : Fin 9) : decode m j = m.testBit j.val := by
  unfold decode bitAt
  rw [pow2_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j.val) with h | h <;> simp [h]

private lemma decode_flipBit (n : ℕ) (k i : Fin 9) :
    decode (flipBit n k) i = if i = k then !(decode n i) else decode n i := by
  rw [decode_eq_testBit, decode_eq_testBit, flipBit, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hik : i = k
  · subst hik
    simp
  · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
    simp [hik, hne]

private def distNat (a b : ℕ) : ℕ :=
  (if (a % 2 == 1) ≠ (b % 2 == 1) then 1 else 0) +
  ((if ((a / 2) % 2 == 1) ≠ ((b / 2) % 2 == 1) then 1 else 0) +
  ((if ((a / 4) % 2 == 1) ≠ ((b / 4) % 2 == 1) then 1 else 0) +
  ((if ((a / 8) % 2 == 1) ≠ ((b / 8) % 2 == 1) then 1 else 0) +
  ((if ((a / 16) % 2 == 1) ≠ ((b / 16) % 2 == 1) then 1 else 0) +
  ((if ((a / 32) % 2 == 1) ≠ ((b / 32) % 2 == 1) then 1 else 0) +
  ((if ((a / 64) % 2 == 1) ≠ ((b / 64) % 2 == 1) then 1 else 0) +
  ((if ((a / 128) % 2 == 1) ≠ ((b / 128) % 2 == 1) then 1 else 0) +
  ((if ((a / 256) % 2 == 1) ≠ ((b / 256) % 2 == 1) then 1 else 0) + 0))))))))

private lemma hamming_decode (a b : ℕ) :
    hamming (decode a) (decode b) = distNat a b := by
  rw [hamming, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  unfold distNat decode bitAt pow2
  simp only [Nat.div_one]
  rfl

private def verts2D : Array (Array ℕ) := #[
  #[0, 1, 3, 7, 15, 14, 30, 22, 20, 21, 29, 61],
  #[45, 37, 36, 38, 34, 42, 43, 59, 51, 49, 48, 56],
  #[24, 88, 80, 81, 83, 87, 95, 127, 111, 103, 99, 97],
  #[105, 73, 75, 74, 66, 70, 68, 76, 108, 124, 116, 118],
  #[114, 122, 250, 218, 210, 214, 212, 213, 221, 253, 237, 229],
  #[228, 230, 238, 206, 207, 199, 195, 193, 192, 200, 232, 168],
  #[160, 161, 163, 167, 175, 191, 159, 151, 147, 145, 153, 137],
  #[139, 138, 130, 134, 132, 140, 156, 188, 180, 181, 437, 421],
  #[420, 428, 492, 508, 476, 472, 473, 465, 467, 471, 479, 511],
  #[495, 487, 483, 481, 489, 425, 441, 443, 411, 410, 414, 406],
  #[404, 400, 384, 385, 387, 391, 399, 397, 461, 453, 452, 454],
  #[450, 458, 490, 426, 418, 434, 306, 310, 308, 316, 284, 268],
  #[260, 262, 258, 266, 267, 265, 281, 273, 275, 279, 287, 319],
  #[303, 295, 291, 289, 288, 296, 360, 328, 320, 321, 323, 327],
  #[335, 334, 366, 358, 356, 357, 365, 381, 349, 341, 340, 342],
  #[338, 346, 347, 379, 371, 369, 368, 496, 240, 241, 243, 247]
]

private def pos2D : Array (Array ℕ) := #[
  #[0, 1, 999, 2, 999, 999, 999, 3, 999, 999, 999, 999, 999, 999, 5, 4, 999, 999, 999, 999, 8, 9, 7, 999, 24, 999, 999, 999, 999, 10, 6, 999],
  #[999, 999, 16, 999, 14, 13, 15, 999, 999, 999, 17, 18, 999, 12, 999, 999, 22, 21, 999, 20, 999, 999, 999, 999, 23, 999, 999, 19, 999, 11, 999, 999],
  #[999, 999, 40, 999, 42, 999, 41, 999, 999, 37, 39, 38, 43, 999, 999, 999, 26, 27, 999, 28, 999, 999, 999, 29, 25, 999, 999, 999, 999, 999, 999, 30],
  #[999, 35, 999, 34, 999, 999, 999, 33, 999, 36, 999, 999, 44, 999, 999, 32, 999, 999, 48, 999, 46, 999, 47, 999, 999, 999, 49, 999, 45, 999, 999, 31],
  #[999, 999, 86, 999, 88, 999, 87, 999, 999, 83, 85, 84, 89, 999, 999, 999, 999, 81, 999, 80, 999, 999, 999, 79, 999, 82, 999, 999, 90, 999, 999, 78],
  #[72, 73, 999, 74, 999, 999, 999, 75, 71, 999, 999, 999, 999, 999, 999, 76, 999, 999, 999, 999, 92, 93, 999, 999, 999, 999, 999, 999, 91, 999, 999, 77],
  #[68, 67, 999, 66, 999, 999, 999, 65, 69, 999, 999, 999, 999, 999, 63, 64, 999, 999, 52, 999, 54, 55, 53, 999, 999, 999, 51, 999, 999, 56, 999, 999],
  #[999, 999, 999, 999, 60, 59, 61, 999, 70, 999, 999, 999, 999, 58, 62, 999, 188, 189, 999, 190, 999, 999, 999, 191, 999, 999, 50, 999, 999, 57, 999, 999],
  #[999, 999, 146, 999, 144, 999, 145, 999, 999, 149, 147, 148, 143, 999, 999, 999, 999, 151, 999, 152, 999, 999, 999, 153, 999, 150, 999, 999, 142, 999, 999, 154],
  #[160, 159, 999, 158, 999, 999, 999, 157, 161, 999, 999, 999, 999, 999, 999, 156, 999, 999, 138, 999, 140, 999, 139, 999, 999, 999, 999, 999, 141, 999, 999, 155],
  #[164, 165, 999, 166, 999, 999, 999, 167, 163, 999, 999, 999, 999, 999, 169, 168, 999, 999, 180, 999, 178, 177, 179, 999, 999, 999, 181, 182, 999, 176, 999, 999],
  #[999, 999, 999, 999, 172, 173, 171, 999, 162, 999, 999, 999, 999, 174, 170, 999, 186, 185, 999, 184, 999, 999, 999, 999, 999, 999, 999, 183, 999, 175, 999, 999],
  #[122, 123, 999, 124, 999, 999, 999, 125, 999, 999, 999, 999, 999, 127, 999, 126, 121, 999, 999, 999, 120, 999, 119, 999, 999, 999, 117, 116, 999, 999, 118, 999],
  #[999, 999, 136, 999, 96, 95, 999, 999, 999, 113, 135, 999, 97, 999, 999, 999, 999, 999, 137, 999, 999, 94, 999, 999, 999, 114, 999, 115, 999, 999, 999, 999],
  #[999, 999, 132, 999, 130, 129, 131, 999, 999, 999, 133, 999, 999, 128, 999, 999, 999, 103, 999, 104, 999, 999, 999, 105, 101, 102, 999, 999, 100, 999, 999, 106],
  #[999, 111, 999, 110, 999, 999, 999, 109, 999, 112, 134, 999, 98, 999, 999, 108, 187, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 99, 999, 999, 107]
]

private def getV (i : ℕ) : ℕ :=
  (verts2D[i / 12]!)[i % 12]!

private def getPos (x : ℕ) : ℕ :=
  (pos2D[x / 32]!)[x % 32]!

private def checkRow (r : ℕ) : Bool :=
  (List.range 12).all (fun c =>
    let i := 12 * r + c
    let v := getV i
    v < 512 &&
    getPos v == i &&
    (if i < 191 then distNat v (getV (i + 1)) == 1 else true) &&
    (List.range 9).all (fun k =>
      let p := getPos (v ^^^ (2 ^ k))
      p == 999 || p + 1 == i || i + 1 == p))

private lemma h_row_0 : checkRow 0 = true := by decide
private lemma h_row_1 : checkRow 1 = true := by decide
private lemma h_row_2 : checkRow 2 = true := by decide
private lemma h_row_3 : checkRow 3 = true := by decide
private lemma h_row_4 : checkRow 4 = true := by decide
private lemma h_row_5 : checkRow 5 = true := by decide
private lemma h_row_6 : checkRow 6 = true := by decide
private lemma h_row_7 : checkRow 7 = true := by decide
private lemma h_row_8 : checkRow 8 = true := by decide
private lemma h_row_9 : checkRow 9 = true := by decide
private lemma h_row_10 : checkRow 10 = true := by decide
private lemma h_row_11 : checkRow 11 = true := by decide
private lemma h_row_12 : checkRow 12 = true := by decide
private lemma h_row_13 : checkRow 13 = true := by decide
private lemma h_row_14 : checkRow 14 = true := by decide
private lemma h_row_15 : checkRow 15 = true := by decide

private lemma h_checkRow (r : ℕ) (hr : r < 16) : checkRow r = true :=
  match r, hr with
  | 0, _ => h_row_0
  | 1, _ => h_row_1
  | 2, _ => h_row_2
  | 3, _ => h_row_3
  | 4, _ => h_row_4
  | 5, _ => h_row_5
  | 6, _ => h_row_6
  | 7, _ => h_row_7
  | 8, _ => h_row_8
  | 9, _ => h_row_9
  | 10, _ => h_row_10
  | 11, _ => h_row_11
  | 12, _ => h_row_12
  | 13, _ => h_row_13
  | 14, _ => h_row_14
  | 15, _ => h_row_15
  | _ + 16, h => absurd h (by omega)

private lemma row_props (i : ℕ) (hi : i < 192) :
    getV i < 512 ∧
    getPos (getV i) = i ∧
    (i < 191 → distNat (getV i) (getV (i + 1)) = 1) ∧
    (∀ k : Fin 9,
      let p := getPos (flipBit (getV i) k)
      p = 999 ∨ p + 1 = i ∨ i + 1 = p) := by
  have hr : i / 12 < 16 := by omega
  have hc : i % 12 < 12 := Nat.mod_lt i (by decide)
  have h := h_checkRow (i / 12) hr
  unfold checkRow at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hi_eq : 12 * (i / 12) + i % 12 = i := by omega
  have hcell := h (i % 12) hc
  rw [hi_eq] at hcell
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
             List.all_eq_true, List.mem_range] at hcell
  refine ⟨hcell.1.1.1, hcell.1.1.2, ?_, ?_⟩
  · intro hi191
    have h1 := hcell.1.2
    simp only [hi191, ↓reduceIte, beq_iff_eq] at h1
    exact h1
  · intro k
    have hk := hcell.2 k.val k.isLt
    rcases hk with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

private lemma lower_proof : Lower := by
  refine ⟨fun i => decode (getV i.val), ?_, ?_⟩
  · intro i j hij
    have hi : i.val < 191 := by have := j.isLt; omega
    have hstep := (row_props i.val (by omega)).2.2.1 hi
    rw [hamming_decode, hij]
    exact hstep
  · intro i j hij
    by_contra hlt
    dsimp only at hlt
    have hlt2 : hamming (decode (getV i.val)) (decode (getV j.val)) < 2 := by omega
    have hvi : getV i.val < 512 := (row_props i.val i.isLt).1
    have hvj : getV j.val < 512 := (row_props j.val j.isLt).1
    have hposi : getPos (getV i.val) = i.val := (row_props i.val i.isLt).2.1
    have hposj : getPos (getV j.val) = j.val := (row_props j.val j.isLt).2.1
    have hcard : (Finset.univ.filter (fun k : Fin 9 => decode (getV i.val) k ≠ decode (getV j.val) k)).card ≤ 1 := by
      rw [hamming] at hlt2
      omega
    by_cases h0 : (Finset.univ.filter (fun k : Fin 9 => decode (getV i.val) k ≠ decode (getV j.val) k)).card = 0
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hdec : decode (getV i.val) = decode (getV j.val) := by
        funext k
        by_contra hne
        exact h0 (Finset.mem_univ k) hne
      have heq : getV i.val = getV j.val := by
        rw [← encode_decode (getV i.val) hvi, ← encode_decode (getV j.val) hvj, hdec]
      have hij_eq : i.val = j.val := by
        rw [← hposi, ← hposj, heq]
      omega
    · have h1 : (Finset.univ.filter (fun k : Fin 9 => decode (getV i.val) k ≠ decode (getV j.val) k)).card = 1 := by omega
      rw [Finset.card_eq_one] at h1
      obtain ⟨k, hk⟩ := h1
      have hdec : decode (getV j.val) = decode (flipBit (getV i.val) k) := by
        funext m
        rw [decode_flipBit (getV i.val) k m]
        by_cases hmk : m = k
        · subst hmk
          have hmem : m ∈ Finset.univ.filter (fun k : Fin 9 => decode (getV i.val) k ≠ decode (getV j.val) k) := by
            rw [hk]; exact Finset.mem_singleton_self m
          rw [Finset.mem_filter] at hmem
          have hne := hmem.2
          simp only [↓reduceIte]
          cases hdi : decode (getV i.val) m <;> cases hdj : decode (getV j.val) m <;> simp_all
        · have hnot : m ∉ Finset.univ.filter (fun k : Fin 9 => decode (getV i.val) k ≠ decode (getV j.val) k) := by
            rw [hk, Finset.mem_singleton]; exact hmk
          rw [Finset.mem_filter] at hnot
          simp only [not_and, not_not] at hnot
          have heq := hnot (Finset.mem_univ m)
          simp only [hmk, ↓reduceIte]
          exact heq.symm
      have hflip_lt : flipBit (getV i.val) k < 512 := flipBit_lt (getV i.val) hvi k
      have hv_eq : getV j.val = flipBit (getV i.val) k := by
        rw [← encode_decode (getV j.val) hvj, ← encode_decode (flipBit (getV i.val) k) hflip_lt, hdec]
      have hnb := (row_props i.val i.isLt).2.2.2 k
      rw [← hv_eq, hposj] at hnb
      have hjlt := j.isLt
      omega

end CS_F_INFO_0020_Lower

theorem BR.solution : Boundless.Problems.Curated.SnakeInTheBoxNine.Lower :=
  CS_F_INFO_0020_Lower.lower_proof
