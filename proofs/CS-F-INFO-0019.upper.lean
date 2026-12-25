import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Boundless.Problems.Curated.FootballPoolSix

namespace CS_F_INFO_0019_Upper

open Boundless.Problems.Curated.FootballPoolSix

private def pow3 : Fin 6 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 81
  | ⟨5, _⟩ => 243

private def digit (n : ℕ) (i : Fin 6) : Fin 3 :=
  ⟨(n / pow3 i) % 3, Nat.mod_lt _ (by decide)⟩

private def decode (n : ℕ) : Fin 6 → Fin 3 :=
  fun i => digit n i

private def encode (w : Fin 6 → Fin 3) : ℕ :=
  (w 0).val + 3 * ((w 1).val + 3 * ((w 2).val + 3 * ((w 3).val + 3 * ((w 4).val + 3 * (w 5).val))))

private lemma encode_lt (w : Fin 6 → Fin 3) : encode w < 729 := by
  unfold encode
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have h3 := (w 3).isLt
  have h4 := (w 4).isLt
  have h5 := (w 5).isLt
  omega

private lemma decode_encode (w : Fin 6 → Fin 3) : decode (encode w) = w := by
  funext i
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have h3 := (w 3).isLt
  have h4 := (w 4).isLt
  have h5 := (w 5).isLt
  match i with
  | ⟨0, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega
  | ⟨1, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega
  | ⟨2, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega
  | ⟨3, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega
  | ⟨4, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega
  | ⟨5, _⟩ => apply Fin.ext; unfold decode digit encode pow3; dsimp; omega

private lemma encode_decode (n : ℕ) (hn : n < 729) : encode (decode n) = n := by
  unfold encode decode digit pow3
  dsimp
  omega

private def distNat (a b : ℕ) : ℕ :=
  (if a % 3 ≠ b % 3 then 1 else 0) +
  (if (a / 3) % 3 ≠ (b / 3) % 3 then 1 else 0) +
  (if (a / 9) % 3 ≠ (b / 9) % 3 then 1 else 0) +
  (if (a / 27) % 3 ≠ (b / 27) % 3 then 1 else 0) +
  (if (a / 81) % 3 ≠ (b / 81) % 3 then 1 else 0) +
  (if (a / 243) % 3 ≠ (b / 243) % 3 then 1 else 0)

private lemma hammingDist_decode (a b : ℕ) :
    hammingDist (decode a) (decode b) = distNat a b := by
  rw [hammingDist]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => decode a i ≠ decode b i)).card =
      ∑ i : Fin 6, if decode a i ≠ decode b i then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard, Fin.sum_univ_six]
  unfold distNat decode digit pow3
  simp only [Fin.ext_iff, ne_eq, Nat.div_one]

private def codeArr : Array ℕ := #[
  16, 20, 28, 48, 60, 68, 85, 86, 105, 118, 119, 120, 141, 154, 157, 160, 162, 171, 184, 197, 206, 215, 220, 225, 234, 246, 250, 251, 263, 279, 283, 285, 299, 318, 319, 323, 334, 348, 358, 374, 380, 390, 419, 429, 435, 451, 461, 475, 498, 506, 518, 538, 546, 550, 567, 584, 589, 594, 611, 612, 625, 638, 639, 649, 652, 655, 672, 686, 687, 688, 708, 725, 727
]

private def witness2D : Array (Array ℕ) := #[
  #[16, 2, 1, 25, 6, 7, 4, 0, 27, 17, 0, 1, 48, 0, 5, 0, 0, 0, 1, 1, 1, 3, 18, 1, 8, 0, 1],
  #[2, 2, 2, 3, 2, 50, 4, 2, 19, 29, 2, 10, 3, 30, 5, 31, 0, 20, 3, 2, 1, 3, 3, 3, 3, 51, 21],
  #[4, 2, 32, 4, 22, 5, 4, 4, 4, 23, 53, 5, 5, 5, 5, 4, 0, 5, 24, 13, 1, 3, 14, 5, 4, 15, 35],
  #[16, 6, 7, 6, 6, 6, 8, 6, 7, 17, 9, 10, 11, 6, 7, 8, 0, 55, 8, 13, 1, 8, 6, 7, 8, 8, 8],
  #[57, 2, 10, 11, 6, 7, 12, 38, 19, 9, 9, 9, 11, 9, 10, 11, 9, 10, 59, 9, 10, 3, 14, 39, 8, 15, 21],
  #[12, 13, 40, 12, 6, 7, 4, 12, 12, 23, 9, 10, 11, 14, 5, 12, 15, 61, 13, 13, 13, 14, 13, 14, 8, 13, 15],
  #[16, 16, 16, 16, 6, 7, 16, 65, 19, 16, 17, 17, 17, 18, 42, 17, 0, 20, 16, 18, 1, 18, 18, 18, 8, 18, 21],
  #[16, 2, 19, 44, 22, 19, 19, 19, 19, 17, 9, 10, 11, 69, 20, 20, 20, 19, 24, 45, 21, 3, 18, 21, 21, 21, 19],
  #[16, 22, 46, 22, 22, 22, 4, 22, 19, 17, 23, 23, 23, 22, 5, 23, 47, 20, 23, 13, 24, 24, 14, 71, 24, 15, 21],
  #[25, 26, 27, 25, 25, 25, 25, 26, 26, 29, 36, 28, 25, 30, 42, 31, 0, 27, 28, 28, 1, 25, 34, 28, 37, 26, 27],
  #[29, 2, 32, 25, 30, 50, 31, 26, 27, 29, 29, 29, 29, 30, 30, 29, 30, 31, 29, 45, 28, 3, 30, 39, 31, 51, 35],
  #[32, 32, 32, 25, 34, 32, 4, 26, 27, 29, 53, 32, 33, 30, 5, 31, 47, 35, 33, 34, 28, 33, 33, 33, 33, 34, 35],
  #[54, 36, 40, 25, 6, 7, 37, 26, 27, 36, 36, 36, 41, 36, 42, 37, 36, 55, 37, 36, 28, 37, 56, 39, 8, 37, 37],
  #[57, 38, 40, 44, 38, 39, 38, 38, 38, 29, 9, 10, 11, 30, 39, 31, 38, 58, 59, 45, 39, 39, 39, 39, 37, 38, 39],
  #[40, 40, 32, 41, 60, 40, 12, 38, 40, 41, 36, 40, 41, 41, 41, 41, 47, 61, 62, 13, 40, 33, 14, 39, 37, 15, 35],
  #[16, 63, 46, 25, 64, 42, 43, 26, 27, 17, 36, 42, 42, 42, 42, 43, 47, 42, 43, 45, 28, 43, 18, 42, 37, 43, 43],
  #[44, 45, 46, 44, 44, 44, 44, 38, 19, 29, 45, 67, 44, 30, 42, 31, 47, 20, 45, 45, 45, 44, 45, 39, 43, 45, 21],
  #[46, 46, 32, 44, 22, 46, 70, 47, 46, 23, 47, 46, 41, 47, 42, 47, 47, 47, 24, 45, 46, 33, 34, 71, 43, 47, 35],
  #[54, 63, 49, 25, 64, 50, 52, 26, 27, 48, 53, 49, 48, 48, 48, 48, 0, 55, 49, 49, 1, 48, 56, 49, 66, 51, 49],
  #[57, 2, 50, 50, 50, 50, 52, 51, 50, 29, 53, 67, 48, 30, 50, 31, 51, 58, 59, 51, 49, 3, 51, 50, 51, 51, 51],
  #[52, 53, 32, 52, 60, 50, 4, 52, 52, 53, 53, 53, 48, 53, 5, 52, 53, 61, 62, 53, 49, 33, 34, 71, 52, 51, 35],
  #[54, 54, 54, 54, 6, 7, 54, 65, 55, 54, 36, 55, 48, 56, 55, 55, 55, 55, 54, 56, 49, 56, 56, 56, 8, 56, 55],
  #[54, 57, 57, 57, 60, 50, 57, 38, 58, 57, 9, 10, 11, 69, 58, 58, 58, 55, 57, 59, 59, 59, 56, 39, 59, 51, 58],
  #[54, 60, 40, 60, 60, 60, 12, 60, 61, 62, 53, 61, 41, 60, 61, 61, 61, 55, 59, 13, 62, 62, 14, 71, 62, 15, 61],
  #[16, 63, 63, 64, 63, 64, 65, 63, 65, 17, 63, 67, 48, 64, 42, 66, 65, 55, 66, 63, 49, 66, 18, 71, 43, 65, 66],
  #[57, 63, 67, 44, 64, 50, 70, 65, 19, 67, 67, 67, 68, 68, 67, 68, 69, 20, 59, 45, 67, 68, 69, 71, 66, 51, 21],
  #[70, 63, 46, 70, 22, 71, 52, 65, 70, 23, 53, 67, 68, 69, 71, 70, 47, 61, 24, 72, 71, 71, 71, 71, 66, 72, 71]
]

private def checkCodeList : Bool :=
  codeArr.size == 73 &&
  (List.range 73).all (fun i => codeArr[i]! < 729) &&
  (List.range 72).all (fun i => codeArr[i]! < codeArr[i + 1]!)

private def checkRow (q : ℕ) : Bool :=
  (List.range 27).all (fun r =>
    let idx := (witness2D[q]!)[r]!
    idx < 73 && distNat (27 * q + r) (codeArr[idx]!) ≤ 1)

private lemma h_checkCodeList : checkCodeList = true := by decide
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
private lemma h_row_16 : checkRow 16 = true := by decide
private lemma h_row_17 : checkRow 17 = true := by decide
private lemma h_row_18 : checkRow 18 = true := by decide
private lemma h_row_19 : checkRow 19 = true := by decide
private lemma h_row_20 : checkRow 20 = true := by decide
private lemma h_row_21 : checkRow 21 = true := by decide
private lemma h_row_22 : checkRow 22 = true := by decide
private lemma h_row_23 : checkRow 23 = true := by decide
private lemma h_row_24 : checkRow 24 = true := by decide
private lemma h_row_25 : checkRow 25 = true := by decide
private lemma h_row_26 : checkRow 26 = true := by decide

private lemma h_checkRow (q : ℕ) (hq : q < 27) : checkRow q = true :=
  match q, hq with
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
  | 16, _ => h_row_16
  | 17, _ => h_row_17
  | 18, _ => h_row_18
  | 19, _ => h_row_19
  | 20, _ => h_row_20
  | 21, _ => h_row_21
  | 22, _ => h_row_22
  | 23, _ => h_row_23
  | 24, _ => h_row_24
  | 25, _ => h_row_25
  | 26, _ => h_row_26
  | _ + 27, h => absurd h (by omega)

private lemma codeArr_lt_729 (i : ℕ) (hi : i < 73) : codeArr[i]! < 729 := by
  have h := h_checkCodeList
  unfold checkCodeList at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1.2 i hi

private lemma codeArr_strictMono : StrictMono (fun i : Fin 73 => codeArr[i.val]!) := by
  have hstep : ∀ i : ℕ, i < 72 → codeArr[i]! < codeArr[i + 1]! := by
    have h := h_checkCodeList
    unfold checkCodeList at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h.2
  intro a b hab
  have haux : ∀ d : ℕ, ∀ x : ℕ, x + d + 1 < 73 → codeArr[x]! < codeArr[x + d + 1]! := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact hstep x (by omega)
    | succ d ih =>
      intro x hx
      have h1 := ih x (by omega)
      have h2 := hstep (x + d + 1) (by omega)
      have hidx : x + (d + 1) + 1 = (x + d + 1) + 1 := by omega
      rw [hidx]
      exact Nat.lt_trans h1 h2
  have hres := haux (b.val - a.val - 1) a.val (by have := b.isLt; omega)
  have heq : a.val + (b.val - a.val - 1) + 1 = b.val := by
    have := Fin.lt_def.mp hab
    omega
  rw [heq] at hres
  exact hres

private lemma witness_ok (w : ℕ) (hw : w < 729) :
    (witness2D[w / 27]!)[w % 27]! < 73 ∧ distNat w (codeArr[(witness2D[w / 27]!)[w % 27]!]!) ≤ 1 := by
  have hq : w / 27 < 27 := by omega
  have hr : w % 27 < 27 := Nat.mod_lt w (by decide)
  have h := h_checkRow (w / 27) hq
  unfold checkRow at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  have hqr := h (w % 27) hr
  have heq : 27 * (w / 27) + w % 27 = w := by omega
  rw [heq] at hqr
  exact hqr

private lemma upper_proof : Upper := by
  let f : Fin 73 → (Fin 6 → Fin 3) := fun i => decode (codeArr[i.val]!)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : encode (decode (codeArr[i.val]!)) = encode (decode (codeArr[j.val]!)) :=
      congrArg encode hij
    rw [encode_decode _ (codeArr_lt_729 i.val i.isLt),
        encode_decode _ (codeArr_lt_729 j.val j.isLt)] at h1
    exact codeArr_strictMono.injective h1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro w
    have hw := encode_lt w
    obtain ⟨hidx, hdist⟩ := witness_ok (encode w) hw
    let j : Fin 73 := ⟨(witness2D[encode w / 27]!)[encode w % 27]!, hidx⟩
    refine ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j), ?_⟩
    rw [← decode_encode w]
    change hammingDist (decode (encode w)) (decode (codeArr[(witness2D[encode w / 27]!)[encode w % 27]!]!)) ≤ 1
    rw [hammingDist_decode]
    exact hdist
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

end CS_F_INFO_0019_Upper

theorem BR.solution : Boundless.Problems.Curated.FootballPoolSix.Upper :=
  CS_F_INFO_0019_Upper.upper_proof
