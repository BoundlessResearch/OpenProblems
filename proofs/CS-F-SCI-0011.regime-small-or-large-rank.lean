import Boundless.Problems.Curated.GTZSubmatrixInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Boundless.Problems.Curated.GTZSubmatrixInverse
open Matrix BigOperators

private lemma cauchy_schwarz_fin {k : ℕ} (f g : Fin k → ℝ) :
    (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
  have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid : (∑ i : Fin k, ∑ j : Fin k, (f i * g j - f j * g i) ^ 2) =
      2 * ((∑ i, f i ^ 2) * (∑ i, g i ^ 2) - (∑ i, f i * g i) ^ 2) := by
    have h1 : ∀ i j : Fin k, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

private lemma quad_form_ge_of_det_nonneg (a1 b1 a2 b2 w1 w2 : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hs1 : w1 ≤ a1 ^ 2 + b1 ^ 2) (hs2 : w2 ≤ a2 ^ 2 + b2 ^ 2)
    (hdet : (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2 - w1) * (a2 ^ 2 + b2 ^ 2 - w2)) :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ (a1 * x + b1 * y) ^ 2 / w1 + (a2 * x + b2 * y) ^ 2 / w2 := by
  intro x y
  set A : ℝ := w2 * a1 ^ 2 + w1 * a2 ^ 2 - w1 * w2
  set B : ℝ := w2 * a1 * b1 + w1 * a2 * b2
  set C : ℝ := w2 * b1 ^ 2 + w1 * b2 ^ 2 - w1 * w2
  have htr : 0 ≤ A + C := by
    have htr_eq : A + C = w2 * (a1 ^ 2 + b1 ^ 2 - w1) + w1 * (a2 ^ 2 + b2 ^ 2 - w2) := by
      dsimp only [A, C]
      ring
    rw [htr_eq]
    nlinarith
  have hdisc : 0 ≤ A * C - B ^ 2 := by
    have hdisc_eq : A * C - B ^ 2 =
        w1 * w2 * ((a1 ^ 2 + b1 ^ 2 - w1) * (a2 ^ 2 + b2 ^ 2 - w2) - (a1 * a2 + b1 * b2) ^ 2) := by
      dsimp only [A, B, C]
      ring
    rw [hdisc_eq]
    have hprod : 0 < w1 * w2 := mul_pos hw1 hw2
    nlinarith
  have hQ : 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
    have hA : 0 ≤ A := by
      by_contra hlt
      push Not at hlt
      have hC : 0 < C := by linarith
      have hAC : A * C < 0 := mul_neg_of_neg_of_pos hlt hC
      nlinarith [sq_nonneg B]
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by nlinarith [sq_nonneg B]
      have : 0 ≤ C := by linarith
      rw [← hA0, hB0]
      nlinarith [sq_nonneg y]
    · have hid : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
          (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
      have hmul : 0 ≤ A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
        rw [hid]
        nlinarith [sq_nonneg (A * x + B * y), sq_nonneg y]
      nlinarith
  have hw12 : 0 < w1 * w2 := mul_pos hw1 hw2
  have hnum : (w1 * w2) * (x ^ 2 + y ^ 2) ≤
      (w1 * w2) * ((a1 * x + b1 * y) ^ 2 / w1 + (a2 * x + b2 * y) ^ 2 / w2) := by
    have hmul_eq : (w1 * w2) * ((a1 * x + b1 * y) ^ 2 / w1 + (a2 * x + b2 * y) ^ 2 / w2) -
        (w1 * w2) * (x ^ 2 + y ^ 2) = A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
      have hw1ne : w1 ≠ 0 := ne_of_gt hw1
      have hw2ne : w2 ≠ 0 := ne_of_gt hw2
      dsimp only [A, B, C]
      field_simp [hw1ne, hw2ne]
      ring
    linarith
  nlinarith

private lemma three_drop_row (a0 b0 a1 b1 a2 b2 w0 w1 w2 : ℝ)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hwsum : w0 + w1 + w2 = 1)
    (haa : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hbb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1)
    (hab : a0 * b0 + a1 * b1 + a2 * b2 = 0)
    (hs2 : a2 ^ 2 + b2 ^ 2 ≤ w2) :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ (a0 * x + b0 * y) ^ 2 / w0 + (a1 * x + b1 * y) ^ 2 / w1 := by
  intro x y
  have htot : (a0 * x + b0 * y) ^ 2 + (a1 * x + b1 * y) ^ 2 + (a2 * x + b2 * y) ^ 2 =
      x ^ 2 + y ^ 2 := by
    linear_combination x ^ 2 * haa + 2 * x * y * hab + y ^ 2 * hbb
  have hcs : (a2 * x + b2 * y) ^ 2 ≤ (a2 ^ 2 + b2 ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (a2 * y - b2 * x)]
  have hrem : (w0 + w1) * (x ^ 2 + y ^ 2) ≤
      (a0 * x + b0 * y) ^ 2 + (a1 * x + b1 * y) ^ 2 := by
    have : 1 - w2 = w0 + w1 := by linarith
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h0le : (a0 * x + b0 * y) ^ 2 / (w0 + w1) ≤ (a0 * x + b0 * y) ^ 2 / w0 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hw0 (by linarith)
  have h1le : (a1 * x + b1 * y) ^ 2 / (w0 + w1) ≤ (a1 * x + b1 * y) ^ 2 / w1 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hw1 (by linarith)
  have hw01 : 0 < w0 + w1 := by linarith
  have hdiv : x ^ 2 + y ^ 2 ≤
      (a0 * x + b0 * y) ^ 2 / (w0 + w1) + (a1 * x + b1 * y) ^ 2 / (w0 + w1) := by
    rw [← add_div, le_div_iff₀ hw01]
    linarith
  linarith

private lemma weighted_rank_two_three (a b w : Fin 3 → ℝ)
    (hwpos : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1)
    (haa : ∑ i, a i ^ 2 = 1) (hbb : ∑ i, b i ^ 2 = 1) (hab : ∑ i, a i * b i = 0) :
    ∃ i j : Fin 3, i ≠ j ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤
        (a i * x + b i * y) ^ 2 / w i + (a j * x + b j * y) ^ 2 / w j := by
  have hwsum' : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hwsum
  have haa' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using haa
  have hbb' : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hbb
  have hab' : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hab
  set s0 : ℝ := a 0 ^ 2 + b 0 ^ 2
  set s1 : ℝ := a 1 ^ 2 + b 1 ^ 2
  set s2 : ℝ := a 2 ^ 2 + b 2 ^ 2
  by_cases h2 : s2 ≤ w 2
  · refine ⟨0, 1, by decide, ?_⟩
    exact three_drop_row (a 0) (b 0) (a 1) (b 1) (a 2) (b 2) (w 0) (w 1) (w 2)
      (hwpos 0) (hwpos 1) hwsum' haa' hbb' hab' h2
  · by_cases h0 : s0 ≤ w 0
    · refine ⟨1, 2, by decide, ?_⟩
      exact three_drop_row (a 1) (b 1) (a 2) (b 2) (a 0) (b 0) (w 1) (w 2) (w 0)
        (hwpos 1) (hwpos 2) (by linarith) (by linarith) (by linarith) (by linarith) h0
    · by_cases h1 : s1 ≤ w 1
      · refine ⟨2, 0, by decide, ?_⟩
        exact three_drop_row (a 2) (b 2) (a 0) (b 0) (a 1) (b 1) (w 2) (w 0) (w 1)
          (hwpos 2) (hwpos 0) (by linarith) (by linarith) (by linarith) (by linarith) h1
      · push Not at h0 h1 h2
        have hd01 : (a 0 * a 1 + b 0 * b 1) ^ 2 = s0 * s1 - (1 - s2) := by
          dsimp only [s0, s1, s2]
          linear_combination
            -(b 0 ^ 2 + b 1 ^ 2) * haa' - (1 - a 2 ^ 2) * hbb' +
              (a 0 * b 0 + a 1 * b 1 - a 2 * b 2) * hab'
        have hd12 : (a 1 * a 2 + b 1 * b 2) ^ 2 = s1 * s2 - (1 - s0) := by
          dsimp only [s0, s1, s2]
          linear_combination
            -(b 1 ^ 2 + b 2 ^ 2) * haa' - (1 - a 0 ^ 2) * hbb' +
              (a 1 * b 1 + a 2 * b 2 - a 0 * b 0) * hab'
        have hd20 : (a 2 * a 0 + b 2 * b 0) ^ 2 = s2 * s0 - (1 - s1) := by
          dsimp only [s0, s1, s2]
          linear_combination
            -(b 2 ^ 2 + b 0 ^ 2) * haa' - (1 - a 1 ^ 2) * hbb' +
              (a 2 * b 2 + a 0 * b 0 - a 1 * b 1) * hab'
        set D01 : ℝ := (s0 - w 0) * (s1 - w 1) - (a 0 * a 1 + b 0 * b 1) ^ 2
        set D12 : ℝ := (s1 - w 1) * (s2 - w 2) - (a 1 * a 2 + b 1 * b 2) ^ 2
        set D20 : ℝ := (s2 - w 2) * (s0 - w 0) - (a 2 * a 0 + b 2 * b 0) ^ 2
        have hD01 : D01 = 1 - s2 - w 0 * s1 - w 1 * s0 + w 0 * w 1 := by
          dsimp only [D01]
          rw [hd01]
          ring
        have hD12 : D12 = 1 - s0 - w 1 * s2 - w 2 * s1 + w 1 * w 2 := by
          dsimp only [D12]
          rw [hd12]
          ring
        have hD20 : D20 = 1 - s1 - w 2 * s0 - w 0 * s2 + w 2 * w 0 := by
          dsimp only [D20]
          rw [hd20]
          ring
        have : s0 + s1 + s2 = 2 := by
          dsimp only [s0, s1, s2]
          linarith
        have hcomb : w 0 * (1 - w 0) * D12 + w 1 * (1 - w 1) * D20 +
            w 2 * (1 - w 2) * D01 = 0 := by
          have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
          have hs2 : s2 = 2 - s0 - s1 := by linarith
          rw [hD01, hD12, hD20, hw2, hs2]
          ring
        have hc0 : 0 < w 0 * (1 - w 0) := mul_pos (hwpos 0) (by linarith [hwpos 1, hwpos 2])
        have hc1 : 0 < w 1 * (1 - w 1) := mul_pos (hwpos 1) (by linarith [hwpos 0, hwpos 2])
        have hc2 : 0 < w 2 * (1 - w 2) := mul_pos (hwpos 2) (by linarith [hwpos 0, hwpos 1])
        by_cases hp01 : 0 ≤ D01
        · refine ⟨0, 1, by decide, ?_⟩
          exact quad_form_ge_of_det_nonneg (a 0) (b 0) (a 1) (b 1) (w 0) (w 1)
            (hwpos 0) (hwpos 1) (le_of_lt h0) (le_of_lt h1) (by linarith)
        · by_cases hp12 : 0 ≤ D12
          · refine ⟨1, 2, by decide, ?_⟩
            exact quad_form_ge_of_det_nonneg (a 1) (b 1) (a 2) (b 2) (w 1) (w 2)
              (hwpos 1) (hwpos 2) (le_of_lt h1) (le_of_lt h2) (by linarith)
          · have hp20 : 0 ≤ D20 := by nlinarith
            refine ⟨2, 0, by decide, ?_⟩
            exact quad_form_ge_of_det_nonneg (a 2) (b 2) (a 0) (b 0) (w 2) (w 0)
              (hwpos 2) (hwpos 0) (le_of_lt h2) (le_of_lt h0) (by linarith)

private lemma weighted_rank_two_step {n : ℕ} (hn : 4 ≤ n) (a b w : Fin n → ℝ)
    (hwpos : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1)
    (haa : ∑ i, a i ^ 2 = 1) (hbb : ∑ i, b i ^ 2 = 1) (hab : ∑ i, a i * b i = 0) :
    ∃ (α : Fin n → ℝ) (k : Fin n),
      (∀ i, 0 ≤ α i) ∧ α k = 0 ∧
      (∑ i, α i * a i ^ 2 = 1) ∧ (∑ i, α i * b i ^ 2 = 1) ∧
      (∑ i, α i * (a i * b i) = 0) ∧ (∑ i, α i * w i ≤ 1) := by
  by_cases hzero : ∃ k : Fin n, a k ^ 2 + b k ^ 2 = 0
  · obtain ⟨k, hk⟩ := hzero
    have hak : a k = 0 := by nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
    have hbk : b k = 0 := by nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
    refine ⟨fun i => if i = k then 0 else 1, k, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · have h1 : ∀ i : Fin n, (if i = k then (0 : ℝ) else 1) * a i ^ 2 = a i ^ 2 := by
        intro i
        split_ifs with hi
        · subst hi
          simp [hak]
        · ring
      simp_rw [h1]
      exact haa
    · have h1 : ∀ i : Fin n, (if i = k then (0 : ℝ) else 1) * b i ^ 2 = b i ^ 2 := by
        intro i
        split_ifs with hi
        · subst hi
          simp [hbk]
        · ring
      simp_rw [h1]
      exact hbb
    · have h1 : ∀ i : Fin n, (if i = k then (0 : ℝ) else 1) * (a i * b i) = a i * b i := by
        intro i
        split_ifs with hi
        · subst hi
          simp [hak]
        · ring
      simp_rw [h1]
      exact hab
    · have hle : ∑ i : Fin n, (if i = k then (0 : ℝ) else 1) * w i ≤ ∑ i : Fin n, w i := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · linarith [hwpos i]
        · linarith
      linarith
  · push Not at hzero
    have hpos : ∀ i : Fin n, 0 < a i ^ 2 + b i ^ 2 := fun i =>
      lt_of_le_of_ne (by positivity) (Ne.symm (hzero i))
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun c j =>
          match j with
          | 0 => ∑ i, c i * a i ^ 2
          | 1 => ∑ i, c i * b i ^ 2
          | 2 => ∑ i, c i * (a i * b i)
        map_add' := fun c d => by
          ext j
          fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext j
          fin_cases j <;> simp [mul_assoc, Finset.mul_sum] }
    have hnotinj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hle
      omega
    have hker : ∃ c : Fin n → ℝ, c ≠ 0 ∧ L c = 0 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
      push Not at hnotinj
      obtain ⟨c, hc, hne⟩ := hnotinj
      exact ⟨c, hne, hc⟩
    obtain ⟨c0, hc0ne, hLc0⟩ := hker
    obtain ⟨c, hcne, hLc, hcw⟩ : ∃ c : Fin n → ℝ, c ≠ 0 ∧ L c = 0 ∧ ∑ i, c i * w i ≤ 0 := by
      by_cases hle : ∑ i, c0 i * w i ≤ 0
      · exact ⟨c0, hc0ne, hLc0, hle⟩
      · refine ⟨-c0, neg_ne_zero.mpr hc0ne, by rw [map_neg, hLc0, neg_zero], ?_⟩
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        linarith
    have hca : ∑ i, c i * a i ^ 2 = 0 := congrFun hLc 0
    have hcb : ∑ i, c i * b i ^ 2 = 0 := congrFun hLc 1
    have hcab : ∑ i, c i * (a i * b i) = 0 := congrFun hLc 2
    have hneg_ex : ∃ m : Fin n, c m < 0 := by
      by_contra hall
      push Not at hall
      have hpos_ex : ∃ m : Fin n, 0 < c m := by
        by_contra h0
        push Not at h0
        apply hcne
        ext i
        exact le_antisymm (h0 i) (hall i)
      obtain ⟨m, hm⟩ := hpos_ex
      have hsum_pos : 0 < ∑ i : Fin n, c i * (a i ^ 2 + b i ^ 2) := by
        refine Finset.sum_pos' (fun i _ => mul_nonneg (hall i) (le_of_lt (hpos i))) ?_
        exact ⟨m, Finset.mem_univ m, mul_pos hm (hpos m)⟩
      have hsum_zero : ∑ i : Fin n, c i * (a i ^ 2 + b i ^ 2) = 0 := by
        have hsplit : ∀ i : Fin n, c i * (a i ^ 2 + b i ^ 2) =
            c i * a i ^ 2 + c i * b i ^ 2 := fun i => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, hca, hcb, add_zero]
      linarith
    let neg : Finset (Fin n) := Finset.univ.filter fun i => c i < 0
    have hneg_ne : neg.Nonempty := by
      obtain ⟨m, hm⟩ := hneg_ex
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
    obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image neg (fun i => -1 / c i) hneg_ne
    have hck : c k < 0 := (Finset.mem_filter.mp hkmem).2
    set t : ℝ := -1 / c k
    have htpos : 0 < t := div_pos_of_neg_of_neg (by norm_num) hck
    refine ⟨fun i => 1 + t * c i, k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hci : c i < 0
      · have hle : t ≤ -1 / c i := hkmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)
        have hmul : (-1 / c i) * c i ≤ t * c i := mul_le_mul_of_nonpos_right hle (le_of_lt hci)
        have hsimp : (-1 / c i) * c i = -1 := div_mul_cancel₀ (-1) (ne_of_lt hci)
        linarith
      · push Not at hci
        nlinarith
    · dsimp only [t]
      have hsimp : (-1 / c k) * c k = -1 := div_mul_cancel₀ (-1) (ne_of_lt hck)
      linarith
    · have h1 : ∀ i : Fin n, (1 + t * c i) * a i ^ 2 = a i ^ 2 + t * (c i * a i ^ 2) :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, haa, hca]
      ring
    · have h1 : ∀ i : Fin n, (1 + t * c i) * b i ^ 2 = b i ^ 2 + t * (c i * b i ^ 2) :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hbb, hcb]
      ring
    · have h1 : ∀ i : Fin n, (1 + t * c i) * (a i * b i) = a i * b i + t * (c i * (a i * b i)) :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hab, hcab]
      ring
    · have h1 : ∀ i : Fin n, (1 + t * c i) * w i = w i + t * (c i * w i) :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum]
      nlinarith

private lemma weighted_rank_two :
    ∀ n : ℕ, 2 ≤ n → ∀ a b w : Fin n → ℝ,
      (∀ i, 0 < w i) → (∑ i, w i = 1) →
      (∑ i, a i ^ 2 = 1) → (∑ i, b i ^ 2 = 1) → (∑ i, a i * b i = 0) →
      ∃ i j : Fin n, i ≠ j ∧
        ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤
          (a i * x + b i * y) ^ 2 / w i + (a j * x + b j * y) ^ 2 / w j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a b w hwpos hwsum haa hbb hab
    by_cases hn2 : n = 2
    · subst hn2
      refine ⟨0, 1, by decide, fun x y => ?_⟩
      have hw01 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hwsum
      have haa' : a 0 ^ 2 + a 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using haa
      have hbb' : b 0 ^ 2 + b 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hbb
      have hab' : a 0 * b 0 + a 1 * b 1 = 0 := by simpa [Fin.sum_univ_two] using hab
      have h0 : (a 0 * x + b 0 * y) ^ 2 ≤ (a 0 * x + b 0 * y) ^ 2 / w 0 := by
        rw [le_div_iff₀ (hwpos 0)]
        nlinarith [sq_nonneg (a 0 * x + b 0 * y), hwpos 1]
      have h1 : (a 1 * x + b 1 * y) ^ 2 ≤ (a 1 * x + b 1 * y) ^ 2 / w 1 := by
        rw [le_div_iff₀ (hwpos 1)]
        nlinarith [sq_nonneg (a 1 * x + b 1 * y), hwpos 0]
      have hid : (a 0 * x + b 0 * y) ^ 2 + (a 1 * x + b 1 * y) ^ 2 = x ^ 2 + y ^ 2 := by
        linear_combination x ^ 2 * haa' + 2 * x * y * hab' + y ^ 2 * hbb'
      linarith
    · by_cases hn3 : n = 3
      · subst hn3
        exact weighted_rank_two_three a b w hwpos hwsum haa hbb hab
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨α, k, hαnn, hαk, hαa, hαb, hαab, hαw⟩ :=
          weighted_rank_two_step hn4 a b w hwpos hwsum haa hbb hab
        let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < α i
        have hknot : k ∉ S := by
          simp [S, hαk]
        have hSlt : S.card < n := by
          have hss : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ S, fun heq => ?_⟩
            exact hknot (heq.symm ▸ Finset.mem_univ k)
          simpa using Finset.card_lt_card hss
        have hsum_restrict : ∀ f : Fin n → ℝ,
            (∑ i ∈ S, α i * f i) = ∑ i : Fin n, α i * f i := by
          intro f
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          have hle : α i ≤ 0 := by
            simpa [S] using hi
          have h0 : α i = 0 := le_antisymm hle (hαnn i)
          simp [h0]
        have hSa : ∑ i ∈ S, α i * a i ^ 2 = 1 := (hsum_restrict _).trans hαa
        have hSb : ∑ i ∈ S, α i * b i ^ 2 = 1 := (hsum_restrict _).trans hαb
        have hSab : ∑ i ∈ S, α i * (a i * b i) = 0 := (hsum_restrict _).trans hαab
        have hSge2 : 2 ≤ S.card := by
          by_contra hlt2
          have hle1 : S.card ≤ 1 := by omega
          rcases Finset.eq_empty_or_nonempty S with hSempty | ⟨i0, hi0⟩
          · rw [hSempty] at hSa
            simp at hSa
          · have hSeq : S = {i0} := by
              ext j
              simp only [Finset.mem_singleton]
              exact ⟨fun hj => Finset.card_le_one.mp hle1 j hj i0 hi0, fun h => h ▸ hi0⟩
            rw [hSeq, Finset.sum_singleton] at hSa hSb hSab
            have hprod : (α i0 * a i0 ^ 2) * (α i0 * b i0 ^ 2) = (α i0 * (a i0 * b i0)) ^ 2 := by
              ring
            rw [hSa, hSb, hSab] at hprod
            norm_num at hprod
        set W : ℝ := ∑ i ∈ S, α i * w i
        have hWle : W ≤ 1 := by
          have hWeq : W = ∑ i : Fin n, α i * w i := hsum_restrict w
          linarith
        have hWpos : 0 < W := by
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i0, hi0⟩ := hSne
          refine Finset.sum_pos' (fun i hi => mul_nonneg (le_of_lt (Finset.mem_filter.mp hi).2)
              (le_of_lt (hwpos i))) ?_
          exact ⟨i0, hi0, mul_pos (Finset.mem_filter.mp hi0).2 (hwpos i0)⟩
        let e : Fin S.card ≃ S := S.equivFin.symm
        let a' : Fin S.card → ℝ := fun m => Real.sqrt (α (e m).1) * a (e m).1
        let b' : Fin S.card → ℝ := fun m => Real.sqrt (α (e m).1) * b (e m).1
        let w' : Fin S.card → ℝ := fun m => α (e m).1 * w (e m).1 / W
        have hαm_pos : ∀ m : Fin S.card, 0 < α (e m).1 := fun m =>
          (Finset.mem_filter.mp (e m).2).2
        have hw'pos : ∀ m : Fin S.card, 0 < w' m := fun m =>
          div_pos (mul_pos (hαm_pos m) (hwpos (e m).1)) hWpos
        have hw'sum : ∑ m : Fin S.card, w' m = 1 := by
          have h1 : (∑ m : Fin S.card, α (e m).1 * w (e m).1 / W) =
              (∑ m : Fin S.card, α (e m).1 * w (e m).1) / W := by
            rw [Finset.sum_div]
          rw [show (∑ m : Fin S.card, w' m) = (∑ m : Fin S.card, α (e m).1 * w (e m).1) / W from h1]
          have h2 : (∑ m : Fin S.card, α (e m).1 * w (e m).1) = W := by
            rw [Fintype.sum_equiv e _ (fun s : S => α s.1 * w s.1) (fun _ => rfl)]
            exact Finset.sum_coe_sort S (fun i => α i * w i)
          rw [h2, div_self (ne_of_gt hWpos)]
        have ha'a' : ∑ m : Fin S.card, a' m ^ 2 = 1 := by
          have h1 : ∀ m : Fin S.card, a' m ^ 2 = α (e m).1 * a (e m).1 ^ 2 := by
            intro m
            dsimp only [a']
            rw [mul_pow, Real.sq_sqrt (le_of_lt (hαm_pos m))]
          simp_rw [h1]
          rw [Fintype.sum_equiv e _ (fun s : S => α s.1 * a s.1 ^ 2) (fun _ => rfl)]
          exact (Finset.sum_coe_sort S (fun i => α i * a i ^ 2)).trans hSa
        have hb'b' : ∑ m : Fin S.card, b' m ^ 2 = 1 := by
          have h1 : ∀ m : Fin S.card, b' m ^ 2 = α (e m).1 * b (e m).1 ^ 2 := by
            intro m
            dsimp only [b']
            rw [mul_pow, Real.sq_sqrt (le_of_lt (hαm_pos m))]
          simp_rw [h1]
          rw [Fintype.sum_equiv e _ (fun s : S => α s.1 * b s.1 ^ 2) (fun _ => rfl)]
          exact (Finset.sum_coe_sort S (fun i => α i * b i ^ 2)).trans hSb
        have ha'b' : ∑ m : Fin S.card, a' m * b' m = 0 := by
          have h1 : ∀ m : Fin S.card, a' m * b' m = α (e m).1 * (a (e m).1 * b (e m).1) := by
            intro m
            dsimp only [a', b']
            have hsq : Real.sqrt (α (e m).1) * Real.sqrt (α (e m).1) = α (e m).1 :=
              Real.mul_self_sqrt (le_of_lt (hαm_pos m))
            calc
              Real.sqrt (α (e m).1) * a (e m).1 * (Real.sqrt (α (e m).1) * b (e m).1)
                  = (Real.sqrt (α (e m).1) * Real.sqrt (α (e m).1)) * (a (e m).1 * b (e m).1) := by
                    ring
              _ = α (e m).1 * (a (e m).1 * b (e m).1) := by rw [hsq]
          simp_rw [h1]
          rw [Fintype.sum_equiv e _ (fun s : S => α s.1 * (a s.1 * b s.1)) (fun _ => rfl)]
          exact (Finset.sum_coe_sort S (fun i => α i * (a i * b i))).trans hSab
        obtain ⟨p, q, hpq, hbound⟩ := ih S.card hSlt hSge2 a' b' w' hw'pos hw'sum ha'a' hb'b' ha'b'
        refine ⟨(e p).1, (e q).1, fun heq => hpq (e.injective (Subtype.ext heq)), fun x y => ?_⟩
        have hterm : ∀ m : Fin S.card,
            (a' m * x + b' m * y) ^ 2 / w' m =
              W * ((a (e m).1 * x + b (e m).1 * y) ^ 2 / w (e m).1) := by
          intro m
          dsimp only [a', b', w']
          have hsq : (Real.sqrt (α (e m).1) * a (e m).1 * x +
              Real.sqrt (α (e m).1) * b (e m).1 * y) ^ 2 =
              α (e m).1 * (a (e m).1 * x + b (e m).1 * y) ^ 2 := by
            have hfac : Real.sqrt (α (e m).1) * a (e m).1 * x +
                Real.sqrt (α (e m).1) * b (e m).1 * y =
                Real.sqrt (α (e m).1) * (a (e m).1 * x + b (e m).1 * y) := by ring
            rw [hfac, mul_pow, Real.sq_sqrt (le_of_lt (hαm_pos m))]
          rw [hsq]
          have hαne : α (e m).1 ≠ 0 := ne_of_gt (hαm_pos m)
          have hwne : w (e m).1 ≠ 0 := ne_of_gt (hwpos (e m).1)
          have hWne : W ≠ 0 := ne_of_gt hWpos
          field_simp [hαne, hwne, hWne]
        have hxy := hbound x y
        rw [hterm p, hterm q] at hxy
        have hnn : 0 ≤ (a (e p).1 * x + b (e p).1 * y) ^ 2 / w (e p).1 +
            (a (e q).1 * x + b (e q).1 * y) ^ 2 / w (e q).1 :=
          add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt (hwpos (e p).1)))
            (div_nonneg (sq_nonneg _) (le_of_lt (hwpos (e q).1)))
        nlinarith

private lemma holdsAt_rank_one {n : ℕ} (hn : 1 < n) : HoldsAt n 1 := by
  intro U hU
  have hsum : ∑ i : Fin n, U i 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hU 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
    simpa [sq] using h00
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => U i 0 ^ 2) hne
  have hle : (1 : ℝ) ≤ (n : ℝ) * U i0 0 ^ 2 := by
    have h1 : (∑ i : Fin n, U i 0 ^ 2) ≤ ∑ _ : Fin n, U i0 0 ^ 2 :=
      Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  refine ⟨fun _ => i0, fun a b _ => Subsingleton.elim a b, fun x => ?_⟩
  simp only [Fin.sum_univ_one]
  have hsq : (U i0 0 * x 0) ^ 2 = U i0 0 ^ 2 * x 0 ^ 2 := by ring
  rw [hsq]
  nlinarith [sq_nonneg (x 0)]

private lemma holdsAt_rank_two {n : ℕ} (hn : 2 < n) : HoldsAt n 2 := by
  intro U hU
  have haa : ∑ i : Fin n, U i 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hU 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
    simpa [sq] using h00
  have hbb : ∑ i : Fin n, U i 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
    simpa [sq] using h11
  have hab : ∑ i : Fin n, U i 0 * U i 1 = 0 := by
    have h01 := congrFun (congrFun hU 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact h01
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos : ∀ _ : Fin n, 0 < (1 : ℝ) / (n : ℝ) := fun _ => div_pos one_pos hn_pos
  have hwsum : ∑ _ : Fin n, (1 : ℝ) / (n : ℝ) = 1 := by
    simp [div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hn_pos)]
  obtain ⟨i, j, hij, hbound⟩ :=
    weighted_rank_two n (by omega) (fun k => U k 0) (fun k => U k 1)
      (fun _ => (1 : ℝ) / (n : ℝ)) hwpos hwsum haa hbb hab
  let s : Fin 2 → Fin n := ![i, j]
  have hinj : Function.Injective s := by
    intro a b hab_eq
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab_eq hij
    · exact absurd hab_eq.symm hij
    · rfl
  refine ⟨s, hinj, fun x => ?_⟩
  have hxy := hbound (x 0) (x 1)
  have hrhs : (U i 0 * x 0 + U i 1 * x 1) ^ 2 / (1 / (n : ℝ)) +
      (U j 0 * x 0 + U j 1 * x 1) ^ 2 / (1 / (n : ℝ)) =
      (n : ℝ) * ((U i 0 * x 0 + U i 1 * x 1) ^ 2 + (U j 0 * x 0 + U j 1 * x 1) ^ 2) := by
    field_simp [ne_of_gt hn_pos]
  rw [hrhs] at hxy
  simpa [s, Fin.sum_univ_two] using hxy

private lemma transpose_good_bound {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ y : Fin m → ℝ, (∑ j, y j ^ 2) ≤ c * ∑ i, (∑ j, M i j * y j) ^ 2) :
    ∀ w : Fin m → ℝ, (∑ i, w i ^ 2) ≤ c * ∑ j, (∑ i, M i j * w i) ^ 2 := by
  intro w
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin M
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 := hM y
    have hsum0 : (∑ i, (∑ j, M i j * y j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (T y) i = 0 := congrFun hy i
      simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hi
      simp [hi]
    rw [hsum0, mul_zero] at h0
    ext j
    have hj : y j ^ 2 ≤ 0 := le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (y k))
      (Finset.mem_univ j)) h0
    have hj0 : y j = 0 := by nlinarith [sq_nonneg (y j)]
    exact hj0
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj w
  have hwy : ∀ i : Fin m, w i = ∑ j, M i j * y j := by
    intro i
    have hi := congrFun hy i
    simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi.symm
  have hdot : (∑ i, w i ^ 2) = ∑ j, (∑ i, M i j * w i) * y j := by
    calc
      (∑ i, w i ^ 2) = ∑ i, w i * (∑ j, M i j * y j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, ← hwy i]
      _ = ∑ i, ∑ j, (M i j * w i) * y j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, (M i j * w i) * y j := Finset.sum_comm
      _ = ∑ j, (∑ i, M i j * w i) * y j := by
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hcs := cauchy_schwarz_fin (fun j => ∑ i, M i j * w i) y
  rw [← hdot] at hcs
  have hyb := hM y
  have hMy : (∑ i, (∑ j, M i j * y j) ^ 2) = ∑ i, w i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by rw [hwy i]
  rw [hMy] at hyb
  have h4 : (∑ i, w i ^ 2) ^ 2 ≤ (∑ j, (∑ i, M i j * w i) ^ 2) * (c * ∑ i, w i ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hyb (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hw0 : ∑ i, w i ^ 2 = 0
  · rw [hw0]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hwpos : 0 < ∑ i, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
    nlinarith

private lemma exists_orth_complement {n r : ℕ} (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    ∃ V : Matrix (Fin n) (Fin (n - r)) ℝ,
      Vᵀ * V = 1 ∧ Uᵀ * V = 0 ∧
      ∀ z : Fin n → ℝ,
        (∑ j : Fin r, (∑ i, U i j * z i) ^ 2) +
        (∑ m : Fin (n - r), (∑ i, V i m * z i) ^ 2) = ∑ i, z i ^ 2 := by
  let cols : Fin r → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => U i j)
  have hinner : ∀ j1 j2 : Fin r, inner ℝ (cols j1) (cols j2) = (Uᵀ * U) j1 j2 := by
    intro j1 j2
    simp only [cols, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hortho : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro j1 j2
    rw [hinner, hU, Matrix.one_apply]
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range cols)
  have hKdim : Module.finrank ℝ K = r := by
    simpa [K] using finrank_span_eq_card hortho.linearIndependent
  have hsumdim := Submodule.finrank_add_finrank_orthogonal K
  rw [hKdim, finrank_euclideanSpace_fin] at hsumdim
  have hperpdim : Module.finrank ℝ Kᗮ = n - r := by omega
  let b : OrthonormalBasis (Fin (n - r)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hperpdim)
  let V : Matrix (Fin n) (Fin (n - r)) ℝ := fun i m => (b m : EuclideanSpace ℝ (Fin n)) i
  have hVV : Vᵀ * V = 1 := by
    ext m1 m2
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    have h1 : inner ℝ (b m1) (b m2) = if m1 = m2 then (1 : ℝ) else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) m1 m2
    have h2 : inner ℝ (b m1) (b m2) =
        ∑ i : Fin n, V i m1 * V i m2 := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => by simp [V, mul_comm]
    rw [← h2, h1]
  have hUV : Uᵀ * V = 0 := by
    ext j m
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.zero_apply]
    have hmemK : cols j ∈ K := Submodule.subset_span ⟨j, rfl⟩
    have hmemP : (b m : EuclideanSpace ℝ (Fin n)) ∈ Kᗮ := (b m).2
    have horth := (Submodule.mem_orthogonal K _).mp hmemP (cols j) hmemK
    have h2 : inner ℝ (cols j) (b m : EuclideanSpace ℝ (Fin n)) =
        ∑ i : Fin n, U i j * V i m := by
      simp only [cols, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => by simp [V, mul_comm]
    rw [← h2, horth]
  refine ⟨V, hVV, hUV, fun z => ?_⟩
  have hadd : r + (n - r) = n := Nat.add_sub_of_le hr
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr hadd)
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i l =>
    match e.symm l with
    | Sum.inl j => U i j
    | Sum.inr m => V i m
  have hQTQ : Qᵀ * Q = 1 := by
    ext l1 l2
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    have hQdef : ∀ i l, Q i l = match e.symm l with | Sum.inl j => U i j | Sum.inr m => V i m :=
      fun _ _ => rfl
    simp_rw [hQdef]
    cases h1 : e.symm l1 with
    | inl j1 =>
      cases h2 : e.symm l2 with
      | inl j2 =>
        have hU12 := congrFun (congrFun hU j1) j2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hU12
        rw [hU12]
        have hiff : j1 = j2 ↔ l1 = l2 := by
          constructor
          · intro hj
            subst hj
            exact e.symm.injective (h1.trans h2.symm)
          · intro hl
            subst hl
            exact Sum.inl.inj (h1.symm.trans h2)
        by_cases h : j1 = j2
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      | inr m2 =>
        have hUV12 := congrFun (congrFun hUV j1) m2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hUV12
        have hne : l1 ≠ l2 := fun hl => by
          subst hl
          exact Sum.inl_ne_inr (h1.symm.trans h2)
        simp [hUV12, hne]
    | inr m1 =>
      cases h2 : e.symm l2 with
      | inl j2 =>
        have hUV21 := congrFun (congrFun hUV j2) m1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hUV21
        have hcomm : (∑ i : Fin n, V i m1 * U i j2) = ∑ i : Fin n, U i j2 * V i m1 :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hne : l1 ≠ l2 := fun hl => by
          subst hl
          exact Sum.inr_ne_inl (h1.symm.trans h2)
        simp [hcomm, hUV21, hne]
      | inr m2 =>
        have hV12 := congrFun (congrFun hVV m1) m2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hV12
        rw [hV12]
        have hiff : m1 = m2 ↔ l1 = l2 := by
          constructor
          · intro hm
            subst hm
            exact e.symm.injective (h1.trans h2.symm)
          · intro hl
            subst hl
            exact Sum.inr.inj (h1.symm.trans h2)
        by_cases h : m1 = m2
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hparseval : (∑ l : Fin n, (∑ i, Q i l * z i) ^ 2) = ∑ i, z i ^ 2 := by
    calc
      (∑ l : Fin n, (∑ i, Q i l * z i) ^ 2)
          = ∑ l : Fin n, ∑ i : Fin n, ∑ i' : Fin n, (Q i l * z i) * (Q i' l * z i') := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ i' : Fin n, z i * z i' * (∑ l : Fin n, Q i l * Q i' l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i : Fin n, ∑ i' : Fin n, z i * z i' * (if i = i' then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
            have hij := congrFun (congrFun hQQT i) i'
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
            rw [hij]
      _ = ∑ i : Fin n, z i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [sq]
  have hsplit : (∑ l : Fin n, (∑ i, Q i l * z i) ^ 2) =
      (∑ j : Fin r, (∑ i, U i j * z i) ^ 2) +
      (∑ m : Fin (n - r), (∑ i, V i m * z i) ^ 2) := by
    rw [← Fintype.sum_equiv e (fun s => (∑ i, Q i (e s) * z i) ^ 2)
      (fun l => (∑ i, Q i l * z i) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Q]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp [Q]
  rw [← hsplit, hparseval]

private lemma holdsAt_compl {n r : ℕ} (h1 : 1 ≤ r) (h2 : r < n)
    (hcompl : HoldsAt n (n - r)) : HoldsAt n r := by
  intro U hU
  obtain ⟨V, hVV, hUV, hparseval⟩ := exists_orth_complement (le_of_lt h2) U hU
  obtain ⟨sV, hsVinj, hsVgood⟩ := hcompl V hVV
  let J : Finset (Fin n) := Finset.univ.image sV
  let I : Finset (Fin n) := Finset.univ \ J
  have hJcard : J.card = n - r := by
    rw [Finset.card_image_of_injective _ hsVinj, Finset.card_univ, Fintype.card_fin]
  have hIcard : I.card = r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJcard]
    omega
  let eI : Fin r ≃ I := (finCongr hIcard.symm).trans I.equivFin.symm
  let sU : Fin r → Fin n := fun k => (eI k).1
  have hsUinj : Function.Injective sU := fun a b h => eI.injective (Subtype.ext h)
  refine ⟨sU, hsUinj, fun x => ?_⟩
  let z : Fin n → ℝ := fun i => ∑ j : Fin r, U i j * x j
  let zI : Fin n → ℝ := fun i => if i ∈ I then z i else 0
  let zJ : Fin n → ℝ := fun i => if i ∈ J then z i else 0
  have hz_norm : (∑ i : Fin n, z i ^ 2) = ∑ j : Fin r, x j ^ 2 := by
    calc
      (∑ i : Fin n, z i ^ 2) = ∑ i : Fin n, ∑ j1 : Fin r, ∑ j2 : Fin r,
          (U i j1 * x j1) * (U i j2 * x j2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [z]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j1 _ => Finset.mul_sum _ _ _
      _ = ∑ j1 : Fin r, ∑ j2 : Fin r, x j1 * x j2 * (∑ i : Fin n, U i j1 * U i j2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j1 : Fin r, ∑ j2 : Fin r, x j1 * x j2 * (if j1 = j2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
        have hij := congrFun (congrFun hU j1) j2
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
        rw [hij]
      _ = ∑ j : Fin r, x j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => by simp [sq]
  have hpart : ∀ i : Fin n, z i = zI i + zJ i := by
    intro i
    dsimp only [zI, zJ, I]
    by_cases hi : i ∈ J <;> simp [hi]
  have hnorm_split : (∑ i : Fin n, z i ^ 2) =
      (∑ i : Fin n, zI i ^ 2) + (∑ i : Fin n, zJ i ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [zI, zJ, I]
    by_cases hi : i ∈ J <;> simp [hi]
  have hzI_eq : (∑ i : Fin n, zI i ^ 2) = ∑ k : Fin r, (∑ j, U (sU k) j * x j) ^ 2 := by
    have h1 : (∑ i : Fin n, zI i ^ 2) = ∑ i ∈ I, z i ^ 2 := by
      have hite : ∀ i : Fin n, zI i ^ 2 = if i ∈ I then z i ^ 2 else 0 := by
        intro i
        dsimp only [zI]
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1]
    symm
    rw [Fintype.sum_equiv eI (fun k => (∑ j, U (sU k) j * x j) ^ 2)
      (fun s : I => z s.1 ^ 2) (fun _ => rfl)]
    exact Finset.sum_coe_sort I (fun i => z i ^ 2)
  have hzJ_eq : (∑ i : Fin n, zJ i ^ 2) = ∑ k : Fin (n - r), z (sV k) ^ 2 := by
    have h1 : (∑ i : Fin n, zJ i ^ 2) = ∑ i ∈ J, z i ^ 2 := by
      have hite : ∀ i : Fin n, zJ i ^ 2 = if i ∈ J then z i ^ 2 else 0 := by
        intro i
        dsimp only [zJ]
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.sum_image (fun a _ b _ h => hsVinj h)]
  have hVz : ∀ m : Fin (n - r), ∑ i : Fin n, V i m * z i = 0 := by
    intro m
    calc
      (∑ i : Fin n, V i m * z i) = ∑ i : Fin n, ∑ j : Fin r, (U i j * V i m) * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [z]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin r, (∑ i : Fin n, U i j * V i m) * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjm := congrFun (congrFun hUV j) m
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hjm
        rw [hjm, zero_mul]
  have hVzJ_neg : ∀ m : Fin (n - r),
      (∑ k : Fin (n - r), V (sV k) m * z (sV k)) = -(∑ i : Fin n, V i m * zI i) := by
    intro m
    have hsumJ : (∑ k : Fin (n - r), V (sV k) m * z (sV k)) = ∑ i : Fin n, V i m * zJ i := by
      have h1 : (∑ i : Fin n, V i m * zJ i) = ∑ i ∈ J, V i m * z i := by
        have hite : ∀ i : Fin n, V i m * zJ i = if i ∈ J then V i m * z i else 0 := by
          intro i
          dsimp only [zJ]
          split_ifs <;> simp
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Finset.sum_image (fun a _ b _ h => hsVinj h)]
    rw [hsumJ]
    have hadd : (∑ i : Fin n, V i m * zI i) + (∑ i : Fin n, V i m * zJ i) = 0 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, V i m * zI i + V i m * zJ i = V i m * z i := fun i => by
        rw [hpart i]; ring
      simp_rw [h1]
      exact hVz m
    linarith
  have hT := transpose_good_bound (Nat.cast_nonneg n)
    (fun k m => V (sV k) m) hsVgood (fun k => z (sV k))
  have hJle : (∑ i : Fin n, zJ i ^ 2) ≤ (n : ℝ) * ∑ m : Fin (n - r), (∑ i, V i m * zI i) ^ 2 := by
    rw [hzJ_eq]
    have hsq : (∑ m : Fin (n - r), (∑ k : Fin (n - r), V (sV k) m * z (sV k)) ^ 2) =
        ∑ m : Fin (n - r), (∑ i : Fin n, V i m * zI i) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hVzJ_neg m, neg_sq]
    rw [← hsq]
    exact hT
  have hp := hparseval zI
  have hdotx : (∑ j : Fin r, x j * (∑ i : Fin n, U i j * zI i)) = ∑ i : Fin n, zI i ^ 2 := by
    calc
      (∑ j : Fin r, x j * (∑ i : Fin n, U i j * zI i))
          = ∑ j : Fin r, ∑ i : Fin n, (U i j * x j) * zI i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, z i * zI i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin n, zI i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [zI]
            split_ifs <;> ring
  have hcs := cauchy_schwarz_fin x (fun j => ∑ i, U i j * zI i)
  rw [hdotx] at hcs
  set X : ℝ := ∑ j : Fin r, x j ^ 2
  set A : ℝ := ∑ i : Fin n, zI i ^ 2
  set B : ℝ := ∑ i : Fin n, zJ i ^ 2
  set U2 : ℝ := ∑ j : Fin r, (∑ i, U i j * zI i) ^ 2
  set V2 : ℝ := ∑ m : Fin (n - r), (∑ i, V i m * zI i) ^ 2
  have hXAB : X = A + B := by linarith [hz_norm, hnorm_split]
  have hUV2 : U2 + V2 = A := hp
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [← hzI_eq]
  change X ≤ (n : ℝ) * A
  by_cases hB0 : B = 0
  · nlinarith
  · have hBpos : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
    have hmul : X * B ≤ (n : ℝ) * (X * V2) := by
      have : B ≤ (n : ℝ) * V2 := hJle
      nlinarith
    have hXV2 : X * V2 ≤ A * B := by
      nlinarith [hcs, hXAB, hUV2]
    nlinarith

theorem BR.solution : Boundless.Problems.Curated.GTZSubmatrixInverse.Settled := by
  intro n r h1 h2 hreg
  rcases hreg with hr2 | hnr2
  · rcases eq_or_lt_of_le hr2 with rfl | hlt
    · exact holdsAt_rank_two h2
    · have hr1 : r = 1 := by omega
      subst hr1
      exact holdsAt_rank_one h2
  · apply holdsAt_compl h1 h2
    have hsub1 : 1 ≤ n - r := by omega
    have hsub2 : n - r ≤ 2 := by omega
    have hsublt : n - r < n := by omega
    rcases eq_or_lt_of_le hsub2 with h2eq | hlt
    · rw [h2eq]
      exact holdsAt_rank_two (by omega)
    · have h1eq : n - r = 1 := by omega
      rw [h1eq]
      exact holdsAt_rank_one (by omega)
