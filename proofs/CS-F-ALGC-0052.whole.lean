import Boundless.Problems.Curated.IsThereAnExplicitRungeKuttaMethodThatIsC
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module

noncomputable section

namespace ExplicitRKEnergyStableProof

open Boundless.Problems.Curated.ExplicitRKEnergyStableNonautonomous

/-- Explicit 3-stage confluent Runge-Kutta tableau with `c = (0, 1, 1)`, `b = (0, 1/2, 1/2)`,
    and `A = [[0, 0, 0], [1, 0, 0], [-1, 2, 0]]`. -/
def rk3 : ExplicitRKTableau 3 where
  A i j :=
    match i.val, j.val with
    | 1, 0 => 1
    | 2, 0 => -1
    | 2, 1 => 2
    | _, _ => 0
  b i :=
    match i.val with
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 0
  c i :=
    match i.val with
    | 0 => 0
    | _ => 1
  strictly_lower := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  row_sum := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_three]
    norm_num
  consistent := by
    simp [Fin.sum_univ_three]
    norm_num

/-- Closed-form expression for one step of `rk3` on `u' = L(t) u`. -/
lemma rkStep_rk3 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → H →L[ℝ] H) (h : ℝ) (u0 : H) :
    rkStep rk3 L h u0 =
      u0 + h • L h u0 + (h ^ 2) • L h (L h u0) + (h ^ 3) • L h (L h (L 0 u0)) := by
  have h1 : rkStagesAux rk3 (fun t => (L t).toLinearMap) h u0 3 1 = u0 + h • L 0 u0 := by
    simp [rkStagesAux, rk3, Fin.sum_univ_three]
  have h2 : rkStagesAux rk3 (fun t => (L t).toLinearMap) h u0 3 2 =
      u0 + h • (-(L 0 u0) + (2 : ℝ) • L h (u0 + h • L 0 u0)) := by
    simp [rkStagesAux, rk3, Fin.sum_univ_three]
  dsimp only [rkStep]
  rw [Fin.sum_univ_three, h1, h2]
  simp only [rk3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_smul,
    zero_add, map_add, map_smul, map_neg]
  module

/-- For any bounded semibounded operator `T` with `‖T‖ ≤ M` (`M > 0`), its symmetric part
    `S = (1/2) (T + T*)` satisfies `‖S u‖^2 ≤ M * (-⟨u, T u⟩)`. -/
lemma symPart_norm_sq_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hSemi : ∀ x : H, inner ℝ x (T x) ≤ 0)
    {M : ℝ} (hMpos : 0 < M) (hTM : ‖T‖ ≤ M) (u : H) :
    ‖((1 / 2 : ℝ) • (T + T.adjoint)) u‖ ^ 2 ≤ M * (-inner ℝ u (T u)) := by
  set S : H →L[ℝ] H := (1 / 2 : ℝ) • (T + T.adjoint)
  have hS_sym : ∀ x y : H, inner ℝ x (S y) = inner ℝ (S x) y := by
    intro x y
    simp only [S, smul_apply, add_apply,
      inner_smul_right, inner_smul_left, inner_add_right, inner_add_left,
      RCLike.conj_to_real]
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hS_semi : ∀ x : H, inner ℝ x (S x) = inner ℝ x (T x) := by
    intro x
    simp only [S, smul_apply, add_apply,
      inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (T x) x]
    ring
  have hS_norm : ‖S‖ ≤ M := by
    have hadj : ‖T.adjoint‖ = ‖T‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T
    calc ‖S‖ = ‖(1 / 2 : ℝ)‖ * ‖T + T.adjoint‖ := norm_smul _ _
      _ ≤ (1 / 2 : ℝ) * (‖T‖ + ‖T.adjoint‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖T‖ := by rw [hadj]; ring
      _ ≤ M := hTM
  have hquad : inner ℝ (M • u + S u) (S (M • u + S u)) ≤ 0 := by
    rw [hS_semi]
    exact hSemi _
  have hexp : inner ℝ (M • u + S u) (S (M • u + S u)) =
      M ^ 2 * inner ℝ u (T u) + 2 * M * ‖S u‖ ^ 2 + inner ℝ (S u) (S (S u)) := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [RCLike.conj_to_real]
    rw [hS_semi u, hS_sym u (S u), real_inner_self_eq_norm_sq]
    ring
  have hcs : -(M * ‖S u‖ ^ 2) ≤ inner ℝ (S u) (S (S u)) := by
    have h1 : |inner ℝ (S u) (S (S u))| ≤ ‖S u‖ * ‖S (S u)‖ := abs_real_inner_le_norm _ _
    have h2 : ‖S (S u)‖ ≤ M * ‖S u‖ :=
      le_trans (ContinuousLinearMap.le_opNorm S (S u))
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))
    have h3 : ‖S u‖ * ‖S (S u)‖ ≤ M * ‖S u‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (S u))
      nlinarith [sq (‖S u‖)]
    have h4 : -(‖S u‖ * ‖S (S u)‖) ≤ inner ℝ (S u) (S (S u)) := (abs_le.mp h1).1
    linarith
  nlinarith

/-- Case 1: when `L 0 u0 = 0`, `rk3` reduces to `u0 + h L(h) u0 + h^2 L(h)^2 u0` and is energy
    stable for all `0 < h ≤ 1 / (6 M)`. -/
lemma rk3_case_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : ℝ → H →L[ℝ] H) (hSemi : IsSemibounded L) {M : ℝ} (hMpos : 0 < M)
    (hBound : ∀ t, ‖L t‖ ≤ M) (u0 : H) (h0 : L 0 u0 = 0) :
    ∃ dtMax : ℝ, 0 < dtMax ∧
      ∀ h : ℝ, 0 < h → h ≤ dtMax → ‖rkStep rk3 L h u0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
  refine ⟨1 / (6 * M), by positivity, ?_⟩
  intro h hhpos hhle
  have hstep : rkStep rk3 L h u0 = u0 + (h • L h u0 + (h ^ 2) • L h (L h u0)) := by
    rw [rkStep_rk3, h0, map_zero, map_zero, smul_zero, add_zero, add_assoc]
  rw [hstep]
  set T : H →L[ℝ] H := L h
  set S : H →L[ℝ] H := (1 / 2 : ℝ) • (T + T.adjoint)
  set K : H →L[ℝ] H := (1 / 2 : ℝ) • (T - T.adjoint)
  set s1 : H := S u0
  set k1 : H := K u0
  have hTu : T u0 = s1 + k1 := by
    simp only [s1, k1, S, K, smul_apply, add_apply, sub_apply]
    module
  have hTadj : T.adjoint u0 = s1 - k1 := by
    simp only [s1, k1, S, K, smul_apply, add_apply, sub_apply]
    module
  have hexp : ‖u0 + (h • T u0 + (h ^ 2) • T (T u0))‖ ^ 2 - ‖u0‖ ^ 2 =
      2 * h * inner ℝ u0 (T u0) +
      h ^ 2 * (‖T u0‖ ^ 2 + 2 * inner ℝ u0 (T (T u0))) +
      2 * h ^ 3 * inner ℝ (T u0) (T (T u0)) +
      h ^ 4 * ‖T (T u0)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_of_nonneg hhpos.le,
      Real.norm_of_nonneg (sq_nonneg h)]
    simp only [RCLike.conj_to_real]
    ring
  have hs1_bound : ‖s1‖ ^ 2 ≤ M * (-inner ℝ u0 (T u0)) :=
    symPart_norm_sq_le T (hSemi h) hMpos (hBound h) u0
  have hTsemi : inner ℝ (T u0) (T (T u0)) ≤ 0 := hSemi h (T u0)
  have hquad_id : ‖T u0‖ ^ 2 + 2 * inner ℝ u0 (T (T u0)) =
      3 * ‖s1‖ ^ 2 + 2 * inner ℝ s1 k1 - ‖k1‖ ^ 2 := by
    have h1 : ‖T u0‖ ^ 2 = ‖s1‖ ^ 2 + 2 * inner ℝ s1 k1 + ‖k1‖ ^ 2 := by
      rw [hTu, norm_add_sq_real]
    have h2 : inner ℝ u0 (T (T u0)) = ‖s1‖ ^ 2 - ‖k1‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hTadj, hTu,
        inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm k1 s1]
      ring
    linarith
  have hcs_sk : 2 * inner ℝ s1 k1 ≤ 2 * ‖s1‖ ^ 2 + (1 / 2 : ℝ) * ‖k1‖ ^ 2 := by
    have h1 : inner ℝ s1 k1 ≤ ‖s1‖ * ‖k1‖ := real_inner_le_norm s1 k1
    nlinarith [sq_nonneg (2 * ‖s1‖ - ‖k1‖)]
  have hT2_norm : ‖T (T u0)‖ ^ 2 ≤ 2 * M ^ 2 * (‖s1‖ ^ 2 + ‖k1‖ ^ 2) := by
    have h1 : ‖T (T u0)‖ ≤ M * ‖T u0‖ :=
      le_trans (ContinuousLinearMap.le_opNorm T (T u0))
        (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
    have h2 : ‖T (T u0)‖ ^ 2 ≤ M ^ 2 * ‖T u0‖ ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) h1
      nlinarith
    have h3 : ‖T u0‖ ^ 2 ≤ 2 * (‖s1‖ ^ 2 + ‖k1‖ ^ 2) := by
      rw [hTu, norm_add_sq_real]
      have h4 : inner ℝ s1 k1 ≤ ‖s1‖ * ‖k1‖ := real_inner_le_norm s1 k1
      nlinarith [sq_nonneg (‖s1‖ - ‖k1‖)]
    nlinarith [sq_nonneg M]
  have hMh : M * h ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left hhle hMpos.le
    have hEq : M * (1 / (6 * M)) = 1 / 6 := by field_simp
    linarith
  have hMh_nonneg : 0 ≤ M * h := by positivity
  have hMh_sq : (M * h) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith
  have hMh_cube : (M * h) ^ 3 ≤ (1 / 6 : ℝ) ^ 3 := by
    have : (M * h) ^ 3 = (M * h) ^ 2 * (M * h) := by ring
    nlinarith
  have hcoeff_s :
      2 * h * inner ℝ u0 (T u0) + 5 * h ^ 2 * ‖s1‖ ^ 2 + 2 * M ^ 2 * h ^ 4 * ‖s1‖ ^ 2 ≤ 0 := by
    have hterm1 : 2 * h * inner ℝ u0 (T u0) ≤ -(2 * h / M) * ‖s1‖ ^ 2 := by
      have : M * (2 * h * inner ℝ u0 (T u0)) ≤ M * (-(2 * h / M) * ‖s1‖ ^ 2) := by
        have hMne : M ≠ 0 := hMpos.ne'
        have hsimp : M * (-(2 * h / M) * ‖s1‖ ^ 2) = -(2 * h * ‖s1‖ ^ 2) := by field_simp
        rw [hsimp]
        nlinarith
      exact le_of_mul_le_mul_left this hMpos
    have hfac : -(2 * h / M) + 5 * h ^ 2 + 2 * M ^ 2 * h ^ 4 ≤ 0 := by
      have hMne : M ≠ 0 := hMpos.ne'
      have hmul : M * (-(2 * h / M) + 5 * h ^ 2 + 2 * M ^ 2 * h ^ 4) =
          h * (-2 + 5 * (M * h) + 2 * (M * h) ^ 3) := by field_simp
      have hneg : h * (-2 + 5 * (M * h) + 2 * (M * h) ^ 3) ≤ 0 := by
        have : -2 + 5 * (M * h) + 2 * (M * h) ^ 3 ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hhpos.le this
      have : M * (-(2 * h / M) + 5 * h ^ 2 + 2 * M ^ 2 * h ^ 4) ≤ M * 0 := by linarith
      exact le_of_mul_le_mul_left this hMpos
    have hmul_s := mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖s1‖)
    linarith
  have hcoeff_k : (-(1 / 2 : ℝ) * h ^ 2 + 2 * M ^ 2 * h ^ 4) * ‖k1‖ ^ 2 ≤ 0 := by
    have hfac : -(1 / 2 : ℝ) * h ^ 2 + 2 * M ^ 2 * h ^ 4 ≤ 0 := by
      have hrew : -(1 / 2 : ℝ) * h ^ 2 + 2 * M ^ 2 * h ^ 4 =
          h ^ 2 * (-(1 / 2 : ℝ) + 2 * (M * h) ^ 2) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg ‖k1‖)
  have hterm3 : 2 * h ^ 3 * inner ℝ (T u0) (T (T u0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hTsemi
  have hterm4 : h ^ 4 * ‖T (T u0)‖ ^ 2 ≤ 2 * M ^ 2 * h ^ 4 * (‖s1‖ ^ 2 + ‖k1‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hT2_norm (pow_nonneg hhpos.le 4)
    linarith
  have hterm2 : h ^ 2 * (‖T u0‖ ^ 2 + 2 * inner ℝ u0 (T (T u0))) ≤
      5 * h ^ 2 * ‖s1‖ ^ 2 - (1 / 2 : ℝ) * h ^ 2 * ‖k1‖ ^ 2 := by
    rw [hquad_id]
    have := mul_le_mul_of_nonneg_left hcs_sk (sq_nonneg h)
    linarith
  linarith

/-- Case 2: when `⟨u0, L 0 u0⟩ < 0`, the linear negative drift `-2 h |⟨u0, L 0 u0⟩|` dominates
    all `O(h^2)` terms for small `h`. -/
lemma rk3_case_neg {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : ℝ → H →L[ℝ] H) {M K : ℝ} (hMnonneg : 0 ≤ M) (hKnonneg : 0 ≤ K)
    (hBound : ∀ t, ‖L t‖ ≤ M) (hLip : ∀ t₁ t₂, ‖L t₁ - L t₂‖ ≤ K * |t₁ - t₂|)
    (u0 : H) (hneg : inner ℝ u0 (L 0 u0) < 0) :
    ∃ dtMax : ℝ, 0 < dtMax ∧
      ∀ h : ℝ, 0 < h → h ≤ dtMax → ‖rkStep rk3 L h u0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
  set d : ℝ := -inner ℝ u0 (L 0 u0)
  have hdpos : 0 < d := by linarith
  set C : ℝ := (K + M ^ 2 + M ^ 3) * ‖u0‖
  have hCnonneg : 0 ≤ C := by positivity
  set D : ℝ := 2 * C * ‖u0‖ + (M * ‖u0‖ + C) ^ 2 + 1
  have hDpos : 0 < D := by positivity
  refine ⟨min 1 (2 * d / D), lt_min zero_lt_one (div_pos (by linarith) hDpos), ?_⟩
  intro h hhpos hhle
  have hh1 : h ≤ 1 := le_trans hhle (min_le_left _ _)
  have hh2 : h ≤ 2 * d / D := le_trans hhle (min_le_right _ _)
  set e : H := h • (L h - L 0) u0 + (h ^ 2) • L h (L h u0) + (h ^ 3) • L h (L h (L 0 u0))
  have hstep : rkStep rk3 L h u0 = u0 + (h • L 0 u0 + e) := by
    rw [rkStep_rk3]
    simp only [e, sub_apply]
    module
  have he_norm : ‖e‖ ≤ h ^ 2 * C := by
    have hdiff : ‖(L h - L 0) u0‖ ≤ K * h * ‖u0‖ := by
      have h1 : ‖L h - L 0‖ ≤ K * |h - 0| := hLip h 0
      rw [sub_zero, abs_of_pos hhpos] at h1
      exact le_trans (ContinuousLinearMap.le_opNorm _ u0)
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hL2 : ‖L h (L h u0)‖ ≤ M ^ 2 * ‖u0‖ := by
      have h1 : ‖L h u0‖ ≤ M * ‖u0‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
      have h2 : ‖L h (L h u0)‖ ≤ M * ‖L h u0‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
      nlinarith
    have hL3 : ‖L h (L h (L 0 u0))‖ ≤ M ^ 3 * ‖u0‖ := by
      have h1 : ‖L 0 u0‖ ≤ M * ‖u0‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound 0) (norm_nonneg _))
      have h2 : ‖L h (L 0 u0)‖ ≤ M * ‖L 0 u0‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
      have h3 : ‖L h (L h (L 0 u0))‖ ≤ M * ‖L h (L 0 u0)‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
      nlinarith [sq_nonneg M]
    have htri : ‖e‖ ≤ ‖h • (L h - L 0) u0‖ + ‖(h ^ 2) • L h (L h u0)‖ +
        ‖(h ^ 3) • L h (L h (L 0 u0))‖ := by
      calc ‖e‖ ≤ ‖h • (L h - L 0) u0 + (h ^ 2) • L h (L h u0)‖ + ‖(h ^ 3) • L h (L h (L 0 u0))‖ :=
            norm_add_le _ _
        _ ≤ ‖h • (L h - L 0) u0‖ + ‖(h ^ 2) • L h (L h u0)‖ + ‖(h ^ 3) • L h (L h (L 0 u0))‖ := by
            linarith [norm_add_le (h • (L h - L 0) u0) ((h ^ 2) • L h (L h u0))]
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hhpos.le,
      Real.norm_of_nonneg (sq_nonneg h), Real.norm_of_nonneg (pow_nonneg hhpos.le 3)] at htri
    have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith
    have hterm3 : h ^ 3 * ‖L h (L h (L 0 u0))‖ ≤ h ^ 2 * (M ^ 3 * ‖u0‖) := by
      have : h ^ 3 * ‖L h (L h (L 0 u0))‖ ≤ h ^ 3 * (M ^ 3 * ‖u0‖) :=
        mul_le_mul_of_nonneg_left hL3 (pow_nonneg hhpos.le 3)
      have : h ^ 3 * (M ^ 3 * ‖u0‖) ≤ h ^ 2 * (M ^ 3 * ‖u0‖) :=
        mul_le_mul_of_nonneg_right hh3 (by positivity)
      linarith
    have hterm1 : h * ‖(L h - L 0) u0‖ ≤ h ^ 2 * (K * ‖u0‖) := by
      have := mul_le_mul_of_nonneg_left hdiff hhpos.le
      linarith
    have hterm2 : h ^ 2 * ‖L h (L h u0)‖ ≤ h ^ 2 * (M ^ 2 * ‖u0‖) :=
      mul_le_mul_of_nonneg_left hL2 (sq_nonneg h)
    calc ‖e‖ ≤ h ^ 2 * (K * ‖u0‖) + h ^ 2 * (M ^ 2 * ‖u0‖) + h ^ 2 * (M ^ 3 * ‖u0‖) := by linarith
      _ = h ^ 2 * C := by simp only [C]; ring
  have hw_norm : ‖h • L 0 u0 + e‖ ≤ h * (M * ‖u0‖ + C) := by
    have h1 : ‖h • L 0 u0‖ ≤ h * (M * ‖u0‖) := by
      rw [norm_smul, Real.norm_of_nonneg hhpos.le]
      exact mul_le_mul_of_nonneg_left
        (le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (hBound 0) (norm_nonneg _))) hhpos.le
    have h2 : h ^ 2 * C ≤ h * C :=
      mul_le_mul_of_nonneg_right (by nlinarith) hCnonneg
    linarith [norm_add_le (h • L 0 u0) e]
  rw [hstep, norm_add_sq_real, inner_add_right, inner_smul_right]
  have he_in : inner ℝ u0 e ≤ ‖u0‖ * (h ^ 2 * C) :=
    le_trans (real_inner_le_norm u0 e) (mul_le_mul_of_nonneg_left he_norm (norm_nonneg _))
  have hw_sq : ‖h • L 0 u0 + e‖ ^ 2 ≤ h ^ 2 * (M * ‖u0‖ + C) ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hw_norm
    nlinarith
  have hDmul : h * D ≤ 2 * d := (le_div_iff₀ hDpos).mp hh2
  have hsub : 2 * (‖u0‖ * (h ^ 2 * C)) + h ^ 2 * (M * ‖u0‖ + C) ^ 2 ≤ h ^ 2 * D := by
    have hrew : 2 * (‖u0‖ * (h ^ 2 * C)) + h ^ 2 * (M * ‖u0‖ + C) ^ 2 = h ^ 2 * (D - 1) := by
      simp only [D]; ring
    rw [hrew]
    nlinarith [sq_nonneg h]
  have hfinal : 2 * h * (-d) + h ^ 2 * D ≤ 0 := by
    have hrew : 2 * h * (-d) + h ^ 2 * D = h * (h * D - 2 * d) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hhpos.le (by linarith)
  linarith

/-- Case 3: when `⟨u0, L 0 u0⟩ = 0` and `L 0 u0 ≠ 0`, `L 0` acts skew-symmetrically on `u0`, so
    `‖L 0 u0‖^2 + 2 ⟨u0, L 0^2 u0⟩ = -‖L 0 u0‖^2 < 0`, which dominates all `O(h^3)` terms. -/
lemma rk3_case_skew {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : ℝ → H →L[ℝ] H) (hSemi : IsSemibounded L) {M K : ℝ} (hMpos : 0 < M) (hKnonneg : 0 ≤ K)
    (hBound : ∀ t, ‖L t‖ ≤ M) (hLip : ∀ t₁ t₂, ‖L t₁ - L t₂‖ ≤ K * |t₁ - t₂|)
    (u0 : H) (hzero : inner ℝ u0 (L 0 u0) = 0) (hne : L 0 u0 ≠ 0) :
    ∃ dtMax : ℝ, 0 < dtMax ∧
      ∀ h : ℝ, 0 < h → h ≤ dtMax → ‖rkStep rk3 L h u0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
  have hS0 : ((1 / 2 : ℝ) • (L 0 + (L 0).adjoint)) u0 = 0 := by
    have hle := symPart_norm_sq_le (L 0) (hSemi 0) hMpos (hBound 0) u0
    rw [hzero] at hle
    have hsq : ‖((1 / 2 : ℝ) • (L 0 + (L 0).adjoint)) u0‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hAdj0 : (L 0).adjoint u0 = -L 0 u0 := by
    simp only [smul_apply, add_apply] at hS0
    have hsum : L 0 u0 + (L 0).adjoint u0 = 0 := by
      have := congrArg (fun x : H => (2 : ℝ) • x) hS0
      simp only [smul_zero] at this
      rw [smul_smul] at this
      norm_num at this
      exact this
    exact eq_neg_of_add_eq_zero_right hsum
  have hlead_val : ‖L 0 u0‖ ^ 2 + 2 * inner ℝ u0 (L 0 (L 0 u0)) = -‖L 0 u0‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj0, inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  set c0 : ℝ := ‖L 0 u0‖ ^ 2
  have hc0pos : 0 < c0 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  set U : ℝ := ‖u0‖
  have hUnonneg : 0 ≤ U := norm_nonneg u0
  set D : ℝ := 6 * M * K * U ^ 2 + (4 * M ^ 3 + 3 * M ^ 4 + 2 * M ^ 5 + M ^ 6) * U ^ 2 + 1
  have hDpos : 0 < D := by positivity
  refine ⟨min 1 (c0 / D), lt_min zero_lt_one (div_pos hc0pos hDpos), ?_⟩
  intro h hhpos hhle
  have hh1 : h ≤ 1 := le_trans hhle (min_le_left _ _)
  have hh2 : h ≤ c0 / D := le_trans hhle (min_le_right _ _)
  set v1 : H := L h u0
  set v2 : H := L h (L h u0)
  set v3 : H := L h (L h (L 0 u0))
  have hstep : rkStep rk3 L h u0 = u0 + (h • v1 + ((h ^ 2) • v2 + (h ^ 3) • v3)) := by
    rw [rkStep_rk3]; abel
  have hexp : ‖rkStep rk3 L h u0‖ ^ 2 - ‖u0‖ ^ 2 =
      2 * h * inner ℝ u0 v1 +
      h ^ 2 * (‖v1‖ ^ 2 + 2 * inner ℝ u0 v2) +
      h ^ 3 * (2 * inner ℝ u0 v3 + 2 * inner ℝ v1 v2) +
      h ^ 4 * (‖v2‖ ^ 2 + 2 * inner ℝ v1 v3) +
      h ^ 5 * (2 * inner ℝ v2 v3) +
      h ^ 6 * ‖v3‖ ^ 2 := by
    rw [hstep, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
    simp only [inner_add_right, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real, norm_smul, Real.norm_of_nonneg hhpos.le,
      Real.norm_of_nonneg (sq_nonneg h), Real.norm_of_nonneg (pow_nonneg hhpos.le 3)]
    ring
  have hv1_norm : ‖v1‖ ≤ M * U :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hBound h) hUnonneg)
  have hv0_norm : ‖L 0 u0‖ ≤ M * U :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (hBound 0) hUnonneg)
  have hv2_norm : ‖v2‖ ≤ M ^ 2 * U := by
    have h1 : ‖v2‖ ≤ M * ‖v1‖ :=
      le_trans (ContinuousLinearMap.le_opNorm (L h) v1)
        (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
    have h2 : M * ‖v1‖ ≤ M * (M * U) := mul_le_mul_of_nonneg_left hv1_norm hMpos.le
    calc ‖v2‖ ≤ M * (M * U) := le_trans h1 h2
      _ = M ^ 2 * U := by ring
  have hv3_norm : ‖v3‖ ≤ M ^ 3 * U := by
    have h1 : ‖L h (L 0 u0)‖ ≤ M ^ 2 * U := by
      have ha : ‖L h (L 0 u0)‖ ≤ M * ‖L 0 u0‖ :=
        le_trans (ContinuousLinearMap.le_opNorm (L h) (L 0 u0))
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
      have hb : M * ‖L 0 u0‖ ≤ M * (M * U) := mul_le_mul_of_nonneg_left hv0_norm hMpos.le
      calc ‖L h (L 0 u0)‖ ≤ M * (M * U) := le_trans ha hb
        _ = M ^ 2 * U := by ring
    have h2 : ‖v3‖ ≤ M * ‖L h (L 0 u0)‖ :=
      le_trans (ContinuousLinearMap.le_opNorm (L h) _)
        (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
    have h3 : M * ‖L h (L 0 u0)‖ ≤ M * (M ^ 2 * U) := mul_le_mul_of_nonneg_left h1 hMpos.le
    calc ‖v3‖ ≤ M * (M ^ 2 * U) := le_trans h2 h3
      _ = M ^ 3 * U := by ring
  have hLip_h : ‖L h - L 0‖ ≤ K * h := by
    have := hLip h 0
    rwa [sub_zero, abs_of_pos hhpos] at this
  have hdiff_v1 : ‖v1 - L 0 u0‖ ≤ K * h * U := by
    have : v1 - L 0 u0 = (L h - L 0) u0 := rfl
    rw [this]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right hLip_h hUnonneg)
  have hnorm_sq_diff : ‖v1‖ ^ 2 - ‖L 0 u0‖ ^ 2 ≤ 2 * M * K * U ^ 2 * h := by
    have h1 : ‖v1‖ - ‖L 0 u0‖ ≤ ‖v1 - L 0 u0‖ := norm_sub_norm_le _ _
    have h2 : ‖v1‖ + ‖L 0 u0‖ ≤ 2 * M * U := by linarith only [hv1_norm, hv0_norm]
    have hpos_sum : 0 ≤ ‖v1‖ + ‖L 0 u0‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h12 : (‖v1‖ - ‖L 0 u0‖) * (‖v1‖ + ‖L 0 u0‖) ≤ ‖v1 - L 0 u0‖ * (‖v1‖ + ‖L 0 u0‖) :=
      mul_le_mul_of_nonneg_right h1 hpos_sum
    have h23 : ‖v1 - L 0 u0‖ * (‖v1‖ + ‖L 0 u0‖) ≤ (K * h * U) * (2 * M * U) :=
      mul_le_mul hdiff_v1 h2 hpos_sum (by positivity)
    have hrew1 : ‖v1‖ ^ 2 - ‖L 0 u0‖ ^ 2 = (‖v1‖ - ‖L 0 u0‖) * (‖v1‖ + ‖L 0 u0‖) := by ring
    have hrew2 : (K * h * U) * (2 * M * U) = 2 * M * K * U ^ 2 * h := by ring
    linarith only [h12, h23, hrew1, hrew2]
  have hinner_diff : inner ℝ u0 v2 - inner ℝ u0 (L 0 (L 0 u0)) ≤ 2 * M * K * U ^ 2 * h := by
    have hsplit : v2 - L 0 (L 0 u0) = L h (v1 - L 0 u0) + (L h - L 0) (L 0 u0) := by
      simp only [v2, v1, map_sub, sub_apply]
      abel
    have hnorm_split : ‖v2 - L 0 (L 0 u0)‖ ≤ 2 * M * K * U * h := by
      have hA : ‖L h (v1 - L 0 u0)‖ ≤ M * (K * h * U) := by
        have ha := le_trans (ContinuousLinearMap.le_opNorm (L h) (v1 - L 0 u0))
          (mul_le_mul_of_nonneg_right (hBound h) (norm_nonneg _))
        exact le_trans ha (mul_le_mul_of_nonneg_left hdiff_v1 hMpos.le)
      have hB : ‖(L h - L 0) (L 0 u0)‖ ≤ (K * h) * (M * U) := by
        have ha := le_trans (ContinuousLinearMap.le_opNorm (L h - L 0) (L 0 u0))
          (mul_le_mul_of_nonneg_right hLip_h (norm_nonneg _))
        exact le_trans ha (mul_le_mul_of_nonneg_left hv0_norm (mul_nonneg hKnonneg hhpos.le))
      rw [hsplit]
      have htr := norm_add_le (L h (v1 - L 0 u0)) ((L h - L 0) (L 0 u0))
      have hrew : M * (K * h * U) + K * h * (M * U) = 2 * M * K * U * h := by ring
      linarith only [htr, hA, hB, hrew]
    rw [← inner_sub_right]
    have hcs := le_trans (real_inner_le_norm u0 (v2 - L 0 (L 0 u0)))
      (mul_le_mul_of_nonneg_left hnorm_split hUnonneg)
    have hrew : U * (2 * M * K * U * h) = 2 * M * K * U ^ 2 * h := by ring
    linarith only [hcs, hrew]
  have hlead_h : ‖v1‖ ^ 2 + 2 * inner ℝ u0 v2 ≤ -c0 + 6 * M * K * U ^ 2 * h := by
    linarith only [hlead_val, hnorm_sq_diff, hinner_diff]
  have hb3a : inner ℝ u0 v3 ≤ M ^ 3 * U ^ 2 := by
    have hcs := le_trans (real_inner_le_norm u0 v3) (mul_le_mul_of_nonneg_left hv3_norm hUnonneg)
    have hrew : U * (M ^ 3 * U) = M ^ 3 * U ^ 2 := by ring
    linarith only [hcs, hrew]
  have hb3b : inner ℝ v1 v2 ≤ M ^ 3 * U ^ 2 := by
    have hcs := le_trans (real_inner_le_norm v1 v2)
      (mul_le_mul hv1_norm hv2_norm (norm_nonneg _) (by positivity))
    have hrew : (M * U) * (M ^ 2 * U) = M ^ 3 * U ^ 2 := by ring
    linarith only [hcs, hrew]
  have hb4a : ‖v2‖ ^ 2 ≤ M ^ 4 * U ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) hv2_norm
    have hrew1 : ‖v2‖ * ‖v2‖ = ‖v2‖ ^ 2 := by ring
    have hrew2 : (M ^ 2 * U) * (M ^ 2 * U) = M ^ 4 * U ^ 2 := by ring
    linarith only [hsq, hrew1, hrew2]
  have hb4b : inner ℝ v1 v3 ≤ M ^ 4 * U ^ 2 := by
    have hcs := le_trans (real_inner_le_norm v1 v3)
      (mul_le_mul hv1_norm hv3_norm (norm_nonneg _) (by positivity))
    have hrew : (M * U) * (M ^ 3 * U) = M ^ 4 * U ^ 2 := by ring
    linarith only [hcs, hrew]
  have hb5 : inner ℝ v2 v3 ≤ M ^ 5 * U ^ 2 := by
    have hcs := le_trans (real_inner_le_norm v2 v3)
      (mul_le_mul hv2_norm hv3_norm (norm_nonneg _) (by positivity))
    have hrew : (M ^ 2 * U) * (M ^ 3 * U) = M ^ 5 * U ^ 2 := by ring
    linarith only [hcs, hrew]
  have hb6 : ‖v3‖ ^ 2 ≤ M ^ 6 * U ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) hv3_norm
    have hrew1 : ‖v3‖ * ‖v3‖ = ‖v3‖ ^ 2 := by ring
    have hrew2 : (M ^ 3 * U) * (M ^ 3 * U) = M ^ 6 * U ^ 2 := by ring
    linarith only [hsq, hrew1, hrew2]
  have hh3_4 : h ^ 4 ≤ h ^ 3 := by
    have : h ^ 4 = h ^ 3 * h := by ring
    rw [this]; exact mul_le_of_le_one_right (pow_nonneg hhpos.le 3) hh1
  have hh3_5 : h ^ 5 ≤ h ^ 3 := by
    have : h ^ 5 = h ^ 4 * h := by ring
    rw [this]; exact le_trans (mul_le_of_le_one_right (pow_nonneg hhpos.le 4) hh1) hh3_4
  have hh3_6 : h ^ 6 ≤ h ^ 3 := by
    have : h ^ 6 = h ^ 5 * h := by ring
    rw [this]; exact le_trans (mul_le_of_le_one_right (pow_nonneg hhpos.le 5) hh1) hh3_5
  have hterm1 : 2 * h * inner ℝ u0 v1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (hSemi h u0)
  have hterm2 : h ^ 2 * (‖v1‖ ^ 2 + 2 * inner ℝ u0 v2) ≤ h ^ 2 * (-c0 + 6 * M * K * U ^ 2 * h) :=
    mul_le_mul_of_nonneg_left hlead_h (sq_nonneg h)
  have hterm3 : h ^ 3 * (2 * inner ℝ u0 v3 + 2 * inner ℝ v1 v2) ≤ h ^ 3 * (4 * M ^ 3 * U ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hb3a, hb3b]) (pow_nonneg hhpos.le 3)
  have hterm4 : h ^ 4 * (‖v2‖ ^ 2 + 2 * inner ℝ v1 v3) ≤ h ^ 3 * (3 * M ^ 4 * U ^ 2) := by
    have h1 : h ^ 4 * (‖v2‖ ^ 2 + 2 * inner ℝ v1 v3) ≤ h ^ 4 * (3 * M ^ 4 * U ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb4a, hb4b]) (pow_nonneg hhpos.le 4)
    have h2 : h ^ 4 * (3 * M ^ 4 * U ^ 2) ≤ h ^ 3 * (3 * M ^ 4 * U ^ 2) :=
      mul_le_mul_of_nonneg_right hh3_4 (by positivity)
    exact le_trans h1 h2
  have hterm5 : h ^ 5 * (2 * inner ℝ v2 v3) ≤ h ^ 3 * (2 * M ^ 5 * U ^ 2) := by
    have h1 : h ^ 5 * (2 * inner ℝ v2 v3) ≤ h ^ 5 * (2 * M ^ 5 * U ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb5]) (pow_nonneg hhpos.le 5)
    have h2 : h ^ 5 * (2 * M ^ 5 * U ^ 2) ≤ h ^ 3 * (2 * M ^ 5 * U ^ 2) :=
      mul_le_mul_of_nonneg_right hh3_5 (by positivity)
    exact le_trans h1 h2
  have hterm6 : h ^ 6 * ‖v3‖ ^ 2 ≤ h ^ 3 * (M ^ 6 * U ^ 2) := by
    have h1 : h ^ 6 * ‖v3‖ ^ 2 ≤ h ^ 6 * (M ^ 6 * U ^ 2) :=
      mul_le_mul_of_nonneg_left hb6 (pow_nonneg hhpos.le 6)
    have h2 : h ^ 6 * (M ^ 6 * U ^ 2) ≤ h ^ 3 * (M ^ 6 * U ^ 2) :=
      mul_le_mul_of_nonneg_right hh3_6 (by positivity)
    exact le_trans h1 h2
  have hDmul : h * D ≤ c0 := (le_div_iff₀ hDpos).mp hh2
  have hsum_bound :
      h ^ 2 * (-c0 + 6 * M * K * U ^ 2 * h) +
      h ^ 3 * (4 * M ^ 3 * U ^ 2) +
      h ^ 3 * (3 * M ^ 4 * U ^ 2) +
      h ^ 3 * (2 * M ^ 5 * U ^ 2) +
      h ^ 3 * (M ^ 6 * U ^ 2) ≤ h ^ 2 * (-c0 + D * h) := by
    have hrew :
        h ^ 2 * (-c0 + 6 * M * K * U ^ 2 * h) +
        h ^ 3 * (4 * M ^ 3 * U ^ 2) +
        h ^ 3 * (3 * M ^ 4 * U ^ 2) +
        h ^ 3 * (2 * M ^ 5 * U ^ 2) +
        h ^ 3 * (M ^ 6 * U ^ 2) =
        h ^ 2 * (-c0 + (D - 1) * h) := by
      simp only [D]; ring
    rw [hrew]
    have h3pos : 0 ≤ h ^ 3 := pow_nonneg hhpos.le 3
    have hdiff : h ^ 2 * (-c0 + D * h) - h ^ 2 * (-c0 + (D - 1) * h) = h ^ 3 := by ring
    linarith only [h3pos, hdiff]
  have hfinal : h ^ 2 * (-c0 + D * h) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) (by linarith only [hDmul])
  linarith only [hexp, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hsum_bound, hfinal]

theorem rk3_goal : Goal := by
  refine ⟨3, by norm_num, rk3, ?_⟩
  intro H _ _ _ L hSemi hBL u0
  rcases hBL with ⟨M₀, K₀, hB₀, hL₀⟩
  set M : ℝ := max M₀ 1
  set K : ℝ := max K₀ 0
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hKnonneg : 0 ≤ K := le_max_right K₀ 0
  have hBound : ∀ t, ‖L t‖ ≤ M := fun t => le_trans (hB₀ t) (le_max_left M₀ 1)
  have hLip : ∀ t₁ t₂, ‖L t₁ - L t₂‖ ≤ K * |t₁ - t₂| := fun t₁ t₂ =>
    le_trans (hL₀ t₁ t₂) (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (abs_nonneg _))
  by_cases h0 : L 0 u0 = 0
  · exact rk3_case_zero L hSemi hMpos hBound u0 h0
  · by_cases hneg : inner ℝ u0 (L 0 u0) < 0
    · exact rk3_case_neg L hMpos.le hKnonneg hBound hLip u0 hneg
    · have hzero : inner ℝ u0 (L 0 u0) = 0 := le_antisymm (hSemi 0 u0) (not_lt.mp hneg)
      exact rk3_case_skew L hSemi hMpos hKnonneg hBound hLip u0 hzero h0

end ExplicitRKEnergyStableProof

theorem BR.solution :
    Boundless.Problems.Curated.ExplicitRKEnergyStableNonautonomous.Goal :=
  ExplicitRKEnergyStableProof.rk3_goal
