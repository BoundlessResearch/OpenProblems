import Boundless.Problems.DP.EdgeTriangleRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BR

open MeasureTheory Real Finset
open scoped ENNReal

private lemma quad_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 2 / 4 ≤ exp x := by
  have h1 : 1 + x / 2 ≤ exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have h2 : (1 + x / 2) ^ 2 ≤ exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have hexp : exp (x / 2) ^ 2 = exp x := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [hexp] at h2
  nlinarith

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (S : Finset α) (μ : α → Measure α) (A : Set α) :
    (∑ x ∈ S, μ x) A = ∑ x ∈ S, μ x A := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_measure_aux {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (S : Finset α) (μ : α → Measure α) (g : α → ℝ≥0∞) :
    ∫⁻ z, g z ∂(∑ x ∈ S, μ x) = ∑ x ∈ S, ∫⁻ z, g z ∂(μ x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma largeEps_false_aux
    (KN6 : Finset (Finset (Fin 6)))
    (f : Finset (Finset (Fin 6)) → ℝ)
    (S : Finset ℝ)
    (hS : ∀ G, f G ∈ S)
    (hS_ne : S.Nonempty)
    (hLarge : ∀ ε : ℝ, 1 < ε →
      ∀ (M : Finset (Finset (Fin 6)) → Measure ℝ), (∀ G, IsProbabilityMeasure (M G)) →
        (∀ G e, e ∈ KN6 → ∀ A, MeasurableSet A →
          M G A ≤ ENNReal.ofReal (exp ε) * M (insert e G) A ∧
          M (insert e G) A ≤ ENNReal.ofReal (exp ε) * M G A) →
        ∃ G H : Finset (Finset (Fin 6)), G ⊆ KN6 ∧ H ⊆ KN6 ∧
          ENNReal.ofReal (min ((6 : ℝ) ^ 3) (6 / ε) / 432) ≤
            max (∫⁻ z, ENNReal.ofReal |z - f G| ∂M G) (∫⁻ z, ENNReal.ofReal |z - f H| ∂M H)) :
    False := by
  classical
  set m : ℕ := S.card
  have hm_pos : 0 < m := Finset.Nonempty.card_pos hS_ne
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
  set B : ℝ := ∑ x ∈ S, |x| * 2
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg x) (by norm_num)
  have hdist_le : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ B := by
    intro x hx y hy
    have hx_le : |x| ≤ ∑ z ∈ S, |z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg z) hx
    have hy_le : |y| ≤ ∑ z ∈ S, |z| :=
      Finset.single_le_sum (fun z _ => abs_nonneg z) hy
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    have hB_eq : B = 2 * ∑ z ∈ S, |z| := by
      simp only [B, ← Finset.sum_mul]
      ring
    linarith
  set ε : ℝ := max (288 * (m : ℝ) * (B + 1) + 2) (2 * (m : ℝ) + 2)
  have hε_gt1 : 1 < ε := by
    have h : 2 * (m : ℝ) + 2 ≤ ε := le_max_right _ _
    linarith
  have hε_pos : 0 < ε := by linarith
  have hε_ge_m : 2 * (m : ℝ) + 2 ≤ ε := le_max_right _ _
  have hε_ge_B : 288 * (m : ℝ) * (B + 1) + 2 ≤ ε := le_max_left _ _
  have hexp_gt_m : (m : ℝ) < exp ε := by
    have := Real.add_one_le_exp ε
    linarith
  set α : ℝ := (m : ℝ) * exp (-ε)
  have hα_pos : 0 < α := mul_pos hmR_pos (Real.exp_pos _)
  have hα_lt1 : α < 1 := by
    simp only [α, Real.exp_neg]
    rw [mul_inv_lt_iff₀ (Real.exp_pos ε), one_mul]
    exact hexp_gt_m
  let U : Measure ℝ := ((m : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac x
  have hU_univ : U Set.univ = 1 := by
    change ((m : ℝ≥0∞)⁻¹) * (∑ x ∈ S, Measure.dirac x) Set.univ = 1
    rw [finset_sum_measure_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m)
  let M : Finset (Finset (Fin 6)) → Measure ℝ := fun G =>
    ENNReal.ofReal (1 - α) • Measure.dirac (f G) + ENNReal.ofReal α • U
  have hM_prob : ∀ G, IsProbabilityMeasure (M G) := by
    intro G
    refine ⟨?_⟩
    change (ENNReal.ofReal (1 - α) • Measure.dirac (f G) + ENNReal.ofReal α • U) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, hU_univ,
      mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (le_of_lt hα_pos)]
    simp
  have hM_dp : ∀ G₁ G₂ : Finset (Finset (Fin 6)), ∀ A : Set ℝ, MeasurableSet A →
      M G₁ A ≤ ENNReal.ofReal (exp ε) * M G₂ A := by
    intro G₁ G₂ A hA
    by_cases hhit : ∃ x ∈ S, x ∈ A
    · obtain ⟨x0, hx0_S, hx0_A⟩ := hhit
      have hU_ge : (m : ℝ≥0∞)⁻¹ ≤ U A := by
        change (m : ℝ≥0∞)⁻¹ ≤ ((m : ℝ≥0∞)⁻¹) * (∑ x ∈ S, Measure.dirac x) A
        rw [finset_sum_measure_apply]
        have h1 : (1 : ℝ≥0∞) ≤ ∑ x ∈ S, Measure.dirac x A := by
          have hle := Finset.single_le_sum (f := fun x => Measure.dirac x A)
            (fun _ _ => zero_le) hx0_S
          rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hx0_A] at hle
          exact hle
        calc
          (m : ℝ≥0∞)⁻¹ = (m : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (m : ℝ≥0∞)⁻¹ * ∑ x ∈ S, Measure.dirac x A := by gcongr
      have hM2_ge : ENNReal.ofReal (exp (-ε)) ≤ M G₂ A := by
        have h1 : ENNReal.ofReal α * (m : ℝ≥0∞)⁻¹ ≤ M G₂ A := by
          change ENNReal.ofReal α * (m : ℝ≥0∞)⁻¹ ≤
            (ENNReal.ofReal (1 - α) • Measure.dirac (f G₂) + ENNReal.ofReal α • U) A
          rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
          exact le_trans (by gcongr) le_add_self
        have heq : ENNReal.ofReal α * (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal (exp (-ε)) := by
          simp only [α]
          rw [ENNReal.ofReal_mul (le_of_lt hmR_pos), mul_comm (ENNReal.ofReal (m : ℝ)), mul_assoc,
            ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel hm_ne (ENNReal.natCast_ne_top m),
            mul_one]
        rwa [heq] at h1
      have hM1_le : M G₁ A ≤ 1 := by
        have : IsProbabilityMeasure (M G₁) := hM_prob G₁
        exact prob_le_one
      have hprod : ENNReal.ofReal (exp ε) * ENNReal.ofReal (exp (-ε)) = 1 := by
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos ε)), ← Real.exp_add]
        simp
      calc
        M G₁ A ≤ 1 := hM1_le
        _ = ENNReal.ofReal (exp ε) * ENNReal.ofReal (exp (-ε)) := hprod.symm
        _ ≤ ENNReal.ofReal (exp ε) * M G₂ A := by gcongr
    · push Not at hhit
      have hG1_not : f G₁ ∉ A := hhit (f G₁) (hS G₁)
      have hU_zero : U A = 0 := by
        change ((m : ℝ≥0∞)⁻¹) * (∑ x ∈ S, Measure.dirac x) A = 0
        rw [finset_sum_measure_apply]
        have hsum0 : ∑ x ∈ S, Measure.dirac x A = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hhit x hx)]
        rw [hsum0, mul_zero]
      have hM1_zero : M G₁ A = 0 := by
        change (ENNReal.ofReal (1 - α) • Measure.dirac (f G₁) + ENNReal.ofReal α • U) A = 0
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ hA, Set.indicator_of_notMem hG1_not, hU_zero, mul_zero, mul_zero,
          add_zero]
      rw [hM1_zero]
      exact zero_le
  have hM_dp_edge : ∀ G e, e ∈ KN6 → ∀ A, MeasurableSet A →
      M G A ≤ ENNReal.ofReal (exp ε) * M (insert e G) A ∧
      M (insert e G) A ≤ ENNReal.ofReal (exp ε) * M G A :=
    fun G e _ A hA => ⟨hM_dp G (insert e G) A hA, hM_dp (insert e G) G A hA⟩
  obtain ⟨G, H, _, _, hbound⟩ := hLarge ε hε_gt1 M hM_prob hM_dp_edge
  have herr_le : ∀ K : Finset (Finset (Fin 6)),
      ∫⁻ z, ENNReal.ofReal |z - f K| ∂(M K) ≤ ENNReal.ofReal (α * B) := by
    intro K
    have hK_S : f K ∈ S := hS K
    have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal |z - f K|) := by
      fun_prop
    have hdirac : ∀ x : ℝ, ∫⁻ z, ENNReal.ofReal |z - f K| ∂Measure.dirac x = ENNReal.ofReal |x - f K| :=
      fun x => lintegral_dirac' x hmeas
    have hlhs : ∫⁻ z, ENNReal.ofReal |z - f K| ∂(M K) =
        ENNReal.ofReal α * ((m : ℝ≥0∞)⁻¹ * ∑ x ∈ S, ENNReal.ofReal |x - f K|) := by
      change ∫⁻ z, ENNReal.ofReal |z - f K| ∂(ENNReal.ofReal (1 - α) • Measure.dirac (f K) +
        ENNReal.ofReal α • (((m : ℝ≥0∞)⁻¹) • ∑ x ∈ S, Measure.dirac x)) = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_smul_measure, hdirac (f K), sub_self, abs_zero, ENNReal.ofReal_zero,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        lintegral_finset_sum_measure_aux]
      congr 2
      apply Finset.sum_congr rfl
      intro x _
      exact hdirac x
    rw [hlhs]
    have hsum_le : ∑ x ∈ S, ENNReal.ofReal |x - f K| ≤ (m : ℝ≥0∞) * ENNReal.ofReal B := by
      calc
        ∑ x ∈ S, ENNReal.ofReal |x - f K|
            ≤ ∑ _x ∈ S, ENNReal.ofReal B :=
              Finset.sum_le_sum fun x hx => ENNReal.ofReal_le_ofReal (hdist_le x hx _ hK_S)
        _ = (m : ℝ≥0∞) * ENNReal.ofReal B := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ENNReal.ofReal α * ((m : ℝ≥0∞)⁻¹ * ∑ x ∈ S, ENNReal.ofReal |x - f K|)
          ≤ ENNReal.ofReal α * ((m : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * ENNReal.ofReal B)) := by gcongr
      _ = ENNReal.ofReal α * (((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)) * ENNReal.ofReal B) := by
            rw [mul_assoc (m : ℝ≥0∞)⁻¹]
      _ = ENNReal.ofReal α * ENNReal.ofReal B := by
            rw [ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]
      _ = ENNReal.ofReal (α * B) := (ENNReal.ofReal_mul (le_of_lt hα_pos)).symm
  have hmax_le : max (∫⁻ z, ENNReal.ofReal |z - f G| ∂M G)
      (∫⁻ z, ENNReal.ofReal |z - f H| ∂M H) ≤ ENNReal.ofReal (α * B) :=
    max_le (herr_le G) (herr_le H)
  have hcomp : ENNReal.ofReal (min ((6 : ℝ) ^ 3) (6 / ε) / 432) ≤ ENNReal.ofReal (α * B) :=
    le_trans hbound hmax_le
  have hmin_eq : min ((6 : ℝ) ^ 3) (6 / ε) / 432 = 1 / (72 * ε) := by
    have h6le : 6 / ε ≤ (6 : ℝ) ^ 3 := by
      rw [div_le_iff₀ hε_pos]; nlinarith
    rw [min_eq_right h6le]
    field_simp [ne_of_gt hε_pos]
    ring
  have hstrict : α * B < 1 / (72 * ε) := by
    have hq : ε ^ 2 / 4 ≤ exp ε := quad_le_exp ε (le_of_lt hε_pos)
    have hαB : α * B * exp ε = (m : ℝ) * B := by
      simp only [α]
      rw [mul_assoc, mul_comm B (exp ε), ← mul_assoc, mul_assoc (m : ℝ), ← Real.exp_add]
      simp
    have h1 : α * B * (ε ^ 2 / 4) ≤ (m : ℝ) * B := by
      calc
        α * B * (ε ^ 2 / 4) ≤ α * B * exp ε :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg (le_of_lt hα_pos) hB_nonneg)
        _ = (m : ℝ) * B := hαB
    have h2 : 72 * (α * B) * ε < 1 := by
      have hstep : 72 * (α * B) * ε * (ε / 4) ≤ 72 * (m : ℝ) * B := by
        have hrew : 72 * (α * B) * ε * (ε / 4) = 72 * (α * B * (ε ^ 2 / 4)) := by ring
        linarith
      have hrhs_lt : 72 * (m : ℝ) * B < ε / 4 := by nlinarith
      nlinarith
    rw [lt_div_iff₀ (by positivity : 0 < 72 * ε)]
    linarith
  rw [hmin_eq] at hcomp
  have hle_real : 1 / (72 * ε) ≤ α * B :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt hα_pos) hB_nonneg)).mp hcomp
  linarith

theorem solution : ¬ Boundless.Problems.DP.EdgeTriangleRate.Goal := by
  classical
  intro hGoal
  let S : Finset ℝ := Finset.univ.image (fun G : Finset (Finset (Fin 6)) => (Boundless.Problems.DP.EdgeTriangleRate.tri G : ℝ))
  have hS : ∀ G : Finset (Finset (Fin 6)), (Boundless.Problems.DP.EdgeTriangleRate.tri G : ℝ) ∈ S :=
    fun G => Finset.mem_image.mpr ⟨G, Finset.mem_univ _, rfl⟩
  have hS_ne : S.Nonempty := ⟨(Boundless.Problems.DP.EdgeTriangleRate.tri (∅ : Finset (Finset (Fin 6))) : ℝ), hS ∅⟩
  exact largeEps_false_aux (Boundless.Problems.DP.EdgeTriangleRate.KN 6) (fun G => (Boundless.Problems.DP.EdgeTriangleRate.tri G : ℝ)) S hS hS_ne
    (fun ε hε => hGoal 6 le_rfl ε (by linarith))

end BR
