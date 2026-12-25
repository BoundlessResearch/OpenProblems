import Boundless.Problems.Curated.TelekFeliuConjectureIfTheMultistationarityAll
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Order.IntermediateValue

namespace TelekFeliuCounterexample

open Boundless.Problems.Curated.TelekFeliuMultistationarityConnectedness

/-- Counterexample mass-action reaction network with 3 species (`X, Y, Z`) and 8 reactions, where
    `Z` acts as a conserved catalyst on reactions 0 and 3. -/
def G : ReactionNetwork 3 8 where
  reactant
    | ⟨0, _⟩ => ![2, 2, 1]
    | ⟨1, _⟩ => ![2, 2, 0]
    | ⟨2, _⟩ => ![3, 2, 0]
    | ⟨3, _⟩ => ![1, 2, 1]
    | ⟨4, _⟩ => ![0, 2, 0]
    | ⟨5, _⟩ => ![2, 3, 0]
    | ⟨6, _⟩ => ![2, 1, 0]
    | ⟨7, _⟩ => ![2, 0, 0]
  product
    | ⟨0, _⟩ => ![3, 1, 1]
    | ⟨1, _⟩ => ![1, 3, 0]
    | ⟨2, _⟩ => ![2, 2, 0]
    | ⟨3, _⟩ => ![0, 2, 1]
    | ⟨4, _⟩ => ![1, 2, 0]
    | ⟨5, _⟩ => ![2, 2, 0]
    | ⟨6, _⟩ => ![2, 0, 0]
    | ⟨7, _⟩ => ![2, 1, 0]

/-- Conservation-law matrix `W = [[0, 0, 1]]` capturing the conserved catalyst `Z`. -/
def W : Matrix (Fin 1) (Fin 3) ℝ := ![![0, 0, 1]]

private lemma reactionVec_two_eq_zero (i : Fin 8) : G.reactionVec i 2 = 0 := by
  fin_cases i <;> simp [ReactionNetwork.reactionVec, G]

private lemma reactionVec_four : G.reactionVec 4 = ![1, 0, 0] := by
  ext j
  fin_cases j <;> simp [ReactionNetwork.reactionVec, G]

private lemma reactionVec_seven : G.reactionVec 7 = ![0, 1, 0] := by
  ext j
  fin_cases j <;> simp [ReactionNetwork.reactionVec, G]

lemma isConservationLaw_W : IsConservationLawMatrix G W := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    fin_cases k
    simp [W, dotProduct, Fin.sum_univ_three, reactionVec_two_eq_zero i]
  · rw [linearIndependent_unique_iff]
    intro h
    have h2 := congrFun h 2
    simp [W] at h2
  · intro v hv
    have hv0 : v 0 = 0 := by
      have h4 := hv 4
      rw [reactionVec_four] at h4
      simpa [dotProduct, Fin.sum_univ_three] using h4
    have hv1 : v 1 = 0 := by
      have h7 := hv 7
      rw [reactionVec_seven] at h7
      simpa [dotProduct, Fin.sum_univ_three] using h7
    have hveq : v = v 2 • W 0 := by
      ext j
      fin_cases j <;> simp [W, hv0, hv1]
    rw [hveq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

lemma massActionRHS_zero (κ : Fin 8 → ℝ) (x : Fin 3 → ℝ) :
    massActionRHS G κ x 0 =
      x 1 ^ 2 * (-(κ 2) * x 0 ^ 3 + (κ 0 * x 2 - κ 1) * x 0 ^ 2 - κ 3 * x 2 * x 0 + κ 4) := by
  simp only [massActionRHS, ReactionNetwork.reactionVec, Fin.sum_univ_eight, Fin.prod_univ_three, G]
  norm_num
  ring

lemma massActionRHS_one (κ : Fin 8 → ℝ) (x : Fin 3 → ℝ) :
    massActionRHS G κ x 1 =
      x 0 ^ 2 * (-(κ 5) * x 1 ^ 3 - (κ 0 * x 2 - κ 1) * x 1 ^ 2 - κ 6 * x 1 + κ 7) := by
  simp only [massActionRHS, ReactionNetwork.reactionVec, Fin.sum_univ_eight, Fin.prod_univ_three, G]
  norm_num
  ring

lemma massActionRHS_two (κ : Fin 8 → ℝ) (x : Fin 3 → ℝ) :
    massActionRHS G κ x 2 = 0 := by
  simp only [massActionRHS, reactionVec_two_eq_zero, mul_zero, Finset.sum_const_zero]

lemma allowingRegion_eq_pos : allowingRegion G = {κ : Fin 8 → ℝ | IsPositiveVec κ} := by
  ext κ
  constructor
  · intro h
    exact h.1
  · intro hκ
    refine ⟨hκ, ?_⟩
    have h0 : 0 < κ 0 := hκ 0
    have h1 : 0 < κ 1 := hκ 1
    have h2 : 0 < κ 2 := hκ 2
    have h3 : 0 < κ 3 := hκ 3
    have h4 : 0 < κ 4 := hκ 4
    have h5 : 0 < κ 5 := hκ 5
    have h6 : 0 < κ 6 := hκ 6
    have h7 : 0 < κ 7 := hκ 7
    let t : ℝ := 2 + (κ 0 + κ 4) / κ 3 + (κ 1 + κ 2 + κ 3) / κ 0 + κ 1 / κ 0
    have hd1 : 0 < (κ 0 + κ 4) / κ 3 := by positivity
    have hd2 : 0 < (κ 1 + κ 2 + κ 3) / κ 0 := by positivity
    have hd3 : 0 < κ 1 / κ 0 := by positivity
    have ht_gt_one : 1 < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := by linarith
    have hk3t : κ 0 + κ 4 < κ 3 * t := by
      have ht_b1 : (κ 0 + κ 4) / κ 3 < t := by dsimp [t]; linarith
      have := (div_lt_iff₀ h3).mp ht_b1
      linarith
    have hk0t : κ 1 + κ 2 + κ 3 < κ 0 * t := by
      have ht_b2 : (κ 1 + κ 2 + κ 3) / κ 0 < t := by dsimp [t]; linarith
      have := (div_lt_iff₀ h0).mp ht_b2
      linarith
    have hΔ : 0 < κ 0 * t ^ 2 - κ 1 := by
      have ht_b3 : κ 1 / κ 0 < t := by dsimp [t]; linarith
      have hkt : κ 1 < κ 0 * t := by
        have := (div_lt_iff₀ h0).mp ht_b3
        linarith
      have hsq : t < t ^ 2 := by
        have h := mul_lt_mul_of_pos_left ht_gt_one ht_pos
        linarith [sq t]
      have hmul : κ 0 * t < κ 0 * t ^ 2 := mul_lt_mul_of_pos_left hsq h0
      linarith
    let P : ℝ → ℝ := fun u =>
      -(κ 2) * u ^ 3 + (κ 0 * t ^ 2 - κ 1) * u ^ 2 - κ 3 * t ^ 2 * u + κ 4
    have hP_cont : Continuous P := by fun_prop
    have hP0 : 0 < P 0 := by simp [P, h4]
    have hP_inv : P (1 / t) < 0 := by
      have ht3 : 0 < t ^ 3 := pow_pos ht_pos 3
      have hmul : t ^ 3 * P (1 / t) < 0 := by
        have heq : t ^ 3 * P (1 / t) =
            t ^ 3 * (κ 0 + κ 4 - κ 3 * t) - κ 1 * t - κ 2 := by
          dsimp [P]
          field_simp
          ring
        rw [heq]
        have hneg1 : t ^ 3 * (κ 0 + κ 4 - κ 3 * t) < 0 :=
          mul_neg_of_pos_of_neg ht3 (by linarith)
        have hpos2 : 0 < κ 1 * t := mul_pos h1 ht_pos
        linarith
      by_contra hge
      replace hge := le_of_not_gt hge
      have hnonneg : 0 ≤ t ^ 3 * P (1 / t) := mul_nonneg (le_of_lt ht3) hge
      linarith
    have hPt : 0 < P t := by
      have heq : P t =
          t ^ 2 * (t * (κ 0 * t - (κ 1 + κ 2 + κ 3)) + (t - 1) * κ 1) + κ 4 := by
        dsimp [P]
        ring
      rw [heq]
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have hterm1 : 0 < t * (κ 0 * t - (κ 1 + κ 2 + κ 3)) :=
        mul_pos ht_pos (by linarith)
      have hterm2 : 0 < (t - 1) * κ 1 := mul_pos (by linarith) h1
      have hterm3 : 0 < t ^ 2 * (t * (κ 0 * t - (κ 1 + κ 2 + κ 3)) + (t - 1) * κ 1) :=
        mul_pos ht2 (by linarith)
      linarith
    have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht_pos
    have hinv_lt_t : 1 / t < t := by
      rw [div_lt_iff₀ ht_pos]
      have h := mul_lt_mul_of_pos_left ht_gt_one ht_pos
      linarith
    have hr1_ex : ∃ r₁ ∈ Set.Icc (0 : ℝ) (1 / t), P r₁ = 0 :=
      intermediate_value_Icc' (le_of_lt hinv_pos) hP_cont.continuousOn
        ⟨le_of_lt hP_inv, le_of_lt hP0⟩
    obtain ⟨r₁, ⟨hr1_ge, hr1_le⟩, hPr1⟩ := hr1_ex
    have hr1_pos : 0 < r₁ := by
      rcases eq_or_lt_of_le hr1_ge with rfl | hlt
      · linarith
      · exact hlt
    have hr1_lt : r₁ < 1 / t := by
      rcases eq_or_lt_of_le hr1_le with rfl | hlt
      · linarith
      · exact hlt
    have hr2_ex : ∃ r₂ ∈ Set.Icc (1 / t) t, P r₂ = 0 :=
      intermediate_value_Icc (le_of_lt hinv_lt_t) hP_cont.continuousOn
        ⟨le_of_lt hP_inv, le_of_lt hPt⟩
    obtain ⟨r₂, ⟨hr2_ge, _⟩, hPr2⟩ := hr2_ex
    have hr2_gt : 1 / t < r₂ := by
      rcases eq_or_lt_of_le hr2_ge with rfl | hlt
      · linarith
      · exact hlt
    have hr1_ne_r2 : r₁ ≠ r₂ := ne_of_lt (lt_trans hr1_lt hr2_gt)
    have hr2_pos : 0 < r₂ := lt_trans hr1_pos (lt_trans hr1_lt hr2_gt)
    let Q : ℝ → ℝ := fun v =>
      -(κ 5) * v ^ 3 - (κ 0 * t ^ 2 - κ 1) * v ^ 2 - κ 6 * v + κ 7
    have hQ_cont : Continuous Q := by fun_prop
    have hQ0 : 0 < Q 0 := by simp [Q, h7]
    let Y : ℝ := 1 + κ 7 / κ 5
    have hY_gt_one : 1 < Y := by
      have : 0 < κ 7 / κ 5 := by positivity
      dsimp [Y]
      linarith
    have hY_pos : 0 < Y := by linarith
    have hQY : Q Y < 0 := by
      have hk5Y : κ 7 < κ 5 * Y := by
        have hlt : κ 7 / κ 5 < Y := by dsimp [Y]; linarith
        have := (div_lt_iff₀ h5).mp hlt
        linarith
      have heq : Q Y =
          -(κ 5 * Y * (Y ^ 2 - 1) + (κ 5 * Y - κ 7) +
            (κ 0 * t ^ 2 - κ 1) * Y ^ 2 + κ 6 * Y) := by
        dsimp [Q]
        ring
      rw [heq]
      have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hY_pos
      have hY2_gt : 0 < Y ^ 2 - 1 := by
        have h := mul_lt_mul_of_pos_left hY_gt_one hY_pos
        linarith [sq Y]
      have hterm1 : 0 < κ 5 * Y * (Y ^ 2 - 1) := mul_pos (mul_pos h5 hY_pos) hY2_gt
      have hterm3 : 0 < (κ 0 * t ^ 2 - κ 1) * Y ^ 2 := mul_pos hΔ hY2
      have hterm4 : 0 < κ 6 * Y := mul_pos h6 hY_pos
      linarith
    have hy_ex : ∃ y₀ ∈ Set.Icc (0 : ℝ) Y, Q y₀ = 0 :=
      intermediate_value_Icc' (le_of_lt hY_pos) hQ_cont.continuousOn
        ⟨le_of_lt hQY, le_of_lt hQ0⟩
    obtain ⟨y₀, ⟨hy_ge, _⟩, hQy⟩ := hy_ex
    have hy_pos : 0 < y₀ := by
      rcases eq_or_lt_of_le hy_ge with rfl | hlt
      · linarith
      · exact hlt
    let x₁ : Fin 3 → ℝ := ![r₁, y₀, t ^ 2]
    let x₂ : Fin 3 → ℝ := ![r₂, y₀, t ^ 2]
    refine ⟨x₁, x₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      match j with
      | ⟨0, _⟩ => exact hr1_pos
      | ⟨1, _⟩ => exact hy_pos
      | ⟨2, _⟩ => exact sq_pos_of_pos ht_pos
    · intro j
      match j with
      | ⟨0, _⟩ => exact hr2_pos
      | ⟨1, _⟩ => exact hy_pos
      | ⟨2, _⟩ => exact sq_pos_of_pos ht_pos
    · intro heq
      have h0eq := congrFun heq 0
      simp [x₁, x₂] at h0eq
      exact hr1_ne_r2 h0eq
    · ext j
      match j with
      | ⟨0, _⟩ =>
        change massActionRHS G κ x₁ 0 = 0
        rw [massActionRHS_zero]
        simpa [x₁, P] using Or.inr hPr1
      | ⟨1, _⟩ =>
        change massActionRHS G κ x₁ 1 = 0
        rw [massActionRHS_one]
        simpa [x₁, Q] using Or.inr hQy
      | ⟨2, _⟩ =>
        change massActionRHS G κ x₁ 2 = 0
        exact massActionRHS_two κ x₁
    · ext j
      match j with
      | ⟨0, _⟩ =>
        change massActionRHS G κ x₂ 0 = 0
        rw [massActionRHS_zero]
        simpa [x₂, P] using Or.inr hPr2
      | ⟨1, _⟩ =>
        change massActionRHS G κ x₂ 1 = 0
        rw [massActionRHS_one]
        simpa [x₂, Q] using Or.inr hQy
      | ⟨2, _⟩ =>
        change massActionRHS G κ x₂ 2 = 0
        exact massActionRHS_two κ x₂
    · have hdiff : x₁ - x₂ = (r₁ - r₂) • G.reactionVec 4 := by
        ext j
        rw [reactionVec_four]
        fin_cases j <;> simp [x₁, x₂]
      rw [hdiff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)

lemma isConnected_allowingRegion : IsConnected (allowingRegion G) := by
  rw [allowingRegion_eq_pos]
  refine ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, ?_⟩
  intro U V hU hV hsub hneU hneV
  obtain ⟨κ₁, hκ₁, hκ₁U⟩ := hneU
  obtain ⟨κ₂, hκ₂, hκ₂V⟩ := hneV
  let γ : ℝ → (Fin 8 → ℝ) := fun s i => (1 - s) * κ₁ i + s * κ₂ i
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ {κ : Fin 8 → ℝ | IsPositiveVec κ} := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ i
    dsimp [γ]
    have h1 := hκ₁ i
    have h2 := hκ₂ i
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa using h1
    · have ha : 0 ≤ (1 - s) * κ₁ i := mul_nonneg (by linarith) (le_of_lt h1)
      have hb : 0 < s * κ₂ i := mul_pos hs_pos h2
      linarith
  have hpre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hγ0 : γ 0 = κ₁ := by ext i; simp [γ]
  have hγ1 : γ 1 = κ₂ := by ext i; simp [γ]
  obtain ⟨κ, hκimg, hκUV⟩ := hpre U V hU hV (hγ_sub.trans hsub)
    ⟨κ₁, ⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩, hκ₁U⟩
    ⟨κ₂, ⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩, hκ₂V⟩
  exact ⟨κ, hγ_sub hκimg, hκUV⟩

private lemma pPlus_mem_enablingRegion :
    ((![7, 1, 1, 11, 6, 1, 1, 8] : Fin 8 → ℝ), (![1] : Fin 1 → ℝ)) ∈ enablingRegion G W := by
  refine ⟨?_, ![1, 1, 1], ![2, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · ext j
    match j with
    | ⟨0, _⟩ => change massActionRHS G _ _ 0 = 0; rw [massActionRHS_zero]; norm_num
    | ⟨1, _⟩ => change massActionRHS G _ _ 1 = 0; rw [massActionRHS_one]; norm_num
    | ⟨2, _⟩ => change massActionRHS G _ _ 2 = 0; exact massActionRHS_two _ _
  · ext j
    match j with
    | ⟨0, _⟩ => change massActionRHS G _ _ 0 = 0; rw [massActionRHS_zero]; norm_num
    | ⟨1, _⟩ => change massActionRHS G _ _ 1 = 0; rw [massActionRHS_one]; norm_num
    | ⟨2, _⟩ => change massActionRHS G _ _ 2 = 0; exact massActionRHS_two _ _
  · ext j
    fin_cases j
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext j
    fin_cases j
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pMinus_mem_enablingRegion :
    ((![1, 7, 1, 1, 8, 1, 11, 6] : Fin 8 → ℝ), (![1] : Fin 1 → ℝ)) ∈ enablingRegion G W := by
  refine ⟨?_, ![1, 1, 1], ![1, 2, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro h
    have h1 := congrFun h 1
    norm_num at h1
  · ext j
    match j with
    | ⟨0, _⟩ => change massActionRHS G _ _ 0 = 0; rw [massActionRHS_zero]; norm_num
    | ⟨1, _⟩ => change massActionRHS G _ _ 1 = 0; rw [massActionRHS_one]; norm_num
    | ⟨2, _⟩ => change massActionRHS G _ _ 2 = 0; exact massActionRHS_two _ _
  · ext j
    match j with
    | ⟨0, _⟩ => change massActionRHS G _ _ 0 = 0; rw [massActionRHS_zero]; norm_num
    | ⟨1, _⟩ => change massActionRHS G _ _ 1 = 0; rw [massActionRHS_one]; norm_num
    | ⟨2, _⟩ => change massActionRHS G _ _ 2 = 0; exact massActionRHS_two _ _
  · ext j
    fin_cases j
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext j
    fin_cases j
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma barrier_ne_zero {p : (Fin 8 → ℝ) × (Fin 1 → ℝ)}
    (hp : p ∈ enablingRegion G W) : p.1 0 * p.2 0 - p.1 1 ≠ 0 := by
  intro hzero
  obtain ⟨hκ, x₁, x₂, hx₁, hx₂, hne, hf₁, hf₂, hW₁, hW₂⟩ := hp
  have hx1_2 : x₁ 2 = p.2 0 := by
    have h := congrFun hW₁ 0
    simpa [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hx2_2 : x₂ 2 = p.2 0 := by
    have h := congrFun hW₂ 0
    simpa [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hc_pos : 0 < p.2 0 := hx1_2 ▸ hx₁ 2
  have hP1 : -(p.1 2) * x₁ 0 ^ 3 - p.1 3 * p.2 0 * x₁ 0 + p.1 4 = 0 := by
    have h := congrFun hf₁ 0
    rw [massActionRHS_zero, hx1_2, hzero] at h
    have hy2 : x₁ 1 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hx₁ 1))
    have hmul : -(p.1 2) * x₁ 0 ^ 3 + 0 * x₁ 0 ^ 2 - p.1 3 * p.2 0 * x₁ 0 + p.1 4 = 0 :=
      (mul_eq_zero.mp h).resolve_left hy2
    linarith
  have hP2 : -(p.1 2) * x₂ 0 ^ 3 - p.1 3 * p.2 0 * x₂ 0 + p.1 4 = 0 := by
    have h := congrFun hf₂ 0
    rw [massActionRHS_zero, hx2_2, hzero] at h
    have hy2 : x₂ 1 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hx₂ 1))
    have hmul : -(p.1 2) * x₂ 0 ^ 3 + 0 * x₂ 0 ^ 2 - p.1 3 * p.2 0 * x₂ 0 + p.1 4 = 0 :=
      (mul_eq_zero.mp h).resolve_left hy2
    linarith
  have hQ1 : -(p.1 5) * x₁ 1 ^ 3 - p.1 6 * x₁ 1 + p.1 7 = 0 := by
    have h := congrFun hf₁ 1
    rw [massActionRHS_one, hx1_2, hzero] at h
    have hx2_sq : x₁ 0 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hx₁ 0))
    have hmul : -(p.1 5) * x₁ 1 ^ 3 - 0 * x₁ 1 ^ 2 - p.1 6 * x₁ 1 + p.1 7 = 0 :=
      (mul_eq_zero.mp h).resolve_left hx2_sq
    linarith
  have hQ2 : -(p.1 5) * x₂ 1 ^ 3 - p.1 6 * x₂ 1 + p.1 7 = 0 := by
    have h := congrFun hf₂ 1
    rw [massActionRHS_one, hx2_2, hzero] at h
    have hx2_sq : x₂ 0 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hx₂ 0))
    have hmul : -(p.1 5) * x₂ 1 ^ 3 - 0 * x₂ 1 ^ 2 - p.1 6 * x₂ 1 + p.1 7 = 0 :=
      (mul_eq_zero.mp h).resolve_left hx2_sq
    linarith
  have hx0_eq : x₁ 0 = x₂ 0 := by
    have hsub : (x₁ 0 - x₂ 0) * (p.1 2 * (x₁ 0 ^ 2 + x₁ 0 * x₂ 0 + x₂ 0 ^ 2) + p.1 3 * p.2 0) = 0 := by
      linarith
    have hpos : 0 < p.1 2 * (x₁ 0 ^ 2 + x₁ 0 * x₂ 0 + x₂ 0 ^ 2) + p.1 3 * p.2 0 := by
      have hk2 := hκ 2
      have hk3 := hκ 3
      have ha := hx₁ 0
      have hb := hx₂ 0
      positivity
    have := (mul_eq_zero.mp hsub).resolve_right (ne_of_gt hpos)
    linarith
  have hx1_eq : x₁ 1 = x₂ 1 := by
    have hsub : (x₁ 1 - x₂ 1) * (p.1 5 * (x₁ 1 ^ 2 + x₁ 1 * x₂ 1 + x₂ 1 ^ 2) + p.1 6) = 0 := by
      linarith
    have hpos : 0 < p.1 5 * (x₁ 1 ^ 2 + x₁ 1 * x₂ 1 + x₂ 1 ^ 2) + p.1 6 := by
      have hk5 := hκ 5
      have hk6 := hκ 6
      have ha := hx₁ 1
      have hb := hx₂ 1
      positivity
    have := (mul_eq_zero.mp hsub).resolve_right (ne_of_gt hpos)
    linarith
  apply hne
  ext j
  match j with
  | ⟨0, _⟩ => exact hx0_eq
  | ⟨1, _⟩ => exact hx1_eq
  | ⟨2, _⟩ => exact hx1_2.trans hx2_2.symm

lemma not_isConnected_enablingRegion : ¬ IsConnected (enablingRegion G W) := by
  intro hConn
  let h : (Fin 8 → ℝ) × (Fin 1 → ℝ) → ℝ := fun p => p.1 0 * p.2 0 - p.1 1
  have h_cont : Continuous h := by fun_prop
  have h_img_pre : IsPreconnected (h '' enablingRegion G W) :=
    hConn.isPreconnected.image h h_cont.continuousOn
  have h_neg6 : (-6 : ℝ) ∈ h '' enablingRegion G W := by
    refine ⟨((![1, 7, 1, 1, 8, 1, 11, 6] : Fin 8 → ℝ), (![1] : Fin 1 → ℝ)),
      pMinus_mem_enablingRegion, ?_⟩
    norm_num [h]
  have h_pos6 : (6 : ℝ) ∈ h '' enablingRegion G W := by
    refine ⟨((![7, 1, 1, 11, 6, 1, 1, 8] : Fin 8 → ℝ), (![1] : Fin 1 → ℝ)),
      pPlus_mem_enablingRegion, ?_⟩
    norm_num [h]
  have h_zero : (0 : ℝ) ∈ h '' enablingRegion G W :=
    h_img_pre.Icc_subset h_neg6 h_pos6 ⟨by norm_num, by norm_num⟩
  obtain ⟨p, hp, hpeq⟩ := h_zero
  exact barrier_ne_zero hp hpeq

theorem refutation : ¬ Goal := by
  intro hGoal
  exact not_isConnected_enablingRegion
    (hGoal 3 8 1 (by omega) (by omega) G W isConservationLaw_W isConnected_allowingRegion)

end TelekFeliuCounterexample

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.TelekFeliuMultistationarityConnectedness.Goal) :=
  TelekFeliuCounterexample.refutation

theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.TelekFeliuMultistationarityConnectedness.Goal) :=
  TelekFeliuCounterexample.refutation
