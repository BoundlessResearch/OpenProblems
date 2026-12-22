import Boundless.Problems.FL.DelayedGD
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

namespace Boundless.Problems.FL.DelayedGD

open Filter Topology Polynomial

/-! No.No.No. Section 1: Basic Algebraic & Spectral Properties of `charPoly` -/

private lemma charPoly_eval (τ : ℕ) (γ : ℝ) (z : ℂ) :
    (charPoly τ γ).eval z = z ^ (τ + 1) - z ^ τ + (γ : ℂ) := by
  simp [charPoly]

private lemma charPoly_eq_add (τ : ℕ) (γ : ℝ) :
    charPoly τ γ = X ^ (τ + 1) + (-X ^ τ + C (γ : ℂ)) := by
  simp [charPoly, sub_eq_add_neg, add_assoc]

private lemma degree_tail_lt (τ : ℕ) (γ : ℝ) :
    (-X ^ τ + C (γ : ℂ)).degree < (X ^ (τ + 1) : ℂ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self τ)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos τ))

private lemma charPoly_monic (τ : ℕ) (γ : ℝ) : (charPoly τ γ).Monic := by
  rw [charPoly_eq_add]
  exact (Polynomial.monic_X_pow (τ + 1)).add_of_left (degree_tail_lt τ γ)

private lemma charPoly_ne_zero (τ : ℕ) (γ : ℝ) : charPoly τ γ ≠ 0 :=
  (charPoly_monic τ γ).ne_zero

private lemma charPoly_degree (τ : ℕ) (γ : ℝ) :
    (charPoly τ γ).degree = ((τ + 1 : ℕ) : WithBot ℕ) := by
  rw [charPoly_eq_add, Polynomial.degree_add_eq_left_of_degree_lt (degree_tail_lt τ γ),
    Polynomial.degree_X_pow]

private lemma charPoly_natDegree (τ : ℕ) (γ : ℝ) :
    (charPoly τ γ).natDegree = τ + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (charPoly_degree τ γ)

private lemma charPoly_roots_card (τ : ℕ) (γ : ℝ) :
    (charPoly τ γ).roots.card = τ + 1 := by
  rw [← charPoly_natDegree τ γ]
  exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (charPoly τ γ))).symm

private lemma charPoly_eq_prod_roots (τ : ℕ) (γ : ℝ) :
    charPoly τ γ = ((charPoly τ γ).roots.map (fun r => X - C r)).prod := by
  have hcard : (charPoly τ γ).roots.card = (charPoly τ γ).natDegree := by
    rw [charPoly_roots_card, charPoly_natDegree]
  exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (charPoly_monic τ γ) hcard).symm

private lemma charPoly_roots_nonempty (τ : ℕ) (γ : ℝ) :
    ∃ z : ℂ, (charPoly τ γ).IsRoot z := by
  have hpos : 0 < (charPoly τ γ).roots.card := by
    rw [charPoly_roots_card]; omega
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨z, (Polynomial.mem_roots (charPoly_ne_zero τ γ)).mp hz⟩

/-! No.No.No. Section 3: Spectral Equivalence `AllConverge τ γ ↔ ∀ z, IsRoot z → ‖z‖ < 1` -/

private lemma traj_step (τ : ℕ) (γ : ℝ) (init : Fin (τ + 1) → ℝ) (n : ℕ) :
    traj τ γ init (n + τ + 1) = traj τ γ init (n + τ) - γ * traj τ γ init n := by
  conv_lhs => unfold traj
  have hgt : ¬ (n + τ + 1 ≤ τ) := by omega
  simp only [hgt, ↓reduceDIte]
  have h1 : n + τ + 1 - 1 = n + τ := by omega
  have h2 : n + τ - τ = n := by omega
  rw [h1, h2]

private lemma traj_re_pow (τ : ℕ) (γ : ℝ) {z : ℂ} (hz : (charPoly τ γ).IsRoot z) :
    ∀ n : ℕ, traj τ γ (fun k => (z ^ (k : ℕ)).re) n = (z ^ n).re := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ τ
    · unfold traj
      simp [hle]
    · have hgt : τ + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + τ + 1 := ⟨n - τ - 1, by omega⟩
      rw [traj_step, ih (m + τ) (by omega), ih m (by omega)]
      have hrec : z ^ (m + τ + 1) = z ^ (m + τ) - (γ : ℂ) * z ^ m := by
        have h0 : z ^ (τ + 1) - z ^ τ + (γ : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
        have h1 : z ^ (τ + 1) = z ^ τ - (γ : ℂ) := by linear_combination h0
        calc z ^ (m + τ + 1) = z ^ m * z ^ (τ + 1) := by rw [← pow_add]; ring_nf
          _ = z ^ m * (z ^ τ - (γ : ℂ)) := by rw [h1]
          _ = z ^ (m + τ) - (γ : ℂ) * z ^ m := by rw [mul_sub, ← pow_add]; ring
      rw [hrec]
      simp

private lemma traj_im_pow (τ : ℕ) (γ : ℝ) {z : ℂ} (hz : (charPoly τ γ).IsRoot z) :
    ∀ n : ℕ, traj τ γ (fun k => (z ^ (k : ℕ)).im) n = (z ^ n).im := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ τ
    · unfold traj
      simp [hle]
    · have hgt : τ + 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + τ + 1 := ⟨n - τ - 1, by omega⟩
      rw [traj_step, ih (m + τ) (by omega), ih m (by omega)]
      have hrec : z ^ (m + τ + 1) = z ^ (m + τ) - (γ : ℂ) * z ^ m := by
        have h0 : z ^ (τ + 1) - z ^ τ + (γ : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
        have h1 : z ^ (τ + 1) = z ^ τ - (γ : ℂ) := by linear_combination h0
        calc z ^ (m + τ + 1) = z ^ m * z ^ (τ + 1) := by rw [← pow_add]; ring_nf
          _ = z ^ m * (z ^ τ - (γ : ℂ)) := by rw [h1]
          _ = z ^ (m + τ) - (γ : ℂ) * z ^ m := by rw [mul_sub, ← pow_add]; ring
      rw [hrec]
      simp

private lemma norm_lt_one_of_allConverge (τ : ℕ) (γ : ℝ) (hconv : AllConverge τ γ)
    {z : ℂ} (hz : (charPoly τ γ).IsRoot z) : ‖z‖ < 1 := by
  have hre : Tendsto (fun n => (z ^ n).re) atTop (𝓝 0) := by
    have hfun : traj τ γ (fun k => (z ^ (k : ℕ)).re) = fun n => (z ^ n).re := funext (traj_re_pow τ γ hz)
    rw [← hfun]
    exact hconv (fun k => (z ^ (k : ℕ)).re)
  have him : Tendsto (fun n => (z ^ n).im) atTop (𝓝 0) := by
    have hfun : traj τ γ (fun k => (z ^ (k : ℕ)).im) = fun n => (z ^ n).im := funext (traj_im_pow τ γ hz)
    rw [← hfun]
    exact hconv (fun k => (z ^ (k : ℕ)).im)
  have hnorm_sq : Tendsto (fun n => ‖z‖ ^ (2 * n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (z ^ n).re ^ 2 + (z ^ n).im ^ 2) atTop (𝓝 (0 ^ 2 + 0 ^ 2)) :=
      (hre.pow 2).add (him.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    refine h1.congr fun n => ?_
    have hns : (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = ‖z ^ n‖ ^ 2 := by
      have h2 := Complex.normSq_eq_norm_sq (z ^ n)
      rw [Complex.normSq_apply] at h2
      nlinarith
    rw [hns, norm_pow, ← pow_mul, mul_comm]
  by_contra hge
  push Not at hge
  have hge1 : ∀ n, (1 : ℝ) ≤ ‖z‖ ^ (2 * n) := fun n => one_le_pow₀ hge
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_sq (Eventually.of_forall hge1)
  linarith

/-- Iterated linear shift operator `∏_{r ∈ L} (S - r I)` acting on complex sequences. -/
private def applyFactors : List ℂ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], u => u
  | r :: rs, u => fun n => applyFactors rs u (n + 1) - r * applyFactors rs u n

/-- Polynomial shift operator `(∑ c_k S^k) u` evaluated at index `n`. -/
private noncomputable def evalShift (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ p.support, p.coeff k * u (n + k)

private lemma evalShift_eq_sum_of_subset {p : ℂ[X]} {s : Finset ℕ} (hs : p.support ⊆ s)
    (u : ℕ → ℂ) (n : ℕ) :
    evalShift p u n = ∑ k ∈ s, p.coeff k * u (n + k) := by
  unfold evalShift
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

private lemma evalShift_one (u : ℕ → ℂ) (n : ℕ) : evalShift 1 u n = u n := by
  rw [evalShift_eq_sum_of_subset (s := {0})]
  · simp
  · intro k hk
    rw [Finset.mem_singleton]
    by_contra h0
    exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_one, h0]) hk

private lemma evalShift_add (q1 q2 : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (q1 + q2) u n = evalShift q1 u n + evalShift q2 u n := by
  let s := q1.support ∪ q2.support
  rw [evalShift_eq_sum_of_subset (s := s) (Polynomial.support_add),
      evalShift_eq_sum_of_subset (s := s) Finset.subset_union_left,
      evalShift_eq_sum_of_subset (s := s) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, add_mul]

private lemma evalShift_neg (q : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (-q) u n = -evalShift q u n := by
  have h0 : evalShift (q + (-q)) u n = 0 := by simp [evalShift]
  rw [evalShift_add] at h0
  linear_combination h0

private lemma evalShift_X_sub_C_mul (r : ℂ) (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift ((X - C r) * p) u n = evalShift p u (n + 1) - r * evalShift p u n := by
  rw [sub_mul, sub_eq_add_neg, evalShift_add, evalShift_neg, ← sub_eq_add_neg]
  have hXp : evalShift (X * p) u n = evalShift p u (n + 1) := by
    have hsub : (X * p).support ⊆ p.support.image (· + 1) := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk
      cases k with
      | zero => simp at hk
      | succ m =>
        rw [Polynomial.coeff_X_mul] at hk
        exact Finset.mem_image.mpr ⟨m, Polynomial.mem_support_iff.mpr hk, rfl⟩
    rw [evalShift_eq_sum_of_subset hsub, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    unfold evalShift
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_X_mul]
    have hidx : n + (k + 1) = n + 1 + k := by omega
    rw [hidx]
  have hCrp : evalShift (C r * p) u n = r * evalShift p u n := by
    have hsub : (C r * p).support ⊆ p.support := by
      intro k hk
      rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk
      exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hk)
    rw [evalShift_eq_sum_of_subset hsub]
    unfold evalShift
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, mul_assoc]
  rw [hXp, hCrp]

private lemma applyFactors_eq_evalShift (L : List ℂ) (u : ℕ → ℂ) (n : ℕ) :
    applyFactors L u n = evalShift (L.map (fun r => X - C r)).prod u n := by
  induction L generalizing n with
  | nil => simp [applyFactors, evalShift_one]
  | cons r rs ih =>
    simp only [applyFactors, List.map_cons, List.prod_cons]
    rw [evalShift_X_sub_C_mul, ih (n + 1), ih n]

private lemma evalShift_charPoly (τ : ℕ) (γ : ℝ) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (charPoly τ γ) u n = u (n + τ + 1) - u (n + τ) + (γ : ℂ) * u n := by
  unfold charPoly
  rw [sub_eq_add_neg, evalShift_add, evalShift_add, evalShift_neg]
  have hpow : ∀ k : ℕ, evalShift (X ^ k : ℂ[X]) u n = u (n + k) := by
    intro k
    rw [evalShift_eq_sum_of_subset (s := {k})]
    · simp
    · intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_X_pow, hne]) hj
  have hC : evalShift (C (γ : ℂ)) u n = (γ : ℂ) * u n := by
    rw [evalShift_eq_sum_of_subset (s := {0})]
    · simp
    · intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_C, hne]) hj
  rw [hpow (τ + 1), hpow τ, hC]
  have hidx : n + (τ + 1) = n + τ + 1 := by omega
  rw [hidx]
  ring

private lemma tendsto_zero_of_shift_sub_mul {r : ℂ} (hr : ‖r‖ < 1) {v : ℕ → ℂ}
    (hd : Tendsto (fun n => v (n + 1) - r * v n) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hd ⊢
  intro ε hε
  have hq : 0 ≤ ‖r‖ := norm_nonneg r
  have h1q : 0 < 1 - ‖r‖ := sub_pos.mpr hr
  have hδ : 0 < ε * (1 - ‖r‖) / 2 := by positivity
  obtain ⟨N, hN⟩ := hd (ε * (1 - ‖r‖) / 2) hδ
  have hstep : ∀ k : ℕ, ‖v (N + k)‖ ≤ ‖r‖ ^ k * ‖v N‖ + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hd_k : ‖v (N + k + 1) - r * v (N + k)‖ < ε * (1 - ‖r‖) / 2 := by
        simpa [dist_zero_right] using hN (N + k) (Nat.le_add_right N k)
      have htri : ‖v (N + (k + 1))‖ ≤ ‖r‖ * ‖v (N + k)‖ + ‖v (N + k + 1) - r * v (N + k)‖ := by
        have hsplit : v (N + (k + 1)) = r * v (N + k) + (v (N + k + 1) - r * v (N + k)) := by
          have : N + (k + 1) = N + k + 1 := by omega
          rw [this]; ring
        calc ‖v (N + (k + 1))‖
            ≤ ‖r * v (N + k)‖ + ‖v (N + k + 1) - r * v (N + k)‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ = ‖r‖ * ‖v (N + k)‖ + ‖v (N + k + 1) - r * v (N + k)‖ := by rw [norm_mul]
      have hmul : ‖r‖ * ‖v (N + k)‖ ≤ ‖r‖ ^ (k + 1) * ‖v N‖ + ‖r‖ * (ε / 2) := by
        calc ‖r‖ * ‖v (N + k)‖
            ≤ ‖r‖ * (‖r‖ ^ k * ‖v N‖ + ε / 2) := mul_le_mul_of_nonneg_left ih hq
          _ = ‖r‖ ^ (k + 1) * ‖v N‖ + ‖r‖ * (ε / 2) := by rw [pow_succ']; ring
      linarith
  have hpow_lim : Tendsto (fun k => ‖r‖ ^ k * ‖v N‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hr).mul_const ‖v N‖
  rw [Metric.tendsto_atTop] at hpow_lim
  obtain ⟨K, hK⟩ := hpow_lim (ε / 2) (by linarith)
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have hk : K ≤ k := by omega
  have h1 : ‖r‖ ^ k * ‖v N‖ < ε / 2 := by
    have h2 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact h2
  rw [dist_zero_right]
  linarith [hstep k]

private lemma tendsto_zero_of_applyFactors_zero (L : List ℂ) (hL : ∀ r ∈ L, ‖r‖ < 1)
    {u : ℕ → ℂ} (h0 : Tendsto (applyFactors L u) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  induction L with
  | nil => exact h0
  | cons r rs ih =>
    have hr : ‖r‖ < 1 := hL r (by simp)
    have hrs : ∀ s ∈ rs, ‖s‖ < 1 := fun s hs => hL s (by simp [hs])
    exact ih hrs (tendsto_zero_of_shift_sub_mul hr h0)

private lemma allConverge_of_norm_lt_one (τ : ℕ) (γ : ℝ)
    (hroots : ∀ z : ℂ, (charPoly τ γ).IsRoot z → ‖z‖ < 1) :
    AllConverge τ γ := by
  intro init
  let u : ℕ → ℂ := fun n => (traj τ γ init n : ℂ)
  let L : List ℂ := (charPoly τ γ).roots.toList
  have hprod : charPoly τ γ = (L.map (fun r => X - C r)).prod := by
    rw [charPoly_eq_prod_roots]
    have h1 : (L.map (fun r => X - C r)).prod =
        (((L : Multiset ℂ).map (fun r => X - C r))).prod := by
      simp [Multiset.prod_coe]
    rw [h1, Multiset.coe_toList]
  have happly : applyFactors L u = fun _ => 0 := by
    funext n
    rw [applyFactors_eq_evalShift, ← hprod, evalShift_charPoly]
    have hstep := traj_step τ γ init n
    have hcast : (traj τ γ init (n + τ + 1) : ℂ) =
        (traj τ γ init (n + τ) : ℂ) - (γ : ℂ) * (traj τ γ init n : ℂ) := by
      exact_mod_cast hstep
    simp only [u]
    linear_combination hcast
  have hL : ∀ r ∈ L, ‖r‖ < 1 := by
    intro r hr
    exact hroots r ((Polynomial.mem_roots (charPoly_ne_zero τ γ)).mp (Multiset.mem_toList.mp hr))
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_applyFactors_zero L hL (by rw [happly]; exact tendsto_const_nhds)
  have hre : Tendsto (fun n => (u n).re) atTop (𝓝 (0 : ℂ).re) :=
    (Complex.continuous_re.tendsto 0).comp hu
  simpa [u] using hre

private lemma allConverge_iff_roots_lt_one (τ : ℕ) (γ : ℝ) :
    AllConverge τ γ ↔ ∀ z : ℂ, (charPoly τ γ).IsRoot z → ‖z‖ < 1 :=
  ⟨fun h _ hz => norm_lt_one_of_allConverge τ γ h hz, allConverge_of_norm_lt_one τ γ⟩

/-! No.No.No. Section 4: Exact Root-Modulus Threshold for `charPoly` -/

private lemma arg_pos_of_im_pos' {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hne)
  by_contra hle
  push Not at hle
  have hsin_le : Real.sin z.arg ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
  linarith

private lemma arg_lt_pi_of_im_pos' {z : ℂ} (hz : 0 < z.im) : z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hne)
  refine lt_of_le_of_ne (Complex.arg_le_pi z) fun heq => ?_
  rw [heq, Real.sin_pi] at hsin
  linarith

private lemma gamma_ge_of_root_norm_ge_one (τ : ℕ) {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hz : (charPoly τ γ).IsRoot z) (hnorm : 1 ≤ ‖z‖) :
    2 * Real.sin (Real.pi / (4 * τ + 2)) ≤ γ := by
  have heq : z ^ τ * (z - 1) = -(γ : ℂ) := by
    have h0 : z ^ (τ + 1) - z ^ τ + (γ : ℂ) = 0 := by
      simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
    linear_combination h0
  have hγ_norm : γ = ‖z‖ ^ τ * ‖z - 1‖ := by
    have h1 := congrArg norm heq
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hγ.le] at h1
    exact h1.symm
  -- Case 1: z is real
  by_cases him0 : z.im = 0
  · have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hre_ne_pos : ¬ (0 ≤ z.re) := by
      intro hpos
      have hge1 : 1 ≤ z.re := by
        rw [hz_real, Complex.norm_real, Real.norm_of_nonneg hpos] at hnorm
        exact hnorm
      have h0 : z.re ^ τ * (z.re - 1) = -γ := by
        have h1 := congrArg Complex.re heq
        rw [hz_real] at h1
        norm_cast at h1
      have hnn : 0 ≤ z.re ^ τ * (z.re - 1) := by nlinarith [pow_nonneg hpos τ]
      linarith
    push Not at hre_ne_pos
    have hle_neg1 : z.re ≤ -1 := by
      rw [hz_real, Complex.norm_real, Real.norm_of_nonpos hre_ne_pos.le] at hnorm
      linarith
    have hsub2 : 2 ≤ ‖z - 1‖ := by
      rw [hz_real]
      have hneg : z.re - 1 ≤ 0 := by linarith
      have : ((z.re : ℂ) - 1) = ((z.re - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonpos hneg]
      linarith
    have hsin1 : Real.sin (Real.pi / (4 * τ + 2)) ≤ 1 := Real.sin_le_one _
    have hpow1 : 1 ≤ ‖z‖ ^ τ := one_le_pow₀ hnorm
    nlinarith
  -- Case 2: z is non-real; WLOG z.im > 0 by conjugation
  · wlog him_pos : 0 < z.im generalizing z
    · have him_neg : z.im < 0 := lt_of_le_of_ne (not_lt.mp him_pos) him0
      let z' : ℂ := starRingEnd ℂ z
      have hz' : (charPoly τ γ).IsRoot z' := by
        rw [Polynomial.IsRoot.def, charPoly_eval]
        have h0 : z ^ (τ + 1) - z ^ τ + (γ : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
        have hconj := congrArg (starRingEnd ℂ) h0
        simp only [map_add, map_sub, map_pow, Complex.conj_ofReal, map_zero] at hconj
        exact hconj
      have hnorm' : 1 ≤ ‖z'‖ := by simpa [z'] using hnorm
      have heq' : z' ^ τ * (z' - 1) = -(γ : ℂ) := by
        have h0 : z' ^ (τ + 1) - z' ^ τ + (γ : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz'
        linear_combination h0
      have hγ_norm' : γ = ‖z'‖ ^ τ * ‖z' - 1‖ := by
        have h1 := congrArg norm heq'
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hγ.le] at h1
        exact h1.symm
      exact this hz' hnorm' heq' hγ_norm' (by simp [z', him_neg.ne]) (by simp [z', him_neg])
    -- Now 0 < z.im and 1 ≤ ‖z‖.
    let r : ℝ := ‖z‖
    let θ : ℝ := z.arg
    have hθ_pos : 0 < θ := arg_pos_of_im_pos' him_pos
    have hθ_lt : θ < Real.pi := arg_lt_pi_of_im_pos' him_pos
    have hz_polar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    let w : ℂ := (r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
    have hz_sub : z - 1 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * w := by
      simp only [w, mul_sub, ← Complex.exp_add]
      have h1 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I := by push_cast; ring
      have h2 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [mul_left_comm, ← Complex.exp_add, h1, h2, Complex.exp_zero, hz_polar]
    have hw_re : w.re = (r - 1) * Real.cos (θ / 2) := by
      simp only [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have hw_im : w.im = (r + 1) * Real.sin (θ / 2) := by
      simp only [w, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hw_re_nn : 0 ≤ w.re := by rw [hw_re]; exact mul_nonneg (by linarith) hcos_pos.le
    have hw_im_pos : 0 < w.im := by rw [hw_im]; exact mul_pos (by linarith) hsin_pos
    have hw_norm_ge : 2 * Real.sin (θ / 2) ≤ ‖w‖ := by
      have h1 : w.im ≤ ‖w‖ := Complex.im_le_norm w
      rw [hw_im] at h1
      nlinarith
    have hw_norm_eq : ‖z - 1‖ = ‖w‖ := by
      rw [hz_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    let φ : ℝ := w.arg
    have hφ_pos : 0 < φ := arg_pos_of_im_pos' hw_im_pos
    have hφ_le : φ ≤ Real.pi / 2 := by
      have h1 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hw_re_nn)
      exact h1
    have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    -- Express z^τ * (z - 1) in polar form
    have hprod_polar : z ^ τ * (z - 1) =
        ((r ^ τ * ‖w‖ : ℝ) : ℂ) *
          Complex.exp (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_sub, hz_polar, mul_pow, ← Complex.exp_nat_mul, hw_polar, ← Complex.ofReal_pow]
      have h1 : (((r ^ τ : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * ((θ : ℂ) * Complex.I))) *
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            ((‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          (((r ^ τ : ℝ) : ℂ) * (‖w‖ : ℂ)) *
            (Complex.exp ((τ : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((φ : ℂ) * Complex.I)) := by ring
      rw [h1, ← Complex.ofReal_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply congrArg Complex.exp
      push_cast
      ring
    have hmod_eq : r ^ τ * ‖w‖ = γ := by
      rw [← hw_norm_eq]; exact hγ_norm.symm
    have hexp_eq : Complex.exp (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      have hneg_gamma : -(γ : ℂ) = (γ : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        rw [Complex.exp_pi_mul_I]; ring
      rw [hprod_polar, hmod_eq, hneg_gamma] at heq
      have hγ_ne : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
      exact mul_left_cancel₀ hγ_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk_real : ((τ : ℝ) + 1 / 2) * θ + φ = Real.pi + (k : ℝ) * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have h1 : (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ)) * Complex.I =
          (((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
        have hk' := hk
        push_cast at hk' ⊢
        linear_combination hk'
      have h2 := mul_right_cancel₀ hI h1
      exact_mod_cast h2
    have hangle_pos : 0 < ((τ : ℝ) + 1 / 2) * θ + φ := by positivity
    have hk_nn : (0 : ℤ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hangle_ge : Real.pi ≤ ((τ : ℝ) + 1 / 2) * θ + φ := by
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hθ_ge : Real.pi / (4 * (τ : ℝ) + 2) ≤ θ / 2 := by
      have hden : 0 < 4 * (τ : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hden]
      linarith
    have hsin_le : Real.sin (Real.pi / (4 * (τ : ℝ) + 2)) ≤ Real.sin (θ / 2) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ (by linarith) hθ_ge
      have hpos : 0 < Real.pi / (4 * (τ : ℝ) + 2) := by positivity
      linarith
    have hpow1 : 1 ≤ r ^ τ := one_le_pow₀ hnorm
    rw [← hmod_eq]
    nlinarith

private noncomputable def rBranch (τ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((τ : ℝ) * θ) / Real.sin (((τ : ℝ) + 1) * θ)

private noncomputable def gammaBranch (τ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ / Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)

private lemma sin_succ_pos_and_le {τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ}
    (hlo : Real.pi / (2 * (τ : ℝ) + 1) ≤ θ) (hhi : θ < Real.pi / ((τ : ℝ) + 1)) :
    0 < Real.sin (((τ : ℝ) + 1) * θ) ∧ Real.sin (((τ : ℝ) + 1) * θ) ≤ Real.sin ((τ : ℝ) * θ) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hlo
  have h1 : ((τ : ℝ) + 1) * θ < Real.pi := by
    have hden : 0 < (τ : ℝ) + 1 := by positivity
    exact (lt_div_iff₀' hden).mp hhi
  have hpos : 0 < Real.sin (((τ : ℝ) + 1) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) h1
  refine ⟨hpos, ?_⟩
  have hdiff : Real.sin ((τ : ℝ) * θ) - Real.sin (((τ : ℝ) + 1) * θ) =
      -2 * Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) * Real.sin (θ / 2) := by
    have hsub := Real.sin_sub_sin ((τ : ℝ) * θ) (((τ : ℝ) + 1) * θ)
    have h1' : ((τ : ℝ) * θ - ((τ : ℝ) + 1) * θ) / 2 = -(θ / 2) := by ring
    have h2' : ((τ : ℝ) * θ + ((τ : ℝ) + 1) * θ) / 2 = ((2 * (τ : ℝ) + 1) * θ) / 2 := by ring
    rw [h1', h2', Real.sin_neg] at hsub
    linarith
  have hsin_half : 0 < Real.sin (θ / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
    have : θ < Real.pi := lt_of_lt_of_le hhi (div_le_self Real.pi_pos.le (by linarith))
    linarith
  have hcos_le : Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) ≤ 0 := by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · have hden : 0 < 2 * (τ : ℝ) + 1 := by positivity
      have h2 := (div_le_iff₀ hden).mp hlo
      linarith
    · have hlt2 : (2 * (τ : ℝ) + 1) * θ < 2 * (((τ : ℝ) + 1) * θ) := by nlinarith
      linarith [Real.pi_pos]
  nlinarith

private lemma branch_is_root {τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ}
    (hlo : Real.pi / (2 * (τ : ℝ) + 1) ≤ θ) (hhi : θ < Real.pi / ((τ : ℝ) + 1)) :
    (charPoly τ (gammaBranch τ θ)).IsRoot ((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hsin_pos : 0 < Real.sin (((τ : ℝ) + 1) * θ) := (sin_succ_pos_and_le hτ hlo hhi).1
  have hsin_ne : Real.sin (((τ : ℝ) + 1) * θ) ≠ 0 := hsin_pos.ne'
  rw [Polynomial.IsRoot.def, charPoly_eval]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
    have hpow_re : ∀ k : ℕ, (((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re =
        (rBranch τ θ) ^ k * Real.cos ((k : ℝ) * θ) := by
      intro k
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hpow_re (τ + 1), hpow_re τ]
    have hcast : ((τ + 1 : ℕ) : ℝ) = (τ : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have htrig : Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
        Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) = -Real.sin θ := by
      have h1 := Real.sin_sub ((τ : ℝ) * θ) (((τ : ℝ) + 1) * θ)
      have h2 : (τ : ℝ) * θ - ((τ : ℝ) + 1) * θ = -θ := by ring
      rw [h2, Real.sin_neg] at h1
      linarith
    have hsum0 : Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
        Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) + Real.sin θ = 0 := by linarith
    have hfactor :
        rBranch τ θ ^ (τ + 1) * Real.cos (((τ : ℝ) + 1) * θ) -
          rBranch τ θ ^ τ * Real.cos ((τ : ℝ) * θ) + gammaBranch τ θ =
        (Real.sin ((τ : ℝ) * θ) ^ τ / Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) *
          (Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
            Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) + Real.sin θ) := by
      unfold rBranch gammaBranch
      rw [div_pow, div_pow, pow_succ (Real.sin ((τ : ℝ) * θ)) τ,
        pow_succ (Real.sin (((τ : ℝ) + 1) * θ)) τ]
      have h1 : Real.sin ((τ : ℝ) * θ) ^ τ / Real.sin (((τ : ℝ) + 1) * θ) ^ τ =
          Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin (((τ : ℝ) + 1) * θ) /
            (Real.sin (((τ : ℝ) + 1) * θ) ^ τ * Real.sin (((τ : ℝ) + 1) * θ)) :=
        (mul_div_mul_right _ _ hsin_ne).symm
      rw [h1]
      ring
    rw [hfactor, hsum0, mul_zero]
  · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, Complex.zero_im]
    have hpow_im : ∀ k : ℕ, (((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im =
        (rBranch τ θ) ^ k * Real.sin ((k : ℝ) * θ) := by
      intro k
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    rw [hpow_im (τ + 1), hpow_im τ]
    have hcast : ((τ + 1 : ℕ) : ℝ) = (τ : ℝ) + 1 := by push_cast; rfl
    rw [hcast, pow_succ, mul_assoc]
    have hcancel : rBranch τ θ * Real.sin (((τ : ℝ) + 1) * θ) = Real.sin ((τ : ℝ) * θ) := by
      unfold rBranch
      exact div_mul_cancel₀ _ hsin_ne
    rw [hcancel, sub_self]

private lemma gammaBranch_at_theta0 {τ : ℕ} (hτ : 1 ≤ τ) :
    gammaBranch τ (Real.pi / (2 * (τ : ℝ) + 1)) = 2 * Real.sin (Real.pi / (4 * (τ : ℝ) + 2)) := by
  let θ0 : ℝ := Real.pi / (2 * (τ : ℝ) + 1)
  have hden : 2 * (τ : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ((τ : ℝ) + 1) * θ0 = Real.pi - (τ : ℝ) * θ0 := by
    simp only [θ0]; field_simp [hden]; ring
  have hsin_eq : Real.sin (((τ : ℝ) + 1) * θ0) = Real.sin ((τ : ℝ) * θ0) := by
    rw [hsum, Real.sin_pi_sub]
  have hsin_cos : Real.sin ((τ : ℝ) * θ0) = Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    have harg : (τ : ℝ) * θ0 = Real.pi / 2 - Real.pi / (4 * (τ : ℝ) + 2) := by
      simp only [θ0]; field_simp [hden]; ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hcos_pos : 0 < Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / (4 * (τ : ℝ) + 2) := by positivity
      linarith [Real.pi_pos]
    · have h1 : (2 : ℝ) < 4 * (τ : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
        linarith
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h1
  have hsin_ne : Real.sin ((τ : ℝ) * θ0) ≠ 0 := by rw [hsin_cos]; exact hcos_pos.ne'
  have hdouble : Real.sin θ0 =
      2 * Real.sin (Real.pi / (4 * (τ : ℝ) + 2)) * Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    have harg : θ0 = 2 * (Real.pi / (4 * (τ : ℝ) + 2)) := by
      simp only [θ0]; field_simp [hden]; ring
    rw [harg, Real.sin_two_mul]
  unfold gammaBranch
  change Real.sin ((τ : ℝ) * θ0) ^ τ * Real.sin θ0 / Real.sin (((τ : ℝ) + 1) * θ0) ^ (τ + 1) = _
  rw [hsin_eq, pow_succ, hdouble, hsin_cos]
  have hcos_ne : Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) ≠ 0 := hcos_pos.ne'
  field_simp [hcos_ne]

private lemma exists_root_norm_ge_one_of_gamma_ge (τ : ℕ) {γ : ℝ}
    (hγ : 2 * Real.sin (Real.pi / (4 * τ + 2)) ≤ γ) :
    ∃ z : ℂ, (charPoly τ γ).IsRoot z ∧ 1 ≤ ‖z‖ := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hgc : 2 * Real.sin (Real.pi / (4 * (0 : ℕ) + 2)) = 2 := by
      norm_num [Real.sin_pi_div_two]
    rw [hgc] at hγ
    refine ⟨((1 - γ : ℝ) : ℂ), ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, charPoly_eval]
      push_cast; ring
    · rw [Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      linarith
  · have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
    let θ0 : ℝ := Real.pi / (2 * (τ : ℝ) + 1)
    let θmax : ℝ := Real.pi / ((τ : ℝ) + 1)
    have hθ0_lt : θ0 < θmax := by
      refine div_lt_div_of_pos_left Real.pi_pos (by positivity) ?_
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      linarith
    -- Show gammaBranch τ θ → +∞ as θ → θmax⁻, so ∃ θ1 ∈ (θ0, θmax) with γ ≤ gammaBranch τ θ1
    have hlim_num : Tendsto (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ)
        (𝓝[<] θmax) (𝓝 (Real.sin ((τ : ℝ) * θmax) ^ τ * Real.sin θmax)) := by
      have hc : Continuous (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ) := by fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnum_pos : 0 < Real.sin ((τ : ℝ) * θmax) ^ τ * Real.sin θmax := by
      have h1 : 0 < Real.sin θmax := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hlt : (1 : ℝ) < (τ : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
          linarith
        exact div_lt_self Real.pi_pos hlt
      have h2 : Real.sin ((τ : ℝ) * θmax) = Real.sin θmax := by
        have harg : (τ : ℝ) * θmax = Real.pi - θmax := by
          simp only [θmax]; field_simp [(by positivity : (0 : ℝ) < (τ : ℝ) + 1).ne']; ring
        rw [harg, Real.sin_pi_sub]
      rw [h2]
      exact mul_pos (pow_pos h1 τ) h1
    have hlim_den : Tendsto (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1))
        (𝓝[<] θmax) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) := by fun_prop
        have hval : Real.sin (((τ : ℝ) + 1) * θmax) ^ (τ + 1) = 0 := by
          have harg : ((τ : ℝ) + 1) * θmax = Real.pi := by
            simp only [θmax]; field_simp [(by positivity : (0 : ℝ) < (τ : ℝ) + 1).ne']
          rw [harg, Real.sin_pi, zero_pow (Nat.succ_ne_zero τ)]
        have ht : Tendsto (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) (𝓝[<] θmax)
            (𝓝 (Real.sin (((τ : ℝ) + 1) * θmax) ^ (τ + 1))) :=
          (hc.continuousAt (x := θmax)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [hval] at ht
      · filter_upwards [Ioo_mem_nhdsLT hθ0_lt] with θ hθ
        exact pow_pos (sin_succ_pos_and_le hτ hθ.1.le hθ.2).1 (τ + 1)
    have hlim_top : Tendsto (gammaBranch τ) (𝓝[<] θmax) atTop := by
      have hinv : Tendsto (fun θ => (Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1))⁻¹)
          (𝓝[<] θmax) atTop :=
        tendsto_inv_nhdsGT_zero.comp hlim_den
      have hm := hlim_num.pos_mul_atTop hnum_pos hinv
      refine hm.congr fun θ => ?_
      simp [gammaBranch, div_eq_mul_inv]
    have hev : ∀ᶠ θ in 𝓝[<] θmax, θ ∈ Set.Ioo θ0 θmax ∧ γ ≤ gammaBranch τ θ :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hθ0_lt) (hlim_top.eventually (eventually_ge_atTop γ))
    obtain ⟨θ1, hθ1_mem, hθ1_ge⟩ := hev.exists
    have hcont : ContinuousOn (gammaBranch τ) (Set.Icc θ0 θ1) := by
      unfold gammaBranch
      have hc1 : Continuous (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow τ).mul Real.continuous_sin
      have hc2 : Continuous (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (τ + 1)
      refine ContinuousOn.div hc1.continuousOn hc2.continuousOn ?_
      intro θ hθ
      exact (pow_pos (sin_succ_pos_and_le hτ hθ.1 (lt_of_le_of_lt hθ.2 hθ1_mem.2)).1 (τ + 1)).ne'
    have hγ_mem : γ ∈ Set.Icc (gammaBranch τ θ0) (gammaBranch τ θ1) := by
      refine ⟨?_, hθ1_ge⟩
      rw [gammaBranch_at_theta0 hτ]
      exact_mod_cast hγ
    obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc hθ1_mem.1.le hcont hγ_mem
    have hθ_lt : θ < θmax := lt_of_le_of_lt hθ_Icc.2 hθ1_mem.2
    refine ⟨(rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
    · rw [← hθ_eq]
      exact branch_is_root hτ hθ_Icc.1 hθ_lt
    · have ⟨hpos, hle⟩ := sin_succ_pos_and_le hτ hθ_Icc.1 hθ_lt
      have hr_ge : 1 ≤ rBranch τ θ := (one_le_div hpos).mpr hle
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact hr_ge

theorem goal_true : Goal := by
  intro τ γ hγ
  rw [allConverge_iff_roots_lt_one]
  constructor
  · intro hroots
    by_contra hge
    push Not at hge
    obtain ⟨z, hz, hnorm⟩ := exists_root_norm_ge_one_of_gamma_ge τ hge
    exact not_le.mpr (hroots z hz) hnorm
  · intro hlt z hz
    by_contra hge
    push Not at hge
    have hcontra := gamma_ge_of_root_norm_ge_one τ hγ hz hge
    linarith

end Boundless.Problems.FL.DelayedGD

theorem BR.solution : Boundless.Problems.FL.DelayedGD.Goal :=
  Boundless.Problems.FL.DelayedGD.goal_true
