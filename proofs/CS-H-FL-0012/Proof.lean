import Boundless.Problems.FL.NonconvexLocalSGDFloor
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Boundless.Problems.FL.NonconvexLocalSGDFloor

open MeasureTheory ProbabilityTheory Filter Finset Topology

private lemma resid_eq_sq {m : ℕ} (hm : 1 ≤ m) (L : ℝ) (c : Fin m → ℝ) (x : ℝ) :
    resid L c x = L ^ 2 * (x - xStar c) ^ 2 := by
  unfold resid xStar
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  have hsum : (∑ i : Fin m, L * (x - c i)) = L * ((m : ℝ) * x - ∑ i : Fin m, c i) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hm0]

private lemma fedavg_sub_xStar_step {m : ℕ} (hm : 1 ≤ m) (L η x₀ : ℝ) (c : Fin m → ℝ)
    (ξ : ℕ → Fin m → ℝ) (t : ℕ) :
    fedavg L η x₀ c ξ (t + 1) - xStar c =
      (1 - η * L) * (fedavg L η x₀ c ξ t - xStar c) - (η / m) * ∑ i : Fin m, ξ t i := by
  rw [show fedavg L η x₀ c ξ (t + 1) = fedavg L η x₀ c ξ t - η / m * ∑ i, (L * (fedavg L η x₀ c ξ t - c i) + ξ t i) from rfl]
  unfold xStar
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  have hsum : (∑ i : Fin m, (L * (fedavg L η x₀ c ξ t - c i) + ξ t i)) =
      L * ((m : ℝ) * fedavg L η x₀ c ξ t - ∑ i : Fin m, c i) + ∑ i : Fin m, ξ t i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hm0]
  ring

private lemma fedavg_sub_xStar_closed {m : ℕ} (hm : 1 ≤ m) (L η x₀ : ℝ) (c : Fin m → ℝ)
    (ξ : ℕ → Fin m → ℝ) (t : ℕ) :
    fedavg L η x₀ c ξ t - xStar c =
      (1 - η * L) ^ t * (x₀ - xStar c) -
        (η / m) * ∑ s ∈ Finset.range t, (1 - η * L) ^ (t - 1 - s) * ∑ i : Fin m, ξ s i := by
  induction t with
  | zero =>
    simp [fedavg]
  | succ t ih =>
    rw [fedavg_sub_xStar_step hm L η x₀ c ξ t, ih]
    rw [Finset.sum_range_succ]
    have hpow : ∀ s ∈ Finset.range t,
        (1 - η * L) * ((1 - η * L) ^ (t - 1 - s) * ∑ i : Fin m, ξ s i) =
          (1 - η * L) ^ (t + 1 - 1 - s) * ∑ i : Fin m, ξ s i := by
      intro s hs
      have hst : s < t := Finset.mem_range.mp hs
      have hexp : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hmul_sum :
        (1 - η * L) * ∑ s ∈ Finset.range t, (1 - η * L) ^ (t - 1 - s) * ∑ i : Fin m, ξ s i =
          ∑ s ∈ Finset.range t, (1 - η * L) ^ (t + 1 - 1 - s) * ∑ i : Fin m, ξ s i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hpow
    have hlast : t + 1 - 1 - t = 0 := by omega
    rw [hlast, pow_zero, one_mul]
    calc
      (1 - η * L) * ((1 - η * L) ^ t * (x₀ - xStar c) -
          η / m * ∑ s ∈ Finset.range t, (1 - η * L) ^ (t - 1 - s) * ∑ i : Fin m, ξ s i) -
          η / m * ∑ i : Fin m, ξ t i
        = (1 - η * L) ^ (t + 1) * (x₀ - xStar c) -
            η / m * ((1 - η * L) *
              ∑ s ∈ Finset.range t, (1 - η * L) ^ (t - 1 - s) * ∑ i : Fin m, ξ s i) -
            η / m * ∑ i : Fin m, ξ t i := by
          rw [pow_succ']; ring
      _ = (1 - η * L) ^ (t + 1) * (x₀ - xStar c) -
            η / m * ((∑ s ∈ Finset.range t, (1 - η * L) ^ (t + 1 - 1 - s) * ∑ i : Fin m, ξ s i) +
              ∑ i : Fin m, ξ t i) := by
          rw [hmul_sum]; ring

private lemma integral_xi_mul_xi_eq_zero {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (ξ : ℕ → Fin m → Ω → ℝ) (σ2 : ℝ) (hN : NoiseOK P ξ σ2)
    (p q : ℕ × Fin m) (hpq : p ≠ q) :
    ∫ ω, ξ p.1 p.2 ω * ξ q.1 q.2 ω ∂P = 0 := by
  have hind : IndepFun (ξ p.1 p.2) (ξ q.1 q.2) P := hN.1.indepFun hpq
  have hp_int : Integrable (ξ p.1 p.2) P := (hN.2.1 p.1 p.2).integrable one_le_two
  have hq_int : Integrable (ξ q.1 q.2) P := (hN.2.1 q.1 q.2).integrable one_le_two
  have hmul : ∫ ω, ξ p.1 p.2 ω * ξ q.1 q.2 ω ∂P =
      (∫ ω, ξ p.1 p.2 ω ∂P) * (∫ ω, ξ q.1 q.2 ω ∂P) :=
    hind.integral_fun_mul_eq_mul_integral hp_int.aestronglyMeasurable hq_int.aestronglyMeasurable
  rw [hmul, hN.2.2.1 p.1 p.2, zero_mul]

private lemma integrable_finset_sum_aux {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    simpa [Finset.sum_insert ha, Pi.add_def] using hadd

private lemma integral_finset_sum_aux {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_aux P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_aux {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, MemLp (f i) 2 P) :
    MemLp (fun ω => ∑ i ∈ S, f i ω) 2 P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    simpa [Finset.sum_insert ha, Pi.add_def] using hadd

private lemma integral_weighted_sum_sq {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (ξ : ℕ → Fin m → Ω → ℝ) (σ2 : ℝ) (hN : NoiseOK P ξ σ2)
    (S : Finset (ℕ × Fin m)) (w : ℕ × Fin m → ℝ) :
    ∫ ω, (∑ p ∈ S, w p * ξ p.1 p.2 ω) ^ 2 ∂P = ∑ p ∈ S, (w p) ^ 2 * σ2 := by
  have hterm_int : ∀ p q : ℕ × Fin m,
      Integrable (fun ω => (w p * ξ p.1 p.2 ω) * (w q * ξ q.1 q.2 ω)) P := by
    intro p q
    have hp : MemLp (fun ω => w p * ξ p.1 p.2 ω) 2 P := (hN.2.1 p.1 p.2).const_mul (w p)
    have hq : MemLp (fun ω => w q * ξ q.1 q.2 ω) 2 P := (hN.2.1 q.1 q.2).const_mul (w q)
    exact hp.integrable_mul hq
  have hsq : ∀ ω, (∑ p ∈ S, w p * ξ p.1 p.2 ω) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (w p * ξ p.1 p.2 ω) * (w q * ξ q.1 q.2 ω) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finset_sum_aux P S _ (fun p _ => integrable_finset_sum_aux P S _ (fun q _ => hterm_int p q))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_finset_sum_aux P S _ (fun q _ => hterm_int p q)]
  rw [Finset.sum_eq_single p]
  · have hrew : (fun ω => (w p * ξ p.1 p.2 ω) * (w p * ξ p.1 p.2 ω)) =
        (fun ω => (w p) ^ 2 * (ξ p.1 p.2 ω) ^ 2) := by
      ext ω; ring
    rw [hrew, integral_const_mul, hN.2.2.2 p.1 p.2]
  · intro q _ hqp
    have hrew : (fun ω => (w p * ξ p.1 p.2 ω) * (w q * ξ q.1 q.2 ω)) =
        (fun ω => (w p * w q) * (ξ p.1 p.2 ω * ξ q.1 q.2 ω)) := by
      ext ω; ring
    rw [hrew, integral_const_mul, integral_xi_mul_xi_eq_zero P ξ σ2 hN p q hqp.symm, mul_zero]
  · intro hnot; exact absurd hp hnot

private lemma geom_sum_sq (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2) (t : ℕ) :
    ∑ s ∈ Finset.range t, ((1 - θ) ^ (t - 1 - s)) ^ 2 =
      (1 - (1 - θ) ^ (2 * t)) / (θ * (2 - θ)) := by
  have hden : θ * (2 - θ) ≠ 0 := by nlinarith
  have h1 : 1 - (1 - θ) ^ 2 = θ * (2 - θ) := by ring
  have hsum_eq : ∑ s ∈ Finset.range t, ((1 - θ) ^ (t - 1 - s)) ^ 2 =
      ∑ k ∈ Finset.range t, ((1 - θ) ^ 2) ^ k := by
    have hrev := Finset.sum_range_reflect (fun k => ((1 - θ) ^ 2) ^ k) t
    rw [← hrev]
    apply Finset.sum_congr rfl
    intro s _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsum_eq]
  have hgeom : (∑ k ∈ Finset.range t, ((1 - θ) ^ 2) ^ k) * (1 - (1 - θ) ^ 2) =
      1 - ((1 - θ) ^ 2) ^ t := by
    have := geom_sum_mul ((1 - θ) ^ 2) t
    linarith
  have hpow2 : ((1 - θ) ^ 2) ^ t = (1 - θ) ^ (2 * t) := by rw [← pow_mul]
  rw [h1, hpow2] at hgeom
  rw [eq_div_iff hden]
  exact hgeom

/-- Complete proof of `Goal`: exact expected stationarity residual identity for all `t`. -/
theorem goal_proved : Goal := by
  intro Ω _ P _ m L η σ2 x₀ c ξ hm hL hσ2 hθ0 hθ2 hN t
  unfold expResid
  have hres : ∀ ω, resid L c (fedavg L η x₀ c (fun s i => ξ s i ω) t) =
      L ^ 2 * (fedavg L η x₀ c (fun s i => ξ s i ω) t - xStar c) ^ 2 := fun ω =>
    resid_eq_sq hm L c _
  simp_rw [hres, integral_const_mul]
  let a : ℝ := (1 - η * L) ^ t * (x₀ - xStar c)
  let S : Finset (ℕ × Fin m) := Finset.range t ×ˢ Finset.univ
  let w : ℕ × Fin m → ℝ := fun p => (η / m) * (1 - η * L) ^ (t - 1 - p.1)
  have herr : ∀ ω, fedavg L η x₀ c (fun s i => ξ s i ω) t - xStar c =
      a - ∑ p ∈ S, w p * ξ p.1 p.2 ω := by
    intro ω
    rw [fedavg_sub_xStar_closed hm L η x₀ c (fun s i => ξ s i ω) t]
    dsimp only [a, S, w]
    rw [Finset.sum_product, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [herr]
  have hexpand : ∀ ω, (a - ∑ p ∈ S, w p * ξ p.1 p.2 ω) ^ 2 =
      a ^ 2 - 2 * a * (∑ p ∈ S, w p * ξ p.1 p.2 ω) + (∑ p ∈ S, w p * ξ p.1 p.2 ω) ^ 2 := by
    intro ω; ring
  simp_rw [hexpand]
  have hlin_int : Integrable (fun ω => ∑ p ∈ S, w p * ξ p.1 p.2 ω) P :=
    integrable_finset_sum_aux P S _ fun p _ =>
      ((hN.2.1 p.1 p.2).integrable one_le_two).const_mul (w p)
  have hsq_int : Integrable (fun ω => (∑ p ∈ S, w p * ξ p.1 p.2 ω) ^ 2) P := by
    have hmem : MemLp (fun ω => ∑ p ∈ S, w p * ξ p.1 p.2 ω) 2 P :=
      memLp_finset_sum_aux P S _ fun p _ => (hN.2.1 p.1 p.2).const_mul (w p)
    simpa [sq, Pi.mul_def] using hmem.integrable_mul hmem
  have hsub_int : Integrable (fun ω => a ^ 2 - 2 * a * ∑ p ∈ S, w p * ξ p.1 p.2 ω) P :=
    (integrable_const (a ^ 2)).sub (hlin_int.const_mul (2 * a))
  rw [integral_add hsub_int hsq_int, integral_sub (integrable_const (a ^ 2)) (hlin_int.const_mul (2 * a))]
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  rw [integral_const_mul]
  have hlin_zero : ∫ ω, ∑ p ∈ S, w p * ξ p.1 p.2 ω ∂P = 0 := by
    rw [integral_finset_sum_aux P S _ fun p _ => ((hN.2.1 p.1 p.2).integrable one_le_two).const_mul (w p)]
    apply Finset.sum_eq_zero
    intro p _
    rw [integral_const_mul, hN.2.2.1 p.1 p.2, mul_zero]
  rw [hlin_zero, mul_zero, sub_zero]
  rw [integral_weighted_sum_sq P ξ σ2 hN S w]
  have hsum_w : ∑ p ∈ S, (w p) ^ 2 * σ2 =
      ((η ^ 2 * σ2) / m) * ∑ s ∈ Finset.range t, ((1 - η * L) ^ (t - 1 - s)) ^ 2 := by
    dsimp only [S, w]
    rw [Finset.sum_product]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
    calc
      ∑ s ∈ Finset.range t, ∑ _i : Fin m, ((η / m) * (1 - η * L) ^ (t - 1 - s)) ^ 2 * σ2
        = ∑ s ∈ Finset.range t, (m : ℝ) * (((η / m) * (1 - η * L) ^ (t - 1 - s)) ^ 2 * σ2) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ s ∈ Finset.range t, ((η ^ 2 * σ2) / m) * ((1 - η * L) ^ (t - 1 - s)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro s _
          field_simp [hm0]
      _ = ((η ^ 2 * σ2) / m) * ∑ s ∈ Finset.range t, ((1 - η * L) ^ (t - 1 - s)) ^ 2 := by
          rw [← Finset.mul_sum]
  rw [hsum_w, geom_sum_sq (η * L) hθ0 hθ2 t]
  unfold floor
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  have hθ0' : η * L ≠ 0 := ne_of_gt hθ0
  have h2θ : 2 - η * L ≠ 0 := by linarith
  have ha_sq : a ^ 2 = (1 - η * L) ^ (2 * t) * (x₀ - xStar c) ^ 2 := by
    dsimp only [a]
    rw [mul_pow, ← pow_mul, mul_comm t 2]
  rw [ha_sq]
  field_simp [hm0, hθ0', h2θ]

/-- Complete proof of `Upper`: exact stepsize ceiling necessity, sufficiency, and equality floor. -/
theorem upper_proved : Upper := by
  intro Ω _ P _ m L η σ2 x₀ G c ξ hm hL hσ2 hθ0 hθ2 hG hN
  have hgoal := goal_proved Ω P m L η σ2 x₀ c ξ hm hL hσ2 hθ0 hθ2 hN
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h2θ_pos : 0 < 2 - η * L := by linarith
  have hden_pos : 0 < σ2 + m * G := by positivity
  have habs : |1 - η * L| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow_zero : Tendsto (fun T : ℕ => (1 - η * L) ^ (2 * T)) atTop (𝓝 0) := by
    have hsq : ‖(1 - η * L) ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (1 - η * L)]
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsq
    simpa only [← pow_mul] using ht
  have htend : Tendsto (fun T : ℕ => expResid P L η x₀ c ξ T) atTop
      (𝓝 (floor m (η * L) σ2)) := by
    have hrew : (fun T : ℕ => expResid P L η x₀ c ξ T) =
        (fun T : ℕ => L ^ 2 * (1 - η * L) ^ (2 * T) * (x₀ - xStar c) ^ 2 +
          floor m (η * L) σ2 * (1 - (1 - η * L) ^ (2 * T))) := funext hgoal
    rw [hrew]
    have h1 : Tendsto (fun T : ℕ => L ^ 2 * (1 - η * L) ^ (2 * T) * (x₀ - xStar c) ^ 2)
        atTop (𝓝 (L ^ 2 * 0 * (x₀ - xStar c) ^ 2)) :=
      ((hpow_zero.const_mul (L ^ 2)).mul_const ((x₀ - xStar c) ^ 2))
    have h2 : Tendsto (fun T : ℕ => floor m (η * L) σ2 * (1 - (1 - η * L) ^ (2 * T)))
        atTop (𝓝 (floor m (η * L) σ2 * (1 - 0))) :=
      (tendsto_const_nhds.sub hpow_zero).const_mul (floor m (η * L) σ2)
    simpa using h1.add h2
  refine ⟨?_, ?_, ?_⟩
  · intro hev
    have hle : floor m (η * L) σ2 ≤ G := le_of_tendsto htend hev
    unfold floor at hle
    have hmul : η * L * σ2 ≤ G * (m * (2 - η * L)) := (div_le_iff₀ (by positivity)).mp hle
    rw [le_div_iff₀ hden_pos]
    linarith
  · intro hlt
    have hfl : floor m (η * L) σ2 < G := by
      unfold floor
      rw [div_lt_iff₀ (by positivity)]
      have hmul : η * L * (σ2 + m * G) < 2 * m * G := (lt_div_iff₀ hden_pos).mp hlt
      linarith
    exact (htend.eventually (gt_mem_nhds hfl)).mono fun _ h => le_of_lt h
  · intro heq
    unfold floor
    rw [heq]
    have h2sub : 2 - 2 * (m : ℝ) * G / (σ2 + m * G) = 2 * σ2 / (σ2 + m * G) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [h2sub]
    by_cases hσ0 : σ2 = 0
    · exfalso
      rw [hσ0, zero_add] at heq
      have h2eq : 2 * (m : ℝ) * G / ((m : ℝ) * G) = 2 := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hG]
      linarith
    · field_simp [ne_of_gt hm_pos, ne_of_gt hden_pos, hσ0]

end Boundless.Problems.FL.NonconvexLocalSGDFloor

theorem BR.solution : Boundless.Problems.FL.NonconvexLocalSGDFloor.Goal :=
  Boundless.Problems.FL.NonconvexLocalSGDFloor.goal_proved
