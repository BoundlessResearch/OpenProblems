import Boundless.Problems.Fair.FairMatchingStatisticalRates
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

namespace CS_J_FAIR_0037_Whole

open MeasureTheory ProbabilityTheory Set Matrix
open Finset hiding val
open scoped ENNReal NNReal
open Boundless Boundless.Problems.Fair.FairMatchingStatisticalRates

private lemma isProb_bern {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bern p) := by
  refine ⟨?_⟩
  rw [bern, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  change ((1 - p).toNNReal : ℝ≥0∞) * 1 + (p.toNNReal : ℝ≥0∞) * 1 = 1
  rw [mul_one, mul_one, ← ENNReal.coe_add, ENNReal.coe_eq_one]
  apply NNReal.eq
  rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hp.2),
    Real.coe_toNNReal _ hp.1]
  ring

private lemma isProb_law {n T : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Params n) :
    IsProbabilityMeasure (law T P) := by
  have _ : ∀ e : Fin n × Fin n × Fin T, IsProbabilityMeasure (bern (P e.1 e.2.1)) :=
    fun e => isProb_bern (hP e.1 e.2.1)
  dsimp [law]
  infer_instance

private lemma bern_singleton_true {p : ℝ} (_hp : p ∈ Icc (0 : ℝ) 1) :
    bern p {true} = ENNReal.ofReal p := by
  rw [bern, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, Set.indicator_of_notMem,
    not_false_eq_true, smul_zero, Set.indicator_of_mem, Pi.one_apply, zero_add]
  change (p.toNNReal : ℝ≥0∞) * 1 = ENNReal.ofReal p
  rw [mul_one]
  rfl

private lemma bern_singleton_false {p : ℝ} (_hp : p ∈ Icc (0 : ℝ) 1) :
    bern p {false} = ENNReal.ofReal (1 - p) := by
  rw [bern, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, Set.indicator_of_mem, Pi.one_apply,
    Set.indicator_of_notMem, not_false_eq_true, smul_zero, add_zero]
  change ((1 - p).toNNReal : ℝ≥0∞) * 1 = ENNReal.ofReal (1 - p)
  rw [mul_one]
  rfl

private lemma integral_bern {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bern p) = (1 - p) * f false + p * f true := by
  have _ : IsProbabilityMeasure (bern p) := isProb_bern hp
  have hf : Integrable f (bern p) := Integrable.of_finite
  have _ : IsFiniteMeasure ((Real.toNNReal (1 - p)) • Measure.dirac false) := inferInstance
  have _ : IsFiniteMeasure ((Real.toNNReal p) • Measure.dirac true) := inferInstance
  have hfalse : Integrable f ((Real.toNNReal (1 - p)) • Measure.dirac false) :=
    Integrable.of_finite
  have htrue : Integrable f ((Real.toNNReal p) • Measure.dirac true) :=
    Integrable.of_finite
  rw [bern, integral_add_measure hfalse htrue, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hp.2),
    Real.coe_toNNReal _ hp.1]

private noncomputable def b2num (b : Bool) : ℝ := if b then 1 else 0

private lemma integral_bern_sub {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∫ b : Bool, (b2num b - p) ∂(bern p) = 0 := by
  rw [integral_bern hp]
  dsimp [b2num]
  simp
  ring

private lemma integral_bern_sub_sq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∫ b : Bool, (b2num b - p) ^ 2 ∂(bern p) = p * (1 - p) := by
  rw [integral_bern hp]
  dsimp [b2num]
  simp
  ring

private lemma prob_mul_one_sub_le (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

private lemma nonempty_val_set {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ((fun X : Matrix (Fin n) (Fin n) ℝ => ⨅ i, ∑ j, P i j * X i j) ''
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))).Nonempty :=
  ⟨_, ⟨1, Submonoid.one_mem _, rfl⟩⟩

private lemma bddAbove_val_set {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun X : Matrix (Fin n) (Fin n) ℝ => ⨅ i, ∑ j, P i j * X i j) ''
      (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  refine ⟨∑ j : Fin n, |P 0 j|, ?_⟩
  rintro y ⟨X, hX, rfl⟩
  have h1 : (⨅ i, ∑ j, P i j * X i j) ≤ ∑ j, P 0 j * X 0 j :=
    ciInf_le (Finite.bddBelow_range _) 0
  have h2 : ∑ j, P 0 j * X 0 j ≤ ∑ j, |P 0 j| := by
    refine sum_le_sum fun j _ => ?_
    have hX0 := nonneg_of_mem_doublyStochastic hX (i := 0) (j := j)
    have hX1 := le_one_of_mem_doublyStochastic hX (i := 0) (j := j)
    calc
      P 0 j * X 0 j ≤ |P 0 j| * X 0 j := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |P 0 j| * 1 := mul_le_mul_of_nonneg_left hX1 (abs_nonneg _)
      _ = |P 0 j| := mul_one _
  exact h1.trans h2

private lemma val_lipschitz {n : ℕ} [NeZero n] (P Q : Matrix (Fin n) (Fin n) ℝ) :
    |val P - val Q| ≤ ∑ i : Fin n, ∑ j : Fin n, |P i j - Q i j| := by
  have hone_dir : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      val A ≤ val B + ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j| := fun A B => by
    let D := ∑ i : Fin n, ∑ j : Fin n, |A i j - B i j|
    unfold val
    refine csSup_le (nonempty_val_set A) ?_
    rintro _ ⟨X, hX, rfl⟩
    have hX0 : ∀ i j, 0 ≤ X i j := fun i j => nonneg_of_mem_doublyStochastic hX
    have hX1 : ∀ i j, X i j ≤ 1 := fun i j => le_one_of_mem_doublyStochastic hX
    have hsub : (⨅ i, ∑ j, A i j * X i j) - D ≤ ⨅ i, ∑ j, B i j * X i j := by
      refine le_ciInf fun i => ?_
      have hi := ciInf_le (Finite.bddBelow_range (fun i => ∑ j, A i j * X i j)) i
      have hrow : ∑ j, A i j * X i j ≤ (∑ j, B i j * X i j) + D := by
        have hdiff : ∑ j, A i j * X i j - ∑ j, B i j * X i j ≤ ∑ j, |A i j - B i j| := by
          rw [← sum_sub_distrib]
          refine sum_le_sum fun j _ => ?_
          rw [← sub_mul]
          calc
            (A i j - B i j) * X i j ≤ |A i j - B i j| * X i j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hX0 i j)
            _ ≤ |A i j - B i j| * 1 := mul_le_mul_of_nonneg_left (hX1 i j) (abs_nonneg _)
            _ = |A i j - B i j| := mul_one _
        have hrow_sum : ∑ j, |A i j - B i j| ≤ D := by
          dsimp [D]
          exact single_le_sum (f := fun i' => ∑ j', |A i' j' - B i' j'|)
            (fun i' _ => sum_nonneg fun j' _ => abs_nonneg (A i' j' - B i' j')) (mem_univ i)
        linarith [hdiff, hrow_sum]
      linarith [hi, hrow]
    have hsup : (⨅ i, ∑ j, B i j * X i j) ≤
        sSup ((fun X : Matrix (Fin n) (Fin n) ℝ => ⨅ i, ∑ j, B i j * X i j) ''
          (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) :=
      le_csSup (bddAbove_val_set B) ⟨X, hX, rfl⟩
    linarith [hsub, hsup]
  have h1 := hone_dir P Q
  have h2 := hone_dir Q P
  have hsymm : (∑ i : Fin n, ∑ j : Fin n, |Q i j - P i j|) =
      ∑ i : Fin n, ∑ j : Fin n, |P i j - Q i j| := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [hsymm] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma val_const {n : ℕ} [NeZero n] (c : ℝ) :
    val (fun _ _ : Fin n => c) = c := by
  unfold val
  have hcon : ∀ X ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)),
      (⨅ i : Fin n, ∑ j : Fin n, c * X i j) = c := fun X hX => by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, c * X i j = c := fun i => by
      rw [← mul_sum, sum_row_of_mem_doublyStochastic hX i, mul_one]
    simp_rw [hrow]
    exact ciInf_const
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_val_set _) ?_
    rintro _ ⟨X, hX, rfl⟩
    exact (hcon X hX).le
  · refine le_csSup ⟨c, ?_⟩ ⟨1, Submonoid.one_mem _, hcon 1 (Submonoid.one_mem _)⟩
    rintro _ ⟨X, hX, rfl⟩
    exact (hcon X hX).le

private noncomputable def phat {n T : ℕ} (ω : Fin n × Fin n × Fin T → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (∑ t : Fin T, b2num (ω (i, j, t))) / T

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hfs, heq⟩ := ih fun j hj => hf j (mem_insert_of_mem hj)
    have hfi : Integrable (f i) μ := hf i (mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [sum_insert hi]
      exact hfi.add hfs
    · simp only [sum_insert hi]
      rw [integral_add hfi hfs, heq]

private lemma upper_entry_l2 {n T : ℕ} (hT : 1 ≤ T) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Params n) (i j : Fin n) :
    ∫ ω, (phat (T := T) ω i j - P i j) ^ 2 ∂(law T P) ≤ 1 / (4 * T) := by
  have _ : IsProbabilityMeasure (law T P) := isProb_law hP
  have hprob_e : ∀ e : Fin n × Fin n × Fin T, IsProbabilityMeasure (bern (P e.1 e.2.1)) :=
    fun e => isProb_bern (hP e.1 e.2.1)
  have hTpos : (0 : ℝ) < T := by positivity
  let X : Fin T → (Fin n × Fin n × Fin T → Bool) → ℝ :=
    fun t ω => b2num (ω (i, j, t)) - P i j
  have hdiff : ∀ ω, phat (T := T) ω i j - P i j = (∑ t : Fin T, X t ω) / T := fun ω => by
    dsimp [phat, X]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hTpos.ne']
  have hsq : ∀ ω, (phat (T := T) ω i j - P i j) ^ 2 =
      ((T : ℝ) ^ 2)⁻¹ * ∑ t : Fin T, ∑ s : Fin T, X t ω * X s ω := fun ω => by
    rw [hdiff ω, div_pow, div_eq_inv_mul]
    congr 1
    rw [sq, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hcov : ∀ t s : Fin T,
      ∫ ω, X t ω * X s ω ∂(law T P) =
        if t = s then P i j * (1 - P i j) else 0 := fun t s => by
    by_cases hts : t = s
    · subst s
      rw [ite_eq_left rfl]
      let f : Fin n × Fin n × Fin T → Bool → ℝ :=
        fun e b => if e = (i, j, t) then (b2num b - P i j) ^ 2 else 1
      have hprod : ∀ ω, X t ω * X t ω = ∏ e : Fin n × Fin n × Fin T, f e (ω e) := fun ω => by
        rw [← mul_prod_erase univ _ (mem_univ (i, j, t))]
        have hrem : ∏ e ∈ univ.erase (i, j, t), f e (ω e) = 1 :=
          prod_eq_one fun e he => by simp [f, ne_of_mem_erase he]
        simp [f, X, sq]
      simp_rw [hprod]
      dsimp [law]
      rw [integral_fintype_prod_eq_prod]
      have h1 : ∀ e, e ≠ (i, j, t) → ∫ b, f e b ∂(bern (P e.1 e.2.1)) = 1 := fun e he => by
        have hfe : f e = fun _ => 1 := by ext b; dsimp [f]; simp [he]
        rw [hfe, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, mul_one]
      have h0 : f (i, j, t) = fun b => (b2num b - P i j) ^ 2 := by
        ext b; simp [f]
      have hprod2 : ∏ e : Fin n × Fin n × Fin T, ∫ b, f e b ∂(bern (P e.1 e.2.1)) =
          ∫ b, f (i, j, t) b ∂(bern (P i j)) := by
        rw [← mul_prod_erase univ _ (mem_univ (i, j, t))]
        have hrem : ∏ e ∈ univ.erase (i, j, t), ∫ b, f e b ∂(bern (P e.1 e.2.1)) = 1 := by
          refine prod_eq_one fun e he => h1 e (ne_of_mem_erase he)
        rw [hrem, mul_one]
      rw [hprod2, h0, integral_bern_sub_sq (hP i j)]
    · rw [ite_eq_right hts]
      let f : Fin n × Fin n × Fin T → Bool → ℝ := fun e b =>
        if e = (i, j, t) then (b2num b - P i j)
        else if e = (i, j, s) then (b2num b - P i j)
        else 1
      have hne : ((i, j, t) : Fin n × Fin n × Fin T) ≠ (i, j, s) := by
        intro h; apply hts; exact congrArg Prod.snd (congrArg Prod.snd h)
      have hprod : ∀ ω, X t ω * X s ω = ∏ e : Fin n × Fin n × Fin T, f e (ω e) := fun ω => by
        rw [← mul_prod_erase univ _ (mem_univ (i, j, t))]
        have hs_mem : (i, j, s) ∈ univ.erase (i, j, t) := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
        rw [← mul_prod_erase (univ.erase (i, j, t)) _ hs_mem]
        have hrest : ∏ e ∈ (univ.erase (i, j, t)).erase (i, j, s), f e (ω e) = 1 := by
          refine prod_eq_one fun e he => ?_
          have h1 : e ≠ (i, j, t) := ne_of_mem_erase (mem_of_mem_erase he)
          have h2 : e ≠ (i, j, s) := ne_of_mem_erase he
          simp [f, h1, h2]
        rw [hrest, mul_one]
        simp [f, hne.symm, X]
      simp_rw [hprod]
      dsimp [law]
      rw [integral_fintype_prod_eq_prod]
      refine prod_eq_zero (mem_univ (i, j, t)) ?_
      have hft : f (i, j, t) = fun b => b2num b - P i j := by ext b; simp [f]
      rw [hft, integral_bern_sub (hP i j)]
  have hint_s : ∀ t : Fin T, Integrable (fun ω => ∑ s : Fin T, X t ω * X s ω) (law T P) ∧
      ∫ ω, ∑ s : Fin T, X t ω * X s ω ∂(law T P) = ∑ s : Fin T, ∫ ω, X t ω * X s ω ∂(law T P) :=
    fun t => integral_finset_sum_local univ _ fun s _ => Integrable.of_finite
  rw [(integral_finset_sum_local univ _ fun t _ => (hint_s t).1).2]
  have hsum_val : ∑ t : Fin T, ∫ ω, ∑ s : Fin T, X t ω * X s ω ∂(law T P) =
      T * (P i j * (1 - P i j)) := by
    calc
      ∑ t : Fin T, ∫ ω, ∑ s : Fin T, X t ω * X s ω ∂(law T P)
          = ∑ t : Fin T, ∑ s : Fin T, if t = s then P i j * (1 - P i j) else 0 := by
            refine sum_congr rfl fun t _ => ?_
            rw [(hint_s t).2]
            exact sum_congr rfl fun s _ => hcov t s
      _ = ∑ t : Fin T, P i j * (1 - P i j) := by
            refine sum_congr rfl fun t _ => by simp
      _ = T * (P i j * (1 - P i j)) := by simp [nsmul_eq_mul]
  rw [hsum_val]
  have hle : (T : ℝ) * (P i j * (1 - P i j)) ≤ T * (1 / 4) :=
    mul_le_mul_of_nonneg_left (prob_mul_one_sub_le (P i j)) hTpos.le
  calc
    ((T : ℝ) ^ 2)⁻¹ * (T * (P i j * (1 - P i j)))
        ≤ ((T : ℝ) ^ 2)⁻¹ * (T * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / (4 * T) := by field_simp [hTpos.ne']

private lemma upper_entry_l1 {n T : ℕ} (hT : 1 ≤ T) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Params n) (i j : Fin n) :
    ∫ ω, |phat (T := T) ω i j - P i j| ∂(law T P) ≤ 1 / (2 * Real.sqrt T) := by
  have _ : IsProbabilityMeasure (law T P) := isProb_law hP
  have hTpos : (0 : ℝ) < T := by positivity
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  let c : ℝ := 1 / (2 * Real.sqrt T)
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ ω, |phat (T := T) ω i j - P i j| ≤
      c / 2 + (phat (T := T) ω i j - P i j) ^ 2 / (2 * c) := fun ω => by
    have hsq : 0 ≤ (c - |phat (T := T) ω i j - P i j|) ^ 2 := sq_nonneg _
    have h1 : 2 * c * |phat (T := T) ω i j - P i j| ≤ c ^ 2 + |phat (T := T) ω i j - P i j| ^ 2 := by
      linarith [hsq]
    rw [sq_abs] at h1
    calc
      |phat (T := T) ω i j - P i j| = (2 * c * |phat (T := T) ω i j - P i j|) / (2 * c) := by
          field_simp [hc_pos.ne']
      _ ≤ (c ^ 2 + (phat (T := T) ω i j - P i j) ^ 2) / (2 * c) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = c / 2 + (phat (T := T) ω i j - P i j) ^ 2 / (2 * c) := by
          field_simp [hc_pos.ne']
  have hint_le : ∫ ω, |phat (T := T) ω i j - P i j| ∂(law T P) ≤
      ∫ ω, (c / 2 + (phat (T := T) ω i j - P i j) ^ 2 / (2 * c)) ∂(law T P) :=
    integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hsplit : ∫ ω, (c / 2 + (phat (T := T) ω i j - P i j) ^ 2 / (2 * c)) ∂(law T P) =
      c / 2 + (∫ ω, (phat (T := T) ω i j - P i j) ^ 2 ∂(law T P)) / (2 * c) := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, integral_div]
  have hl2 := upper_entry_l2 hT hP i j
  have hcalc : c / 2 + (1 / (4 * (T : ℝ))) / (2 * c) = 1 / (2 * Real.sqrt T) := by
    dsimp [c]
    have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
    field_simp [hsT.ne', hTpos.ne']
    nlinarith [hsq]
  linarith [hint_le, hsplit, div_le_div_of_nonneg_right hl2 (by positivity : 0 ≤ 2 * c), hcalc]

private lemma upper_bound (n : ℕ) (hn : 2 ≤ n) :
    UpperOrder (fun T : ℕ => minimaxGap n T) (fun T : ℕ => ENNReal.ofReal (1 / Real.sqrt T))
      {T | 1 ≤ T} := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨((n : ℝ≥0) ^ 2 / 2), fun T hT => ?_⟩
  have hT_one : 1 ≤ T := hT
  let δ₀ : Procedure (Fin n × Fin n × Fin T → Bool) ℝ :=
    ⟨Kernel.deterministic (fun ω => val (phat (T := T) ω)) (measurable_of_finite _), inferInstance⟩
  refine (iInf_le (fun δ => ⨆ P ∈ Params n, gap T δ P) δ₀).trans ?_
  refine iSup₂_le fun P hP => ?_
  have _ : IsProbabilityMeasure (law T P) := isProb_law hP
  have hgap : gap T δ₀ P = ∫⁻ ω, ENNReal.ofReal |val (phat (T := T) ω) - val P| ∂(law T P) := by
    dsimp [gap, δ₀]
    refine lintegral_congr fun ω => ?_
    rw [Kernel.deterministic_apply, lintegral_dirac]
  rw [hgap, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ fun _ => abs_nonneg _)]
  have hint_lip : ∫ ω, |val (phat (T := T) ω) - val P| ∂(law T P) ≤
      ∫ ω, ∑ i : Fin n, ∑ j : Fin n, |phat (T := T) ω i j - P i j| ∂(law T P) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ω => val_lipschitz _ _
  have hrow_int : ∀ i : Fin n, Integrable (fun ω => ∑ j : Fin n, |phat (T := T) ω i j - P i j|) (law T P) ∧
      ∫ ω, ∑ j : Fin n, |phat (T := T) ω i j - P i j| ∂(law T P) =
        ∑ j : Fin n, ∫ ω, |phat (T := T) ω i j - P i j| ∂(law T P) :=
    fun i => integral_finset_sum_local univ _ fun j _ => Integrable.of_finite
  rw [(integral_finset_sum_local univ _ fun i _ => (hrow_int i).1).2] at hint_lip
  have hbound_real : ∫ ω, |val (phat (T := T) ω) - val P| ∂(law T P) ≤
      ((n : ℝ) ^ 2 / 2) * (1 / Real.sqrt T) := by
    calc
      ∫ ω, |val (phat (T := T) ω) - val P| ∂(law T P)
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∫ ω, |phat (T := T) ω i j - P i j| ∂(law T P) := by
            refine hint_lip.trans_eq (sum_congr rfl fun i _ => (hrow_int i).2)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (1 / (2 * Real.sqrt T)) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => upper_entry_l1 hT_one hP i j
      _ = ((n : ℝ) ^ 2 / 2) * (1 / Real.sqrt T) := by
            simp [nsmul_eq_mul]; ring
  refine (ENNReal.ofReal_le_ofReal hbound_real).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
  exact congrArg ENNReal.ofNNReal (NNReal.eq (by simp))

private lemma sqrt_prod_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) :
    Real.sqrt (∏ i ∈ s, g i) = ∏ i ∈ s, Real.sqrt (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.sqrt_mul (hg i (mem_insert_self i s)),
      ih fun j hj => hg j (mem_insert_of_mem hj)]

private lemma lecam_hellinger_sum {n T : ℕ} (hn : 2 ≤ n) (hT : 1 ≤ T) :
    let ε : ℝ := 1 / (4 * n * Real.sqrt T)
    let P₀ : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / 2
    let P₁ : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / 2 + ε
    P₀ ∈ Params n ∧ P₁ ∈ Params n ∧
      (7 / 16 : ℝ) ≤ ∑ ω : Fin n × Fin n × Fin T → Bool,
        min ((law T P₀ {ω}).toReal) ((law T P₁ {ω}).toReal) := by
  intro ε P₀ P₁
  have hn_pos : (0 : ℝ) < n := by positivity
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsT_ge : 1 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 8 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    have : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [hsT_ge]
  have hP₀ : P₀ ∈ Params n := fun _ _ => ⟨by norm_num, by norm_num⟩
  have hP₁ : P₁ ∈ Params n := fun _ _ => by dsimp [P₁]; constructor <;> linarith
  refine ⟨hP₀, hP₁, ?_⟩
  let _ := isProb_law (T := T) hP₀
  let _ := isProb_law (T := T) hP₁
  have _ : ∀ e : Fin n × Fin n × Fin T, IsProbabilityMeasure (bern (P₀ e.1 e.2.1)) :=
    fun e => isProb_bern (hP₀ e.1 e.2.1)
  have _ : ∀ e : Fin n × Fin n × Fin T, IsProbabilityMeasure (bern (P₁ e.1 e.2.1)) :=
    fun e => isProb_bern (hP₁ e.1 e.2.1)
  let p₀ : (Fin n × Fin n × Fin T → Bool) → ℝ := fun ω => (law T P₀ {ω}).toReal
  let p₁ : (Fin n × Fin n × Fin T → Bool) → ℝ := fun ω => (law T P₁ {ω}).toReal
  have hp₀_nonneg : ∀ ω, 0 ≤ p₀ ω := fun _ => ENNReal.toReal_nonneg
  have hp₁_nonneg : ∀ ω, 0 ≤ p₁ ω := fun _ => ENNReal.toReal_nonneg
  have hsum_p₀ : ∑ ω, p₀ ω = 1 := by
    have h1 : (1 : ℝ≥0∞) = ∑ ω, law T P₀ {ω} := by
      have hm := lintegral_fintype (μ := law T P₀) (fun _ => (1 : ℝ≥0∞))
      simp only [lintegral_const, measure_univ, mul_one, one_mul] at hm
      exact hm
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h2
    exact h2.symm
  have hsum_p₁ : ∑ ω, p₁ ω = 1 := by
    have h1 : (1 : ℝ≥0∞) = ∑ ω, law T P₁ {ω} := by
      have hm := lintegral_fintype (μ := law T P₁) (fun _ => (1 : ℝ≥0∞))
      simp only [lintegral_const, measure_univ, mul_one, one_mul] at hm
      exact hm
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h2
    exact h2.symm
  have hsqrt_ω : ∀ ω, Real.sqrt (p₀ ω * p₁ ω) =
      ∏ e : Fin n × Fin n × Fin T,
        Real.sqrt ((bern (P₀ e.1 e.2.1) {ω e}).toReal * (bern (P₁ e.1 e.2.1) {ω e}).toReal) := by
    intro ω
    have hsf0 : ∀ e : Fin n × Fin n × Fin T, SigmaFinite (bern (P₀ e.1 e.2.1)) := fun e => by
      have _ := isProb_bern (hP₀ e.1 e.2.1); infer_instance
    have hsf1 : ∀ e : Fin n × Fin n × Fin T, SigmaFinite (bern (P₁ e.1 e.2.1)) := fun e => by
      have _ := isProb_bern (hP₁ e.1 e.2.1); infer_instance
    have hp0_eq : p₀ ω = ∏ e, (bern (P₀ e.1 e.2.1) {ω e}).toReal := by
      dsimp [p₀, law]
      rw [@Measure.pi_singleton _ _ _ _ (fun e => bern (P₀ e.1 e.2.1)) hsf0 ω, ENNReal.toReal_prod]
    have hp1_eq : p₁ ω = ∏ e, (bern (P₁ e.1 e.2.1) {ω e}).toReal := by
      dsimp [p₁, law]
      rw [@Measure.pi_singleton _ _ _ _ (fun e => bern (P₁ e.1 e.2.1)) hsf1 ω, ENNReal.toReal_prod]
    rw [hp0_eq, hp1_eq, ← prod_mul_distrib]
    exact sqrt_prod_finset univ _ fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let H1 : ℝ := Real.sqrt ((1 / 2) * (1 / 2 - ε)) + Real.sqrt ((1 / 2) * (1 / 2 + ε))
  have hcoord_sum : ∀ e : Fin n × Fin n × Fin T,
      ∑ b : Bool, Real.sqrt ((bern (P₀ e.1 e.2.1) {b}).toReal *
        (bern (P₁ e.1 e.2.1) {b}).toReal) = H1 := fun e => by
    rw [Fintype.sum_bool, add_comm]
    have hf0 := bern_singleton_false (hP₀ e.1 e.2.1)
    have ht0 := bern_singleton_true (hP₀ e.1 e.2.1)
    have hf1 := bern_singleton_false (hP₁ e.1 e.2.1)
    have ht1 := bern_singleton_true (hP₁ e.1 e.2.1)
    dsimp [P₀, P₁] at hf0 ht0 hf1 ht1
    rw [hf0, ht0, hf1, ht1]
    simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 : ℝ) - 1 / 2),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 : ℝ) / 2),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 : ℝ) - (1 / 2 + ε)),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 : ℝ) / 2 + ε)]
    congr 2; ring
  have hsum_aff : ∑ ω, Real.sqrt (p₀ ω * p₁ ω) = H1 ^ Fintype.card (Fin n × Fin n × Fin T) := by
    simp_rw [hsqrt_ω]
    rw [← Fintype.prod_sum (fun (e : Fin n × Fin n × Fin T) (b : Bool) =>
      Real.sqrt ((bern (P₀ e.1 e.2.1) {b}).toReal * (bern (P₁ e.1 e.2.1) {b}).toReal))]
    simp_rw [hcoord_sum]
    rw [prod_const, card_univ]
  have hH1_sq : 1 - 2 * ε ^ 2 ≤ H1 ^ 2 := by
    have ha : 0 ≤ (1 / 2 : ℝ) * (1 / 2 - ε) := by linarith
    have hb : 0 ≤ (1 / 2 : ℝ) * (1 / 2 + ε) := by linarith
    have hH1_eq : H1 ^ 2 = 1 / 2 + 1 / 2 * Real.sqrt (1 - 4 * ε ^ 2) := by
      dsimp [H1]
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc (2 : ℝ), ← Real.sqrt_mul ha]
      have hid : ((1 / 2 : ℝ) * (1 / 2 - ε)) * ((1 / 2 : ℝ) * (1 / 2 + ε)) =
          (1 / 4 : ℝ) ^ 2 * (1 - 4 * ε ^ 2) := by ring
      rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      ring
    have hlin : 1 - 4 * ε ^ 2 ≤ Real.sqrt (1 - 4 * ε ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsub_ge : 0 ≤ 1 - 4 * ε ^ 2 := by nlinarith
      nlinarith
    linarith [hH1_eq, hlin]
  have hbase_nonneg : 0 ≤ 1 - 2 * ε ^ 2 := by nlinarith
  let N := Fintype.card (Fin n × Fin n × Fin T)
  have hpow_ge : 1 + (N : ℝ) * (-(2 * ε ^ 2)) ≤ (H1 ^ 2) ^ N := by
    have hb := one_add_mul_le_pow (by nlinarith : -2 ≤ -(2 * ε ^ 2)) N
    have hpow_mono : (1 + -(2 * ε ^ 2)) ^ N ≤ (H1 ^ 2) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    linarith [hb, hpow_mono]
  have hN_val : (N : ℝ) = (n : ℝ) ^ 2 * T := by
    dsimp [N]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hNeps : (N : ℝ) * (2 * ε ^ 2) = 1 / 8 := by
    rw [hN_val]
    dsimp [ε]
    field_simp [hn_pos.ne', hT_pos.ne']
    rw [Real.sq_sqrt hT_pos.le]
    ring
  have haff_sq_ge : (7 / 8 : ℝ) ≤ (∑ ω, Real.sqrt (p₀ ω * p₁ ω)) ^ 2 := by
    rw [hsum_aff, ← pow_mul, mul_comm N 2, pow_mul]
    linarith [hpow_ge, hNeps]
  have hcs : (∑ ω, Real.sqrt (p₀ ω * p₁ ω)) ^ 2 ≤
      (∑ ω, max (p₀ ω) (p₁ ω)) * ∑ ω, min (p₀ ω) (p₁ ω) := by
    have hprod_uv : ∀ ω, Real.sqrt (p₀ ω * p₁ ω) =
        Real.sqrt (max (p₀ ω) (p₁ ω)) * Real.sqrt (min (p₀ ω) (p₁ ω)) := fun ω => by
      rw [← Real.sqrt_mul (le_max_of_le_left (hp₀_nonneg ω))]
      congr 1
      rcases le_total (p₀ ω) (p₁ ω) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, mul_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    simp_rw [hprod_uv]
    have hcs_raw := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n × Fin T → Bool))
      (fun ω => Real.sqrt (max (p₀ ω) (p₁ ω))) (fun ω => Real.sqrt (min (p₀ ω) (p₁ ω)))
    have hs1 : ∑ ω, Real.sqrt (max (p₀ ω) (p₁ ω)) ^ 2 = ∑ ω, max (p₀ ω) (p₁ ω) :=
      sum_congr rfl fun ω _ => Real.sq_sqrt (le_max_of_le_left (hp₀_nonneg ω))
    have hs2 : ∑ ω, Real.sqrt (min (p₀ ω) (p₁ ω)) ^ 2 = ∑ ω, min (p₀ ω) (p₁ ω) :=
      sum_congr rfl fun ω _ => Real.sq_sqrt (le_min (hp₀_nonneg ω) (hp₁_nonneg ω))
    rwa [hs1, hs2] at hcs_raw
  have hmax_le : ∑ ω, max (p₀ ω) (p₁ ω) ≤ 2 := by
    calc
      ∑ ω, max (p₀ ω) (p₁ ω) ≤ ∑ ω, (p₀ ω + p₁ ω) :=
          sum_le_sum fun ω _ => max_le (le_add_of_nonneg_right (hp₁_nonneg ω))
            (le_add_of_nonneg_left (hp₀_nonneg ω))
      _ = ∑ ω, p₀ ω + ∑ ω, p₁ ω := sum_add_distrib
      _ = 2 := by rw [hsum_p₀, hsum_p₁]; norm_num
  have hmin_nonneg : 0 ≤ ∑ ω, min (p₀ ω) (p₁ ω) :=
    sum_nonneg fun ω _ => le_min (hp₀_nonneg ω) (hp₁_nonneg ω)
  have hmul_le := mul_le_mul_of_nonneg_right hmax_le hmin_nonneg
  linarith [haff_sq_ge, hcs, hmul_le]

private lemma lower_bound (n : ℕ) (hn : 2 ≤ n) :
    LowerOrder (fun T : ℕ => minimaxGap n T) (fun T : ℕ => ENNReal.ofReal (1 / Real.sqrt T))
      {T | 1 ≤ T} := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  let c : ℝ≥0 := ⟨7 / (128 * (n : ℝ)), by positivity⟩
  refine ⟨c, by change (0 : ℝ) < 7 / (128 * n); positivity, fun T hT => ?_⟩
  have hT_one : 1 ≤ T := hT
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  refine le_iInf fun δ => ?_
  obtain ⟨hP₀, hP₁, hmin_sum⟩ := lecam_hellinger_sum (n := n) (T := T) hn hT_one
  let ε : ℝ := 1 / (4 * n * Real.sqrt T)
  let P₀ : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / 2
  let P₁ : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / 2 + ε
  have hval0 : val P₀ = 1 / 2 := val_const (n := n) (1 / 2)
  have hval1 : val P₁ = 1 / 2 + ε := val_const (n := n) (1 / 2 + ε)
  let _ := isProb_law (T := T) hP₀
  let _ := isProb_law (T := T) hP₁
  have hpt_v : ∀ (v : ℝ), ENNReal.ofReal ε ≤ ENNReal.ofReal |v - val P₀| + ENNReal.ofReal |v - val P₁| := by
    intro v
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hval0, hval1]
    have htri : |((1 / 2 : ℝ) + ε) - (1 / 2 : ℝ)| ≤ |v - 1 / 2| + |v - (1 / 2 + ε)| := by
      have hid : (1 / 2 : ℝ) + ε - 1 / 2 = (1 / 2 + ε - v) + (v - 1 / 2) := by ring
      rw [hid]
      calc
        |(1 / 2 + ε - v) + (v - 1 / 2)| ≤ |1 / 2 + ε - v| + |v - 1 / 2| := abs_add_le _ _
        _ = |v - 1 / 2| + |v - (1 / 2 + ε)| := by rw [abs_sub_comm]; ring
    have he : ε = |(1 / 2 : ℝ) + ε - 1 / 2| := by
      rw [show (1 / 2 : ℝ) + ε - 1 / 2 = ε by ring, abs_of_pos (by positivity)]
    linarith [htri, he]
  have hinner : ∀ ω, ENNReal.ofReal ε ≤
      (∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
      (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω)) := fun ω => by
    have _ : IsProbabilityMeasure (δ.1 ω) := @IsMarkovKernel.isProbabilityMeasure _ _ _ _ δ.1 δ.2 ω
    have hm0 : Measurable (fun v : ℝ => ENNReal.ofReal |v - val P₀|) := by fun_prop
    have hm1 : Measurable (fun v : ℝ => ENNReal.ofReal |v - val P₁|) := by fun_prop
    calc
      ENNReal.ofReal ε = ∫⁻ _, ENNReal.ofReal ε ∂(δ.1 ω) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ v, (ENNReal.ofReal |v - val P₀| + ENNReal.ofReal |v - val P₁|) ∂(δ.1 ω) :=
          lintegral_mono hpt_v
      _ = (∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
          (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω)) := lintegral_add_left hm0 _
  have hgap_sum : ENNReal.ofReal ((7 / 16 : ℝ) * ε) ≤ gap T δ P₀ + gap T δ P₁ := by
    have hg0 : gap T δ P₀ = ∑ ω, (law T P₀ {ω}) * ∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω) := by
      dsimp [gap]; rw [lintegral_fintype]
      exact sum_congr rfl fun ω _ => mul_comm _ _
    have hg1 : gap T δ P₁ = ∑ ω, (law T P₁ {ω}) * ∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω) := by
      dsimp [gap]; rw [lintegral_fintype]
      exact sum_congr rfl fun ω _ => mul_comm _ _
    rw [hg0, hg1, ← sum_add_distrib]
    have hω_le : ∀ ω, ENNReal.ofReal (min ((law T P₀ {ω}).toReal) ((law T P₁ {ω}).toReal)) *
        ENNReal.ofReal ε ≤
        (law T P₀ {ω}) * (∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
        (law T P₁ {ω}) * (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω)) := fun ω => by
      let m := min (law T P₀ {ω}) (law T P₁ {ω})
      have hm_eq : ENNReal.ofReal (min ((law T P₀ {ω}).toReal) ((law T P₁ {ω}).toReal)) = m := by
        dsimp [m]
        rcases le_total (law T P₀ {ω}) (law T P₁ {ω}) with h | h
        · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono (measure_ne_top _ _) h),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono (measure_ne_top _ _) h),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hm_eq]
      calc
        m * ENNReal.ofReal ε ≤ m * ((∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
            (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω))) :=
            mul_le_mul_of_nonneg_left (hinner ω) (by positivity)
        _ = m * (∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
            m * (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω)) := mul_add _ _ _
        _ ≤ (law T P₀ {ω}) * (∫⁻ v, ENNReal.ofReal |v - val P₀| ∂(δ.1 ω)) +
            (law T P₁ {ω}) * (∫⁻ v, ENNReal.ofReal |v - val P₁| ∂(δ.1 ω)) :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hsum1 := sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hω_le ω
    rw [← sum_mul] at hsum1
    refine le_trans ?_ hsum1
    have hsum_real : ENNReal.ofReal ((7 / 16 : ℝ) * ε) ≤
        (∑ ω, ENNReal.ofReal (min ((law T P₀ {ω}).toReal) ((law T P₁ {ω}).toReal))) * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_mul (sum_nonneg fun ω _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmin_sum (by positivity))
    exact hsum_real
  have hsup0 : gap T δ P₀ ≤ ⨆ P ∈ Params n, gap T δ P := le_biSup (fun P => gap T δ P) hP₀
  have hsup1 : gap T δ P₁ ≤ ⨆ P ∈ Params n, gap T δ P := le_biSup (fun P => gap T δ P) hP₁
  have h2sup : ENNReal.ofReal ((7 / 16 : ℝ) * ε) ≤ 2 * ⨆ P ∈ Params n, gap T δ P := by
    calc
      ENNReal.ofReal ((7 / 16 : ℝ) * ε) ≤ gap T δ P₀ + gap T δ P₁ := hgap_sum
      _ ≤ (⨆ P ∈ Params n, gap T δ P) + (⨆ P ∈ Params n, gap T δ P) := add_le_add hsup0 hsup1
      _ = 2 * ⨆ P ∈ Params n, gap T δ P := (two_mul _).symm
  have h2c : (c : ℝ≥0∞) * ENNReal.ofReal (1 / Real.sqrt T) * 2 = ENNReal.ofReal ((7 / 16 : ℝ) * ε) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (c : ℝ))]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change (7 / (128 * (n : ℝ))) * (1 / Real.sqrt T) * 2 = (7 / 16 : ℝ) * (1 / (4 * n * Real.sqrt T))
    field_simp [hn_pos.ne', hsT_pos.ne']
    ring
  rw [← h2c, mul_comm _ (2 : ℝ≥0∞)] at h2sup
  have hhalf := mul_le_mul_of_nonneg_left h2sup (by positivity : 0 ≤ (2 : ℝ≥0∞)⁻¹)
  rw [← mul_assoc (2 : ℝ≥0∞)⁻¹ 2 _, ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2 _,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, one_mul] at hhalf
  exact hhalf

theorem goal_solution : Goal := fun n hn => ⟨upper_bound n hn, lower_bound n hn⟩

end CS_J_FAIR_0037_Whole

theorem BR.solution : Boundless.Problems.Fair.FairMatchingStatisticalRates.Goal :=
  CS_J_FAIR_0037_Whole.goal_solution
