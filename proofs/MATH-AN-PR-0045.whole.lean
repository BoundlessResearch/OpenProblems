/-
MATH-AN-PR-0045 (whole). Jensen failure on the countable simplex.
Han Wu (@mimaowang), with OpenAI Codex. Original statement by Boundless Research.

Bect and Zhu, arXiv:2605.18100, Open Problem 1.
Related precedent: Christian Remling's answer to P. Quinton, MathOverflow 461428
(2024), constructs a random distribution which need not be dominated by a
finite multiple of its mean. Here a single uniform signal selects one cell
per row. Every posterior fails domination by a fixed envelope, whereas the
barycentre satisfies it. The indicator of failure is a concave Borel function.
-/
import Boundless.Problems.Curated.JensenFailureCountableSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open Boundless.Problems.Curated.JensenFailureCountableSpace

noncomputable section

namespace CountableSignal

/-- The distributions dominated by a finite multiple of an envelope form a face. -/
def boundedBy (b p : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ k, p k ≤ (C : ℝ) * b k

open scoped Classical in
def uncertainty (b p : ℕ → ℝ) : ℝ :=
  if boundedBy b p then 0 else 1

lemma measurable_uncertainty (b : ℕ → ℝ) : Measurable (uncertainty b) := by
  classical
  have hm : MeasurableSet {p | boundedBy b p} := by
    simp only [boundedBy, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_pi_apply k) measurable_const
  exact Measurable.ite hm measurable_const measurable_const

lemma uncertainty_unit (b p : ℕ → ℝ) :
    0 ≤ uncertainty b p ∧ uncertainty b p ≤ 1 := by
  unfold uncertainty
  split <;> simp

lemma uncertainty_dirac (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (k : ℕ) :
    uncertainty b (dirac k) = 0 := by
  apply ite_eq_left
  obtain ⟨C, hC⟩ := exists_nat_ge (1 / b k)
  refine ⟨C, fun j => ?_⟩
  by_cases e : j = k
  · subst j
    simpa [dirac] using (div_le_iff₀ (hb k)).mp hC
  · simpa [dirac, e] using mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (hb j).le

lemma bounded_of_scaled {b p r : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {t : ℝ} (ht : 0 < t) (hs : ∀ k, t * p k ≤ r k) (hr : boundedBy b r) :
    boundedBy b p := by
  obtain ⟨C, hc⟩ := hr
  obtain ⟨D, hd⟩ := exists_nat_ge ((C : ℝ) / t)
  refine ⟨D, fun k => ?_⟩
  calc
    p k ≤ C * b k / t := (le_div_iff₀ ht).mpr (by
      rw [mul_comm]
      exact (hs k).trans (hc k))
    _ = (C / t) * b k := by ring
    _ ≤ D * b k := mul_le_mul_of_nonneg_right hd (hb k).le

/-- A positive mixture dominated by the envelope has both components dominated. -/
lemma concave_uncertainty (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (p : ℕ → ℝ) (hp : p ∈ Simplex) (q : ℕ → ℝ) (hq : q ∈ Simplex)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * uncertainty b p + (1 - t) * uncertainty b q ≤
      uncertainty b (fun k => t * p k + (1 - t) * q k) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp
  rcases ht'.eq_or_lt with e | e
  · subst t
    simp
  have hu : 0 < 1 - t := sub_pos.mpr e
  classical
  let r := fun k => t * p k + (1 - t) * q k
  change _ ≤ uncertainty b r
  by_cases hr : boundedBy b r
  · have hp' : boundedBy b p := bounded_of_scaled hb h
      (fun k => le_add_of_nonneg_right (mul_nonneg hu.le (hq.1 k))) hr
    have hq' : boundedBy b q := bounded_of_scaled hb hu
      (fun k => le_add_of_nonneg_left (mul_nonneg ht (hp.1 k))) hr
    simp [uncertainty, hp', hq', hr]
  · have he : uncertainty b r = 1 := ite_eq_right hr
    rw [he]
    calc
      _ ≤ t * 1 + (1 - t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (uncertainty_unit b p).2 ht)
          (mul_le_mul_of_nonneg_left (uncertainty_unit b q).2 hu.le)
      _ = 1 := by ring

/-- The total mass of row n. -/
def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

lemma weight_sum : HasSum weight 1 := by
  have h := (hasSum_nat_add_iff' (f := fun n => (1 / 2 : ℝ) ^ n) 1).mpr
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))
  norm_num at h
  exact h

/-- On row n the signal x selects the column containing x. -/
def column (n : ℕ) (x : ℝ) : ℕ := ⌊x * (n + 1 : ℝ)⌋₊

def posterior (x : ℝ) (k : ℕ) : ℝ :=
  let a := Nat.unpair k
  if column a.1 x = a.2 then weight a.1 else 0

/-- A cell in row n has at most this much mass in the mean distribution. -/
def envelope (k : ℕ) : ℝ :=
  let n := (Nat.unpair k).1
  weight n / (n + 1 : ℝ)

lemma envelope_pos (k : ℕ) : 0 < envelope k :=
  div_pos (weight_pos _) (by positivity)

lemma cell_measurable (n j : ℕ) : MeasurableSet {x : ℝ | column n x = j} :=
  measurableSet_eq_fun (measurable_id.mul_const (n + 1 : ℝ)).nat_floor measurable_const

lemma posterior_measurable : Measurable posterior := by
  refine Measurable.of_eval fun k => ?_
  exact Measurable.ite (cell_measurable (Nat.unpair k).1 (Nat.unpair k).2)
    measurable_const measurable_const

lemma posterior_simplex (x : ℝ) : posterior x ∈ Simplex := by
  constructor
  · intro k
    unfold posterior
    dsimp only
    split
    · exact (weight_pos _).le
    · exact le_rfl
  · let f : ℕ → ℕ := fun n => Nat.pair n (column n x)
    have hi : Function.Injective f := fun _ _ e => (Nat.pair_eq_pair.mp e).1
    have hz : ∀ k ∉ range f, posterior x k = 0 := by
      intro k hk
      have hn : column (Nat.unpair k).1 x ≠ (Nat.unpair k).2 := by
        intro h
        exact hk ⟨(Nat.unpair k).1, by simp only [f, h, Nat.pair_unpair]⟩
      simp [posterior, hn]
    apply (hi.hasSum_iff hz).mp
    have e : posterior x ∘ f = weight := by
      funext n
      simp [Function.comp, f, posterior]
    rw [e]
    exact weight_sum

/-- To disprove a bound C, take the chosen cell of row C. -/
lemma posterior_one (x : ℝ) : uncertainty envelope (posterior x) = 1 := by
  apply ite_eq_right
  rintro ⟨C, hC⟩
  have h := hC (Nat.pair C (column C x))
  simp only [posterior, envelope, Nat.unpair_pair, ↓reduceIte] at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  nlinarith [weight_pos C]

lemma simplex_measurable : MeasurableSet Simplex := by
  have hp : MeasurableSet {p : ℕ → ℝ | ∀ k, 0 ≤ p k} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_pi_apply k)
  have hs : MeasurableSet {p : ℕ → ℝ | HasSum p 1} := by
    exact measurableSet_tendsto (l := Filter.atTop) (nhds (1 : ℝ))
      (f := fun (s : Finset ℕ) (p : ℕ → ℝ) => ∑ k ∈ s, p k)
      (fun s => Finset.measurable_fun_sum _ (fun k _ => measurable_pi_apply k))
  exact hp.inter hs

def uniform : Measure ℝ := volume.restrict (Ico 0 1)

instance uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Ico]

def law : Measure (ℕ → ℝ) := uniform.map posterior

instance law_probability : IsProbabilityMeasure law where
  measure_univ := by
    rw [law, Measure.map_apply posterior_measurable MeasurableSet.univ]
    simp

lemma law_supported : law Simplexᶜ = 0 := by
  rw [law, Measure.map_apply posterior_measurable simplex_measurable.compl]
  have he : posterior ⁻¹' Simplexᶜ = ∅ := by
    ext x
    simp [posterior_simplex]
  simp [he]

/-- On the unit interval each column covers at most one cell width. -/
lemma cell_bound (n j : ℕ) :
    uniform.real {x : ℝ | column n x = j} ≤ 1 / (n + 1 : ℝ) := by
  have hd : 0 < (n + 1 : ℝ) := by positivity
  rw [uniform, measureReal_restrict_apply (cell_measurable n j)]
  have hs : {x : ℝ | column n x = j} ∩ Ico 0 1 ⊆
      Ico ((j : ℝ) / (n + 1 : ℝ)) ((j + 1 : ℝ) / (n + 1 : ℝ)) := by
    rintro x ⟨hj, hx, _⟩
    change ⌊x * (n + 1 : ℝ)⌋₊ = j at hj
    subst j
    exact ⟨(div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg hx hd.le)),
      (lt_div_iff₀ hd).mpr (Nat.lt_floor_add_one _)⟩
  apply (measureReal_mono (μ := volume) hs (measure_Ico_lt_top.ne)).trans
  rw [Real.volume_real_Ico, ← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]

lemma mean_bound (k : ℕ) : (∫ p, p k ∂law) ≤ envelope k := by
  let n := (Nat.unpair k).1
  let j := (Nat.unpair k).2
  have he : (fun x => posterior x k) =
      {x : ℝ | column n x = j}.indicator (fun _ => weight n) := by
    funext x
    simp [indicator_apply, posterior, n, j]
  rw [law, integral_map posterior_measurable.aemeasurable
    (measurable_pi_apply k).aestronglyMeasurable, he,
    integral_indicator_const _ (cell_measurable n j), smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (cell_bound n j) (weight_pos n).le).trans
  change _ ≤ weight n / (n + 1 : ℝ)
  exact le_of_eq (by ring)

lemma value_at_mean : uncertainty envelope (fun k => ∫ p, p k ∂law) = 0 := by
  apply ite_eq_left
  exact ⟨1, fun k => by simpa using mean_bound k⟩

lemma integrable_uncertainty : Integrable (uncertainty envelope) law := by
  rw [law, integrable_map_measure (measurable_uncertainty envelope).aestronglyMeasurable
    posterior_measurable.aemeasurable]
  have h : uncertainty envelope ∘ posterior = fun _ : ℝ => (1 : ℝ) :=
    funext posterior_one
  rw [h]
  exact integrable_const _

lemma expected_value : (∫ p, uncertainty envelope p ∂law) = 1 := by
  rw [law, integral_map posterior_measurable.aemeasurable
    (measurable_uncertainty envelope).aestronglyMeasurable]
  simp [posterior_one]

end CountableSignal

open CountableSignal

theorem BR.solution : Boundless.Problems.Curated.JensenFailureCountableSpace.Goal := by
  refine ⟨uncertainty envelope, measurable_uncertainty _, fun p _ => (uncertainty_unit _ p).1,
    uncertainty_dirac _ envelope_pos, concave_uncertainty _ envelope_pos,
    law, law_probability, law_supported, integrable_uncertainty, ?_⟩
  rw [value_at_mean, expected_value]
  exact zero_lt_one
