import Boundless.Problems.ReserveLean.W46DataGumbelPareto
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BoundlessResearch.Emerging46.Gumbel
open MeasureTheory Set
open scoped BigOperators ENNReal

set_option maxHeartbeats 1000000

private noncomputable def norm {n : ℕ} (v : Fin n → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : 0 < ∑ j, v j) : ProbabilityVector n :=
  ⟨fun j => v j / ∑ k, v k, fun j => div_nonneg (hv j) hs.le, by
    rw [← Finset.sum_div, div_self (ne_of_gt hs)]⟩

private theorem norm_ratio {n : ℕ} (v : Fin n → ℝ) (hv) (hs)
    (i j : Fin n) (hi : 0 < v i) :
    (norm v hv hs).val j / (norm v hv hs).val i = v j / v i := by
  change (v j / _) / (v i / _) = v j / v i
  field_simp [ne_of_gt hs, ne_of_gt hi]

private theorem inv_sum_ratio {n : ℕ} (p : ProbabilityVector n)
    (i : Fin n) (_hi : 0 < p.val i) :
    (∑ j, p.val j / p.val i)⁻¹ = p.val i := by
  rw [← Finset.sum_div, p.property.2, one_div, inv_inv]

private noncomputable def term {n : ℕ} (p q : ProbabilityVector n) (i : Fin n) : ℝ :=
  if 0 < p.val i ∧ 0 < q.val i then
    (∑ j, max (p.val j / p.val i) (q.val j / q.val i))⁻¹ else 0

private def event {n : ℕ} (f : Sampler n) (p : ProbabilityVector n) (i : Fin n) :
    Set ℝ := {x | f p x = i}

private noncomputable def mass (s : Set ℝ) : ℝ := sharedSeed.real s

private instance : IsFiniteMeasure sharedSeed := by
  unfold sharedSeed
  infer_instance

private theorem marginal {n : ℕ} {f : Sampler n} (hf : HasExactMarginals f)
    (p : ProbabilityVector n) (i : Fin n) : mass (event f p i) = p.val i := by
  unfold mass Measure.real event
  rw [(hf p i).2, ENNReal.toReal_ofReal (p.property.1 i)]

private theorem collision_as_sum {n : ℕ} {f : Sampler n}
    (hf : HasExactMarginals f) (p q : ProbabilityVector n) :
    collision f p q = ∑ i, mass (event f p i ∩ event f q i) := by
  have hset : {r | f p r = f q r} = ⋃ i, event f p i ∩ event f q i := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, event]
    exact ⟨fun e => ⟨f p x, rfl, e.symm⟩, fun ⟨_, a, b⟩ => a.trans b.symm⟩
  have hm : ∀ i, MeasurableSet (event f p i ∩ event f q i) :=
    fun i => (hf p i).1.inter (hf q i).1
  have hd : Pairwise (fun i j => Disjoint (event f p i ∩ event f q i) (event f p j ∩ event f q j)) := by
    intro i j ne
    rw [Set.disjoint_left]
    intro x a b
    exact ne (a.1.symm.trans b.1)
  unfold collision
  rw [hset, measure_iUnion hd hm, tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

/-- Pairing a distribution with its conditional restriction attains the exact marginal
upper bound. A dominating sampler must match each retained atom almost surely. -/
private theorem ae_inclusion {n : ℕ} {f : Sampler n}
    (hf : HasExactMarginals f)
    (dom : ∀ p q, gumbelCollision p q ≤ collision f p q)
    (p : ProbabilityVector n) (S : Fin n → Prop) [DecidablePred S]
    (hS : 0 < ∑ j, if S j then p.val j else 0) (i : Fin n) (hi : S i) :
    ∀ᵐ x ∂sharedSeed, f p x = i →
      f (norm (fun j => if S j then p.val j else 0)
        (fun j => by split <;> first | exact p.property.1 j | exact le_rfl) hS) x = i := by
  classical
  let v : Fin n → ℝ := fun j => if S j then p.val j else 0
  have hv : ∀ j, 0 ≤ v j := fun j => by dsimp [v]; split <;> first | exact p.property.1 j | exact le_rfl
  let b := norm v hv hS
  change ∀ᵐ x ∂sharedSeed, f p x = i → f b x = i
  have ht (j : Fin n) : term p b j = v j := by
    by_cases hj : S j
    · by_cases hp : 0 < p.val j
      · have hvj : v j = p.val j := ite_eq_left hj
        have hb : 0 < b.val j := by
          change 0 < v j / ∑ k, v k
          exact div_pos (by simpa only [hvj] using hp) hS
        rw [term, ite_eq_left ⟨hp, hb⟩, hvj]
        refine Eq.trans ?_ (inv_sum_ratio p j hp)
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        apply max_eq_left
        rw [norm_ratio v hv hS j k (by simpa only [hvj] using hp), hvj]
        apply div_le_div_of_nonneg_right _ hp.le
        dsimp [v]
        split <;> first | exact le_rfl | exact p.property.1 k
      · have hp0 : p.val j = 0 := le_antisymm (le_of_not_gt hp) (p.property.1 j)
        simp [term, v, hj, hp0]
    · have hvj : v j = 0 := ite_eq_right hj
      have hb : b.val j = 0 := by
        change v j / _ = 0
        rw [hvj, zero_div]
      simp [term, hb, hvj]
  have hub (j : Fin n) : mass (event f p j ∩ event f b j) ≤ v j := by
    by_cases hj : S j
    · rw [show v j = p.val j from ite_eq_left hj, ← marginal hf p j]
      exact measureReal_mono inter_subset_left
    · have hvj : v j = 0 := ite_eq_right hj
      have hb : b.val j = 0 := by
        change v j / _ = 0
        rw [hvj, zero_div]
      rw [hvj, ← hb, ← marginal hf b j]
      exact measureReal_mono inter_subset_right
  have hle : (∑ j, v j) ≤ ∑ j, mass (event f p j ∩ event f b j) := by
    have h := dom p b
    rw [collision_as_sum hf] at h
    change (∑ j, term p b j) ≤ _ at h
    simpa only [ht] using h
  have he : mass (event f p i ∩ event f b i) = p.val i := by
    rw [← show v i = p.val i from ite_eq_left hi]
    by_contra h
    have hs := Finset.sum_lt_sum (fun j _ => hub j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hub i) h⟩
    exact (not_lt_of_ge hle) hs
  have hd : mass (event f p i \ event f b i) = 0 := by
    have hadd := measureReal_sdiff_add_inter
      (μ := sharedSeed) (s := event f p i) (hf b i).1
    change mass (event f p i \ event f b i) +
      mass (event f p i ∩ event f b i) = mass (event f p i) at hadd
    rw [marginal hf, he] at hadd
    linarith
  rw [ae_iff]
  simp only [not_imp]
  change sharedSeed (event f p i \ event f b i) = 0
  unfold mass Measure.real at hd
  rw [ENNReal.toReal_eq_zero_iff] at hd
  exact hd.resolve_right (measure_ne_top _ _)


private def cut {n : ℕ} (p : ProbabilityVector n) (i k j : Fin n) : ℝ :=
  if j = i ∨ j = k then p.val j else 0

private theorem cut_nonneg {n : ℕ} (p : ProbabilityVector n) (i k j : Fin n) :
    0 ≤ cut p i k j := by
  unfold cut
  split <;> first | exact p.property.1 j | exact le_rfl

private theorem pos_sum {n : ℕ} (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (i : Fin n) (hi : 0 < v i) : 0 < ∑ j, v j :=
  hi.trans_le (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i))

private theorem cut_pos {n : ℕ} (p : ProbabilityVector n) (i k : Fin n)
    (hi : 0 < p.val i) : 0 < ∑ j, cut p i k j :=
  pos_sum _ (cut_nonneg p i k) i (by simpa [cut] using hi)

private noncomputable def pair {n : ℕ} (p : ProbabilityVector n) (i k : Fin n)
    (hi : 0 < p.val i) : ProbabilityVector n :=
  norm (cut p i k) (cut_nonneg p i k) (cut_pos p i k hi)

/-- A two-coordinate conditional vector is determined by one likelihood ratio. -/
private theorem pair_same {n : ℕ} (p q : ProbabilityVector n) (i k : Fin n)
    (hp : 0 < p.val i) (hq : 0 < q.val i)
    (hr : p.val k / p.val i = q.val k / q.val i) :
    pair p i k hp = pair q i k hq := by
  have he (j : Fin n) : cut p i k j / p.val i = cut q i k j / q.val i := by
    by_cases hji : j = i
    · subst j
      simp [cut, ne_of_gt hp, ne_of_gt hq]
    by_cases hjk : j = k
    · subst j
      simpa [cut] using hr
    simp [cut, hji, hjk]
  have hs : (∑ j, cut p i k j) / p.val i = (∑ j, cut q i k j) / q.val i := by
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => he j)
  apply Subtype.ext
  funext j
  change cut p i k j / (∑ l, cut p i k l) = cut q i k j / (∑ l, cut q i k l)
  calc
    _ = (cut p i k j / p.val i) / ((∑ l, cut p i k l) / p.val i) := by
      field_simp [ne_of_gt hp, ne_of_gt (cut_pos p i k hp)]
    _ = (cut q i k j / q.val i) / ((∑ l, cut q i k l) / q.val i) := by rw [he, hs]
    _ = _ := by field_simp [ne_of_gt hq, ne_of_gt (cut_pos q i k hq)]

private theorem ae_pair {n : ℕ} {f : Sampler n}
    (hf : HasExactMarginals f)
    (dom : ∀ p q, gumbelCollision p q ≤ collision f p q)
    (p : ProbabilityVector n) (i k : Fin n) (hi : 0 < p.val i) :
    ∀ᵐ x ∂sharedSeed,
        (f p x = i → f (pair p i k hi) x = i) ∧
        (f p x = k → f (pair p i k hi) x = k) := by
  have a := ae_inclusion hf dom p (fun j => j = i ∨ j = k) (cut_pos p i k hi) i (Or.inl rfl)
  have b := ae_inclusion hf dom p (fun j => j = i ∨ j = k) (cut_pos p i k hi) k (Or.inr rfl)
  exact a.and b

/-- The normalized ratio-wise maximum gives an upper bound for each coordinate
of the collision independently. -/
private theorem intersection_bound {n : ℕ} {f : Sampler n}
    (hf : HasExactMarginals f)
    (dom : ∀ p q, gumbelCollision p q ≤ collision f p q)
    (p q : ProbabilityVector n) (i : Fin n) :
    mass (event f p i ∩ event f q i) ≤ term p q i := by
  by_cases h : 0 < p.val i ∧ 0 < q.val i
  · let v : Fin n → ℝ := fun j => max (p.val j / p.val i) (q.val j / q.val i)
    have hv (j) : 0 ≤ v j := (div_nonneg (p.property.1 j) h.1.le).trans (le_max_left _ _)
    have hvi : v i = 1 := by simp [v, ne_of_gt h.1, ne_of_gt h.2]
    have h1 : 0 < v i := by rw [hvi]; exact zero_lt_one
    let r := norm v hv (pos_sum v hv i h1)
    have hri : 0 < r.val i := div_pos h1 (pos_sum v hv i h1)
    have hae (k : Fin n) : ∀ᵐ x ∂sharedSeed,
        f p x = i → f q x = i → f r x = k → k = i := by
      have ar := ae_pair hf dom r i k hri
      have ap := ae_pair hf dom p i k h.1
      have aq := ae_pair hf dom q i k h.2
      have hr : r.val k / r.val i = v k := by
        rw [norm_ratio v hv _ i k h1, hvi, div_one]
      filter_upwards [ar, ap, aq] with x xr xp xq xpi xqi xrk
      rcases le_total (p.val k / p.val i) (q.val k / q.val i) with hl | hl
      · have he : pair r i k hri = pair q i k h.2 :=
          pair_same r q i k hri h.2 (hr.trans (max_eq_right hl))
        apply (xr.2 xrk).symm.trans; rw [he]; exact xq.1 xqi
      · have he : pair r i k hri = pair p i k h.1 :=
          pair_same r p i k hri h.1 (hr.trans (max_eq_left hl))
        apply (xr.2 xrk).symm.trans; rw [he]; exact xp.1 xpi
    have hall : ∀ᵐ x ∂sharedSeed, ∀ k, f p x = i → f q x = i → f r x = k → k = i :=
      ae_all_iff.2 hae
    have hin : event f p i ∩ event f q i ≤ᵐ[sharedSeed] event f r i := by
      filter_upwards [hall] with x hx hx'
      exact hx (f r x) hx'.1 hx'.2 rfl
    have hb : mass (event f p i ∩ event f q i) ≤ mass (event f r i) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hin)
    rw [marginal hf r i] at hb
    have hr : r.val i = term p q i := by
      change v i / (∑ j, v j) = _
      rw [hvi, term, ite_eq_left h, one_div]
    simpa only [hr] using hb
  · rw [term, ite_eq_right h]
    rcases not_and_or.mp h with hp | hq
    · have hp0 := le_antisymm (le_of_not_gt hp) (p.property.1 i)
      rw [← hp0, ← marginal hf p i]
      exact measureReal_mono inter_subset_left
    · have hq0 := le_antisymm (le_of_not_gt hq) (q.property.1 i)
      rw [← hq0, ← marginal hf q i]
      exact measureReal_mono inter_subset_right

/-- The exact catalogue proposition, on the unmodified target module. -/
theorem solution : GumbelParetoOptimal := by
  intro n _ f hf dom p q
  rw [collision_as_sum hf]
  exact Finset.sum_le_sum (fun i _ => intersection_bound hf dom p q i)

end BoundlessResearch.Emerging46.Gumbel

theorem BR.solution : BoundlessResearch.Emerging46.Gumbel.GumbelParetoOptimal :=
  BoundlessResearch.Emerging46.Gumbel.solution
