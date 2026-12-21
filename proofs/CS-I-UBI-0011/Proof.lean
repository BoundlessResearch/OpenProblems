import Boundless.Problems.Curated.SinrNoFreeHole
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Compactness.Compact

namespace Boundless.Problems.Curated.SinrNoFreeHole

private lemma dist_sq_eq_coords (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq]

private noncomputable def shiftX (p : Plane) (t : ℝ) : Plane :=
  p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def shiftY (p : Plane) (t : ℝ) : Plane :=
  p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma shiftX_zero (p : Plane) : shiftX p 0 = p := by
  simp [shiftX]

private lemma shiftY_zero (p : Plane) : shiftY p 0 = p := by
  simp [shiftY]

private lemma shiftX_apply_zero (p : Plane) (t : ℝ) : shiftX p t 0 = p 0 + t := by
  simp [shiftX]

private lemma shiftX_apply_one (p : Plane) (t : ℝ) : shiftX p t 1 = p 1 := by
  simp [shiftX]

private lemma shiftY_apply_zero (p : Plane) (t : ℝ) : shiftY p t 0 = p 0 := by
  simp [shiftY]

private lemma shiftY_apply_one (p : Plane) (t : ℝ) : shiftY p t 1 = p 1 + t := by
  simp [shiftY]

private lemma continuous_shiftX (p : Plane) : Continuous (shiftX p) :=
  continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_shiftY (p : Plane) : Continuous (shiftY p) :=
  continuous_const.add (continuous_id.smul continuous_const)

private lemma isLocalMax_comp_shift {g : Plane → ℝ} {γ : ℝ → Plane} {p0 : Plane}
    (hmax : IsLocalMax g p0) (hcont : Continuous γ) (h0 : γ 0 = p0) :
    IsLocalMax (fun t => g (γ t)) 0 := by
  have hcomp : Filter.Tendsto γ (nhds 0) (nhds p0) := by
    rw [← h0]
    exact hcont.continuousAt
  have h1 : ∀ᶠ t in nhds (0 : ℝ), g (γ t) ≤ g p0 := hcomp.eventually hmax
  simpa [IsLocalMax, IsMaxFilter, h0] using h1

private lemma continuousOn_sum_finset {ι : Type*} [DecidableEq ι] (t : Finset ι)
    {f : ι → Plane → ℝ} {C : Set Plane} (hf : ∀ j ∈ t, ContinuousOn (f j) C) :
    ContinuousOn (fun x => ∑ j ∈ t, f j x) C := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : Plane => (0 : ℝ)) C)
  | insert a s ha ih =>
    have h1 : ContinuousOn (f a) C := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun x => ∑ j ∈ s, f j x) C :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun x _ => by simp [Finset.sum_insert ha]

private lemma eventually_all_finset_mem {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (t : Finset ι) {P : ι → α → Prop} (hP : ∀ j ∈ t, ∀ᶠ x in l, P j x) :
    ∀ᶠ x in l, ∀ j ∈ t, P j x := by
  induction t using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall fun _ _ hj => False.elim (Finset.notMem_empty _ hj)
  | insert a s ha ih =>
    have h1 : ∀ᶠ x in l, P a x := hP a (Finset.mem_insert_self a s)
    have h2 : ∀ᶠ x in l, ∀ j ∈ s, P j x := ih fun j hj => hP j (Finset.mem_insert_of_mem hj)
    filter_upwards [h1, h2] with x hx1 hx2 j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hx1
    · exact hx2 j hjs

/-- If a 1D function has a local maximum at `0` and has first and second derivatives at `0`,
then its second derivative at `0` is `≤ 0`. -/
private lemma second_deriv_nonpos_of_isLocalMax {f f' : ℝ → ℝ} {f'' : ℝ}
    (hmax : IsLocalMax f 0)
    (hf' : ∀ᶠ t in nhds 0, HasDerivAt f (f' t) t)
    (hf'' : HasDerivAt f' f'' 0) :
    f'' ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hf'0 : f' 0 = 0 := hmax.hasDerivAt_eq_zero hf'.self_of_nhds
  have hpos_slope : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < t⁻¹ • (f' (0 + t) - f' 0) :=
    hf''.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hlt)
  have hf'_pos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < f' t := by
    filter_upwards [hpos_slope, self_mem_nhdsWithin] with t ht htpos
    rw [smul_eq_mul, zero_add, hf'0, sub_zero] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  have hcomb : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      f t ≤ f 0 ∧ HasDerivAt f (f' t) t ∧ 0 < f' t := by
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hf', hf'_pos] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  rcases hcomb with ⟨δ, hδ, hprop⟩
  set b := δ / 2 with hb_def
  have hb_pos : 0 < b := half_pos hδ
  have hb_lt : b < δ := half_lt_self hδ
  have hcont : ContinuousOn f (Set.Icc 0 b) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact hf'.self_of_nhds.continuousAt.continuousWithinAt
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hx_dist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact lt_of_le_of_lt hx.2 hb_lt
      exact (hprop hx_dist hx_pos).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 b) := by
    intro x hx
    have hx_dist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_trans hx.2 hb_lt
    exact (hprop hx_dist hx.1).2.1.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hb_pos hcont hdiff
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact lt_trans hc_mem.2 hb_lt
  have hc_prop := hprop hc_dist hc_mem.1
  have hderiv_c : deriv f c = f' c := hc_prop.2.1.deriv
  have hb_dist : dist b 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hb_pos]
    exact hb_lt
  have hfb_le : f b ≤ f 0 := (hprop hb_dist hb_pos).1
  have hslope_le : (f b - f 0) / (b - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb_le) (le_of_lt (by linarith))
  linarith [hc_prop.2.2, hderiv_c, hc_eq, hslope_le]

private noncomputable def ratTerm (a b c d t : ℝ) : ℝ :=
  ((t + a) ^ 2 + b ^ 2) / ((t + c) ^ 2 + d ^ 2)

private noncomputable def ratTermDeriv (a b c d t : ℝ) : ℝ :=
  (2 * (t + a) * ((t + c) ^ 2 + d ^ 2) - ((t + a) ^ 2 + b ^ 2) * (2 * (t + c))) /
    ((t + c) ^ 2 + d ^ 2) ^ 2

private lemma hasDerivAt_ratTerm (a b c d t : ℝ) (hden : (t + c) ^ 2 + d ^ 2 ≠ 0) :
    HasDerivAt (ratTerm a b c d) (ratTermDeriv a b c d t) t := by
  unfold ratTerm ratTermDeriv
  have hnum : HasDerivAt (fun s => (s + a) ^ 2 + b ^ 2) (2 * (t + a)) t := by
    simpa [mul_one] using (((hasDerivAt_id t).add_const a).pow 2).add_const (b ^ 2)
  have hden' : HasDerivAt (fun s => (s + c) ^ 2 + d ^ 2) (2 * (t + c)) t := by
    simpa [mul_one] using (((hasDerivAt_id t).add_const c).pow 2).add_const (d ^ 2)
  exact hnum.div hden' hden

private noncomputable def ratTermDeriv2Zero (a b c d : ℝ) : ℝ :=
  ((2 * (c ^ 2 + d ^ 2) - 2 * (a ^ 2 + b ^ 2)) * (c ^ 2 + d ^ 2) ^ 2 -
    (2 * a * (c ^ 2 + d ^ 2) - (a ^ 2 + b ^ 2) * (2 * c)) *
      (2 * (c ^ 2 + d ^ 2) * (2 * c))) /
    (c ^ 2 + d ^ 2) ^ 4

private lemma hasDerivAt_ratTermDeriv_zero (a b c d : ℝ) (hden : c ^ 2 + d ^ 2 ≠ 0) :
    HasDerivAt (ratTermDeriv a b c d) (ratTermDeriv2Zero a b c d) 0 := by
  unfold ratTermDeriv ratTermDeriv2Zero
  have ht1 : HasDerivAt (fun s => s + a) 1 0 := (hasDerivAt_id 0).add_const a
  have ht2 : HasDerivAt (fun s => s + c) 1 0 := (hasDerivAt_id 0).add_const c
  have hA : HasDerivAt (fun s => (s + a) ^ 2 + b ^ 2) (2 * (0 + a)) 0 := by
    simpa [mul_one] using (ht1.pow 2).add_const (b ^ 2)
  have hB : HasDerivAt (fun s => (s + c) ^ 2 + d ^ 2) (2 * (0 + c)) 0 := by
    simpa [mul_one] using (ht2.pow 2).add_const (d ^ 2)
  have hP1 : HasDerivAt (fun s => 2 * (s + a) * ((s + c) ^ 2 + d ^ 2))
      ((2 * 1) * ((0 + c) ^ 2 + d ^ 2) + 2 * (0 + a) * (2 * (0 + c))) 0 :=
    (ht1.const_mul 2).mul hB
  have hP2 : HasDerivAt (fun s => ((s + a) ^ 2 + b ^ 2) * (2 * (s + c)))
      ((2 * (0 + a)) * (2 * (0 + c)) + ((0 + a) ^ 2 + b ^ 2) * (2 * 1)) 0 :=
    hA.mul (ht2.const_mul 2)
  have hNum : HasDerivAt
      (fun s => 2 * (s + a) * ((s + c) ^ 2 + d ^ 2) - ((s + a) ^ 2 + b ^ 2) * (2 * (s + c)))
      (2 * (c ^ 2 + d ^ 2) - 2 * (a ^ 2 + b ^ 2)) 0 := by
    convert hP1.sub hP2 using 1
    ring
  have hDen : HasDerivAt (fun s => ((s + c) ^ 2 + d ^ 2) ^ 2)
      (2 * (c ^ 2 + d ^ 2) * (2 * c)) 0 := by
    convert hB.pow 2 using 1
    ring
  have hDenNe : ((0 + c) ^ 2 + d ^ 2) ^ 2 ≠ 0 := by
    simpa [zero_add] using pow_ne_zero 2 hden
  convert hNum.div hDen hDenNe using 1
  simp only [zero_add]
  ring

private lemma ratTerm_laplacian_identity (a b c d : ℝ) (hden : c ^ 2 + d ^ 2 ≠ 0) :
    ratTermDeriv2Zero a b c d + ratTermDeriv2Zero b a d c =
      4 * ((a - c) ^ 2 + (b - d) ^ 2) / (c ^ 2 + d ^ 2) ^ 2 := by
  unfold ratTermDeriv2Zero
  have hden' : d ^ 2 + c ^ 2 ≠ 0 := by rwa [add_comm]
  field_simp [hden, hden']
  ring

private noncomputable def potential {n : ℕ} (s : Fin n → Plane) (ψ : Fin n → ℝ) (N β : ℝ)
    (i : Fin n) (p : Plane) : ℝ :=
  β * ((∑ j ∈ Finset.univ.erase i, ψ j * (dist (s i) p ^ 2 / dist (s j) p ^ 2)) +
    N * dist (s i) p ^ 2) - ψ i

private lemma continuousOn_potential {n : ℕ} (s : Fin n → Plane) (ψ : Fin n → ℝ) (N β : ℝ)
    (i : Fin n) (C : Set Plane) (hfree : ∀ j, s j ∉ C) :
    ContinuousOn (potential s ψ N β i) C := by
  unfold potential
  refine (continuousOn_const.mul ?_).sub continuousOn_const
  refine ContinuousOn.add ?_
    (continuousOn_const.mul ((continuous_const.dist continuous_id).pow 2).continuousOn)
  refine continuousOn_sum_finset (Finset.univ.erase i) fun j _ => continuousOn_const.mul ?_
  refine ContinuousOn.div ((continuous_const.dist continuous_id).pow 2).continuousOn
    ((continuous_const.dist continuous_id).pow 2).continuousOn ?_
  intro p hp
  have hne : s j ≠ p := fun h => hfree j (h ▸ hp)
  exact pow_ne_zero 2 (dist_ne_zero.mpr hne)

private lemma mem_reception_iff_potential_nonpos {n : ℕ} (s : Fin n → Plane) (ψ : Fin n → ℝ)
    (hψ : ∀ j, 0 < ψ j) (N : ℝ) (hN : 0 ≤ N) (hNn : 0 < N ∨ 2 ≤ n) (β : ℝ) (i : Fin n)
    (p : Plane) (hp : ∀ j, s j ≠ p) :
    p ∈ Reception s ψ N β i ↔ potential s ψ N β i p ≤ 0 := by
  have hdist_pos : ∀ j, 0 < dist (s j) p ^ 2 := fun j => sq_pos_of_pos (dist_pos.mpr (hp j))
  have hden_pos : 0 < (∑ j ∈ Finset.univ.erase i, ψ j * (dist (s j) p ^ 2)⁻¹) + N := by
    rcases hNn with hNpos | hn2
    · have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ψ j * (dist (s j) p ^ 2)⁻¹ :=
        Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hψ j)) (inv_nonneg.mpr (le_of_lt (hdist_pos j)))
      linarith
    · have hcard : 0 < (Finset.univ.erase i : Finset (Fin n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hcard
      have hterm_pos : 0 < ψ j0 * (dist (s j0) p ^ 2)⁻¹ :=
        mul_pos (hψ j0) (inv_pos.mpr (hdist_pos j0))
      have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i, ψ j * (dist (s j) p ^ 2)⁻¹ :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun j _ => mul_nonneg (le_of_lt (hψ j)) (inv_nonneg.mpr (le_of_lt (hdist_pos j)))) hj0)
      linarith
  have hdi_pos : 0 < dist (s i) p ^ 2 := hdist_pos i
  have h1 : ψ i * (dist (s i) p ^ 2)⁻¹ * dist (s i) p ^ 2 = ψ i := by
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hdi_pos), mul_one]
  have h2 : β * ((∑ j ∈ Finset.univ.erase i, ψ j * (dist (s j) p ^ 2)⁻¹) + N) * dist (s i) p ^ 2 =
      β * ((∑ j ∈ Finset.univ.erase i, ψ j * (dist (s i) p ^ 2 / dist (s j) p ^ 2)) +
        N * dist (s i) p ^ 2) := by
    rw [mul_assoc, add_mul, Finset.sum_mul]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [Reception, Set.mem_ofPred_eq, sinr, potential]
  constructor
  · rintro ⟨_, h⟩
    rw [le_div_iff₀ hden_pos] at h
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hdi_pos)
    linarith
  · intro h
    refine ⟨hp, ?_⟩
    rw [le_div_iff₀ hden_pos]
    have hmul : β * ((∑ j ∈ Finset.univ.erase i, ψ j * (dist (s j) p ^ 2)⁻¹) + N) * dist (s i) p ^ 2 ≤
        ψ i * (dist (s i) p ^ 2)⁻¹ * dist (s i) p ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul hdi_pos

private lemma slice_second_deriv_nonpos {n : ℕ} (ψ : Fin n → ℝ) (N β : ℝ) (i : Fin n)
    (a b : Fin n → ℝ) (hden : ∀ j, 0 < a j ^ 2 + b j ^ 2)
    (f : ℝ → ℝ)
    (hf_eq : f = fun t => β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTerm (a i) (b i) (a j) (b j) t) +
      N * ((t + a i) ^ 2 + b i ^ 2)) - ψ i)
    (hmax : IsLocalMax f 0) :
    β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (a i) (b i) (a j) (b j)) + N * 2) ≤ 0 := by
  let f' : ℝ → ℝ := fun t =>
    β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv (a i) (b i) (a j) (b j) t) +
      N * (2 * (t + a i)))
  have hden_nhds : ∀ j, ∀ᶠ t in nhds (0 : ℝ), (t + a j) ^ 2 + b j ^ 2 ≠ 0 := by
    intro j
    have hcont_d : Continuous (fun t : ℝ => (t + a j) ^ 2 + b j ^ 2) :=
      ((continuous_id.add continuous_const).pow 2).add continuous_const
    have h0 : (0 + a j) ^ 2 + b j ^ 2 ≠ 0 := by
      simpa [zero_add] using ne_of_gt (hden j)
    exact hcont_d.continuousAt.eventually_ne h0
  have hf'_nhds : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt f (f' t) t := by
    have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ j ∈ Finset.univ.erase i, (t + a j) ^ 2 + b j ^ 2 ≠ 0 :=
      eventually_all_finset_mem _ fun j _ => hden_nhds j
    filter_upwards [hall] with t ht
    rw [hf_eq]
    have hsum : HasDerivAt
        (fun s => ∑ j ∈ Finset.univ.erase i, ψ j * ratTerm (a i) (b i) (a j) (b j) s)
        (∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv (a i) (b i) (a j) (b j) t) t := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      exact (hasDerivAt_ratTerm (a i) (b i) (a j) (b j) t (ht j hj)).const_mul (ψ j)
    have hquad : HasDerivAt (fun s => N * ((s + a i) ^ 2 + b i ^ 2)) (N * (2 * (t + a i))) t := by
      have h1 : HasDerivAt (fun s => (s + a i) ^ 2 + b i ^ 2) (2 * (t + a i)) t := by
        simpa [mul_one] using (((hasDerivAt_id t).add_const (a i)).pow 2).add_const (b i ^ 2)
      exact h1.const_mul N
    exact ((hsum.add hquad).const_mul β).sub_const (ψ i)
  have hf'' : HasDerivAt f'
      (β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (a i) (b i) (a j) (b j)) + N * 2)) 0 := by
    have hsum : HasDerivAt
        (fun s => ∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv (a i) (b i) (a j) (b j) s)
        (∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (a i) (b i) (a j) (b j)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (hasDerivAt_ratTermDeriv_zero (a i) (b i) (a j) (b j)
        (ne_of_gt (hden j))).const_mul (ψ j)
    have hlin : HasDerivAt (fun s => N * (2 * (s + a i))) (N * 2) 0 := by
      simpa [mul_one] using (((hasDerivAt_id 0).add_const (a i)).const_mul 2).const_mul N
    exact (hsum.add hlin).const_mul β
  exact second_deriv_nonpos_of_isLocalMax hmax hf'_nhds hf''

/-- The auxiliary potential cannot have a local maximum at any station-free point. -/
private lemma not_isLocalMax_potential {n : ℕ} (s : Fin n → Plane) (hs : Function.Injective s)
    (ψ : Fin n → ℝ) (hψ : ∀ j, 0 < ψ j) (N : ℝ) (hN : 0 ≤ N) (hNn : 0 < N ∨ 2 ≤ n)
    (β : ℝ) (hβ : 1 ≤ β) (i : Fin n) (p0 : Plane) (hfree : ∀ j, s j ≠ p0)
    (hmax_local : IsLocalMax (potential s ψ N β i) p0) : False := by
  have hmaxX : IsLocalMax (fun t => potential s ψ N β i (shiftX p0 t)) 0 :=
    isLocalMax_comp_shift hmax_local (continuous_shiftX p0) (shiftX_zero p0)
  have hmaxY : IsLocalMax (fun t => potential s ψ N β i (shiftY p0 t)) 0 :=
    isLocalMax_comp_shift hmax_local (continuous_shiftY p0) (shiftY_zero p0)
  let a : Fin n → ℝ := fun j => p0 0 - s j 0
  let b : Fin n → ℝ := fun j => p0 1 - s j 1
  have hden_pos : ∀ j, 0 < a j ^ 2 + b j ^ 2 := by
    intro j
    have hd : dist (s j) p0 ^ 2 = a j ^ 2 + b j ^ 2 := by
      rw [dist_sq_eq_coords]; dsimp [a, b]; ring
    rw [← hd]
    exact sq_pos_of_pos (dist_pos.mpr (hfree j))
  have hden_pos_sym : ∀ j, 0 < b j ^ 2 + a j ^ 2 := fun j => by
    rw [add_comm]; exact hden_pos j
  have hsliceX : (fun t => potential s ψ N β i (shiftX p0 t)) =
      fun t => β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTerm (a i) (b i) (a j) (b j) t) +
        N * ((t + a i) ^ 2 + b i ^ 2)) - ψ i := by
    funext t
    unfold potential ratTerm
    have hdist : ∀ j, dist (s j) (shiftX p0 t) ^ 2 = (t + a j) ^ 2 + b j ^ 2 := by
      intro j
      rw [dist_sq_eq_coords, shiftX_apply_zero, shiftX_apply_one]
      dsimp [a, b]; ring
    simp_rw [hdist]
  have hsliceY : (fun t => potential s ψ N β i (shiftY p0 t)) =
      fun t => β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTerm (b i) (a i) (b j) (a j) t) +
        N * ((t + b i) ^ 2 + a i ^ 2)) - ψ i := by
    funext t
    unfold potential ratTerm
    have hdist : ∀ j, dist (s j) (shiftY p0 t) ^ 2 = (t + b j) ^ 2 + a j ^ 2 := by
      intro j
      rw [dist_sq_eq_coords, shiftY_apply_zero, shiftY_apply_one]
      dsimp [a, b]; ring
    simp_rw [hdist]
  have hleX := slice_second_deriv_nonpos ψ N β i a b hden_pos _ hsliceX hmaxX
  have hleY := slice_second_deriv_nonpos ψ N β i b a hden_pos_sym _ hsliceY hmaxY
  have hlap_eq :
      β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (a i) (b i) (a j) (b j)) + N * 2) +
      β * ((∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (b i) (a i) (b j) (a j)) + N * 2) =
      β * ((∑ j ∈ Finset.univ.erase i,
        ψ j * (4 * ((a i - a j) ^ 2 + (b i - b j) ^ 2) / (a j ^ 2 + b j ^ 2) ^ 2)) + 4 * N) := by
    rw [← mul_add]
    congr 1
    have hsum_add :
        (∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (a i) (b i) (a j) (b j)) +
        (∑ j ∈ Finset.univ.erase i, ψ j * ratTermDeriv2Zero (b i) (a i) (b j) (a j)) =
        ∑ j ∈ Finset.univ.erase i,
          ψ j * (4 * ((a i - a j) ^ 2 + (b i - b j) ^ 2) / (a j ^ 2 + b j ^ 2) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add, ratTerm_laplacian_identity (a i) (b i) (a j) (b j) (ne_of_gt (hden_pos j))]
    linarith
  have hlap_pos :
      0 < β * ((∑ j ∈ Finset.univ.erase i,
        ψ j * (4 * ((a i - a j) ^ 2 + (b i - b j) ^ 2) / (a j ^ 2 + b j ^ 2) ^ 2)) + 4 * N) := by
    have hβ_pos : 0 < β := by linarith
    refine mul_pos hβ_pos ?_
    have hterm_nn : ∀ j ∈ Finset.univ.erase i,
        0 ≤ ψ j * (4 * ((a i - a j) ^ 2 + (b i - b j) ^ 2) / (a j ^ 2 + b j ^ 2) ^ 2) := by
      intro j _
      exact mul_nonneg (le_of_lt (hψ j))
        (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (sq_nonneg _))
    rcases hNn with hNpos | hn2
    · have hsum_nn := Finset.sum_nonneg hterm_nn
      linarith
    · have hcard : 0 < (Finset.univ.erase i : Finset (Fin n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hcard
      have hne_ij : j0 ≠ i := Finset.ne_of_mem_erase hj0
      have hs_ne : s i ≠ s j0 := fun h => hne_ij (hs h).symm
      have hsq_pos : 0 < (a i - a j0) ^ 2 + (b i - b j0) ^ 2 := by
        have hd : dist (s j0) (s i) ^ 2 = (a i - a j0) ^ 2 + (b i - b j0) ^ 2 := by
          rw [dist_sq_eq_coords]; dsimp [a, b]; ring
        rw [← hd]
        exact sq_pos_of_pos (dist_pos.mpr hs_ne.symm)
      have ht0_pos :
          0 < ψ j0 * (4 * ((a i - a j0) ^ 2 + (b i - b j0) ^ 2) / (a j0 ^ 2 + b j0 ^ 2) ^ 2) :=
        mul_pos (hψ j0)
          (div_pos (mul_pos (by norm_num) hsq_pos) (sq_pos_of_pos (hden_pos j0)))
      have hsum_pos :
          0 < ∑ j ∈ Finset.univ.erase i,
            ψ j * (4 * ((a i - a j) ^ 2 + (b i - b j) ^ 2) / (a j ^ 2 + b j ^ 2) ^ 2) :=
        lt_of_lt_of_le ht0_pos (Finset.single_le_sum hterm_nn hj0)
      linarith
  linarith

/-- Main theorem proving the No-Free-Hole conjecture in the plane (`α = 2`). -/
theorem goal_proved : Goal := by
  intro n s hs ψ hψ N hN hNn β hβ i C hC hfree hfront p hpC
  have hC_ne : C.Nonempty := ⟨p, hpC⟩
  have hcont : ContinuousOn (potential s ψ N β i) C := continuousOn_potential s ψ N β i C hfree
  obtain ⟨p0, hp0C, hp0max⟩ := hC.exists_isMaxOn hC_ne hcont
  have hp0_le : potential s ψ N β i p0 ≤ 0 := by
    by_cases hp0f : p0 ∈ frontier C
    · have hrec := hfront hp0f
      exact (mem_reception_iff_potential_nonpos s ψ hψ N hN hNn β i p0
        (fun j h => hfree j (h ▸ hp0C))).mp hrec
    · have hp0_int : p0 ∈ interior C := by
        have hcl : closure C = C := hC.isClosed.closure_eq
        rw [frontier, hcl] at hp0f
        exact by_contra fun hnot => hp0f ⟨hp0C, hnot⟩
      have hC_mem_nhds : C ∈ nhds p0 := mem_interior_iff_mem_nhds.mp hp0_int
      have hmax_local : IsLocalMax (potential s ψ N β i) p0 := by
        filter_upwards [hC_mem_nhds] with q hq
        exact hp0max hq
      exact False.elim (not_isLocalMax_potential s hs ψ hψ N hN hNn β hβ i p0
        (fun j h => hfree j (h ▸ hp0C)) hmax_local)
  have hp_le : potential s ψ N β i p ≤ 0 := le_trans (hp0max hpC) hp0_le
  exact (mem_reception_iff_potential_nonpos s ψ hψ N hN hNn β i p
    (fun j h => hfree j (h ▸ hpC))).mpr hp_le

end Boundless.Problems.Curated.SinrNoFreeHole

theorem BR.solution : Boundless.Problems.Curated.SinrNoFreeHole.Goal :=
  Boundless.Problems.Curated.SinrNoFreeHole.goal_proved
