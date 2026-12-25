import Boundless.Problems.Curated.FirstSelectionConstant
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Basic

namespace CSHR0040Proof

open MeasureTheory Filter Classical Boundless.Problems.Curated
open scoped Topology

private noncomputable def toPair (p : Fin 2 → ℝ) : ℝ × ℝ := (p 0, p 1)
private noncomputable def ofPair (z : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then z.1 else z.2

private lemma ofPair_toPair (p : Fin 2 → ℝ) : ofPair (toPair p) = p := by
  ext i
  fin_cases i <;> simp [toPair, ofPair]

private lemma ofPair_injective : Function.Injective ofPair := by
  intro a b h
  have h0 : ofPair a 0 = ofPair b 0 := congrFun h 0
  have h1 : ofPair a 1 = ofPair b 1 := congrFun h 1
  simp only [ofPair, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h0 h1
  ext <;> assumption

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1 hs0
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hs1

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → (ℝ × ℝ) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure (ℝ × ℝ))) :
    Integrable (fun z => ∑ i ∈ s, f i z) (volume : Measure (ℝ × ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero (ℝ × ℝ) ℝ (volume : Measure (ℝ × ℝ))
  | @insert a s has ih =>
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) =
        fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; rw [Finset.sum_insert has]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → (ℝ × ℝ) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure (ℝ × ℝ))) :
    ∫ z : ℝ × ℝ, ∑ i ∈ s, f i z = ∑ i ∈ s, ∫ z : ℝ × ℝ, f i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (f i) (volume : Measure (ℝ × ℝ)) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; rw [Finset.sum_insert has]
    rw [hsum, integral_add ha (integrable_finset_sum' s f hs), Finset.sum_insert has, ih hs]

private lemma constantHolds_one : FirstSelectionConstant.ConstantHolds 1 := by
  intro ε hε
  refine ⟨Nat.ceil (1 / (2 * ε)) + 4, fun S hS => ?_⟩
  set n : ℕ := S.card
  have hn4 : 4 ≤ n := le_trans (Nat.le_add_left 4 _) hS
  have hεn : (1 / 2 : ℝ) ≤ ε * (n : ℝ) := by
    have hceil : 1 / (2 * ε) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 4) hS)
    have h1 := mul_le_mul_of_nonneg_left hceil hε.le
    have h2 : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp [hε.ne']
    linarith
  let toR : (Fin 1 → ℝ) → ℝ := fun x => x 0
  let ofR : ℝ → (Fin 1 → ℝ) := fun t _ => t
  have htoR_inj : Function.Injective toR := fun x y h => by
    ext i
    rw [Fin.eq_zero i]
    exact h
  have hofR_inj : Function.Injective ofR := fun a b h => congrFun h 0
  let A : Finset ℝ := S.image toR
  have hA_card : A.card = n := Finset.card_image_of_injective S htoR_inj
  let iso : Fin n ≃o A := A.orderIsoOfFin hA_card
  let m : ℕ := n / 2
  have hm_lt : m < n := Nat.div_lt_self (by omega) (by norm_num)
  let p0 : ℝ := (iso ⟨m, hm_lt⟩).1
  refine ⟨ofR p0, ?_⟩
  let idx := Fin m × Fin (n - m - 1)
  let leftPt : Fin m → Fin 1 → ℝ := fun i => ofR (iso ⟨i.1, lt_trans i.2 hm_lt⟩).1
  let rightPt : Fin (n - m - 1) → Fin 1 → ℝ :=
    fun j => ofR (iso ⟨m + 1 + j.1, by omega⟩).1
  have hleft_lt : ∀ i : Fin m, (iso ⟨i.1, lt_trans i.2 hm_lt⟩).1 < p0 := fun i =>
    iso.strictMono (Fin.mk_lt_mk.mpr i.2)
  have hright_gt : ∀ j : Fin (n - m - 1), p0 < (iso ⟨m + 1 + j.1, by omega⟩).1 := fun j =>
    iso.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hleft_mem : ∀ i : Fin m, leftPt i ∈ S := fun i => by
    have hmA : (iso ⟨i.1, lt_trans i.2 hm_lt⟩).1 ∈ A := (iso ⟨i.1, lt_trans i.2 hm_lt⟩).2
    rcases Finset.mem_image.mp hmA with ⟨x, hxS, hxeq⟩
    have hx_eq : x = leftPt i := by
      ext k; rw [Fin.eq_zero k]; exact hxeq
    exact hx_eq ▸ hxS
  have hright_mem : ∀ j : Fin (n - m - 1), rightPt j ∈ S := fun j => by
    have hmA : (iso ⟨m + 1 + j.1, by omega⟩).1 ∈ A := (iso ⟨m + 1 + j.1, by omega⟩).2
    rcases Finset.mem_image.mp hmA with ⟨x, hxS, hxeq⟩
    have hx_eq : x = rightPt j := by
      ext k; rw [Fin.eq_zero k]; exact hxeq
    exact hx_eq ▸ hxS
  let mkPair : idx → Finset (Fin 1 → ℝ) := fun ij => {leftPt ij.1, rightPt ij.2}
  have hne_pt : ∀ ij : idx, leftPt ij.1 ≠ rightPt ij.2 := fun ij heq => by
    have h0 := congrFun heq 0
    have hl := hleft_lt ij.1
    have hr := hright_gt ij.2
    linarith
  have hmem_filt : ∀ ij : idx,
      mkPair ij ∈ (S.powersetCard 2).filter
        (fun T : Finset (Fin 1 → ℝ) =>
          ofR p0 ∈ convexHull ℝ (T : Set (Fin 1 → ℝ))) := by
    intro ij
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair (hne_pt ij)⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact hleft_mem ij.1
      · rw [Finset.mem_singleton.mp hz2]
        exact hright_mem ij.2
    · let a := (iso ⟨ij.1.1, lt_trans ij.1.2 hm_lt⟩).1
      let b := (iso ⟨m + 1 + ij.2.1, by omega⟩).1
      have ha : a < p0 := hleft_lt ij.1
      have hb : p0 < b := hright_gt ij.2
      have hba : 0 < b - a := by linarith
      let w : Fin 2 → ℝ := fun k => if k = 0 then (b - p0) / (b - a) else (p0 - a) / (b - a)
      let pts : Fin 2 → (Fin 1 → ℝ) := fun k => if k = 0 then leftPt ij.1 else rightPt ij.2
      refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
      · intro k
        fin_cases k
        · exact div_nonneg (by linarith) hba.le
        · exact div_nonneg (by linarith) hba.le
      · simp only [Fin.sum_univ_two, w, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
        field_simp [hba.ne']
        ring
      · intro k
        fin_cases k <;> simp [pts, mkPair]
      · ext t
        rw [Fin.eq_zero t]
        simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, w, pts,
          Fin.isValue, ite_true, Fin.reduceEq, ite_false]
        change (b - p0) / (b - a) * a + (p0 - a) / (b - a) * b = p0
        field_simp [hba.ne']
        ring
  have hinj : Function.Injective mkPair := by
    intro u v heq
    have huL : leftPt u.1 ∈ mkPair v := heq ▸ Finset.mem_insert_self _ _
    have huR : rightPt u.2 ∈ mkPair v :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hL : leftPt u.1 = leftPt v.1 := by
      rcases Finset.mem_insert.mp huL with h1 | h2
      · exact h1
      · rw [Finset.mem_singleton] at h2
        have hval := congrFun h2 0
        have hl := hleft_lt u.1
        have hr := hright_gt v.2
        linarith
    have hR : rightPt u.2 = rightPt v.2 := by
      rcases Finset.mem_insert.mp huR with h1 | h2
      · have hval := congrFun h1 0
        have hr := hright_gt u.2
        have hl := hleft_lt v.1
        linarith
      · exact Finset.mem_singleton.mp h2
    have hval1 := hofR_inj hL
    have hval2 := hofR_inj hR
    have hi : u.1 = v.1 := by
      have h1 : (⟨u.1.1, lt_trans u.1.2 hm_lt⟩ : Fin n) =
          ⟨v.1.1, lt_trans v.1.2 hm_lt⟩ :=
        iso.injective (Subtype.ext hval1)
      have hval : (⟨u.1.1, lt_trans u.1.2 hm_lt⟩ : Fin n).1 =
          (⟨v.1.1, lt_trans v.1.2 hm_lt⟩ : Fin n).1 := congrArg Fin.val h1
      exact Fin.ext hval
    have hj : u.2 = v.2 := by
      ext
      have h2 : (⟨m + 1 + u.2.1, by omega⟩ : Fin n) = ⟨m + 1 + v.2.1, by omega⟩ :=
        iso.injective (Subtype.ext hval2)
      have hval : m + 1 + u.2.1 = m + 1 + v.2.1 := congrArg Fin.val h2
      omega
    exact Prod.ext hi hj
  have hcard_le : m * (n - m - 1) ≤ FirstSelectionConstant.depth S (ofR p0) := by
    have hle : (Finset.univ : Finset idx).card ≤
        ((S.powersetCard 2).filter
          (fun T : Finset (Fin 1 → ℝ) =>
            ofR p0 ∈ convexHull ℝ (T : Set (Fin 1 → ℝ)))).card :=
      Finset.card_le_card_of_injOn mkPair (fun ij _ => hmem_filt ij) (fun u _ v _ h => hinj h)
    simpa [idx, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      FirstSelectionConstant.depth] using hle
  have hdepth_cast : ((m : ℝ) * ((n - m - 1 : ℕ) : ℝ)) ≤
      (FirstSelectionConstant.depth S (ofR p0) : ℝ) := by
    exact_mod_cast hcard_le
  have hsub_le : (1 / 4 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2 ≤
      (m : ℝ) * ((n - m - 1 : ℕ) : ℝ) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have hm_eq : m = k := by dsimp only [m]; rw [hk]; exact Nat.mul_div_right k (by norm_num)
      have hsub_eq : n - m - 1 = k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      rw [hsub_eq, hm_eq, hk, Nat.cast_sub hk1]
      push_cast
      nlinarith
    · have hm_eq : m = k := by dsimp only [m]; omega
      have hsub_eq : n - m - 1 = k := by omega
      rw [hsub_eq, hm_eq, hk]
      push_cast
      nlinarith
  have hε_bound : (1 / ((1 : ℝ) + 1) ^ (1 + 1) - ε) * (n : ℝ) ^ (1 + 1) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 / ((1 : ℝ) + 1) ^ (1 + 1) - ε) * (n : ℝ) ^ (1 + 1) =
        (1 / 4 : ℝ) * (n : ℝ) ^ 2 - ε * (n : ℝ) * (n : ℝ) := by ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hεn hn_nn]
  exact le_trans hε_bound (le_trans hsub_le hdepth_cast)

private def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
private def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
private def psub (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
private noncomputable def uvec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
private noncomputable def unorm (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

private lemma dot2_unorm_eq_cross2 (θ : ℝ) (w : ℝ × ℝ) :
    dot2 (unorm θ) w = cross2 (uvec θ) w := by
  simp [dot2, cross2, unorm, uvec]; ring

private lemma uvec_sq (θ : ℝ) : (uvec θ).1 ^ 2 + (uvec θ).2 ^ 2 = 1 := by
  simp [uvec, Real.cos_sq_add_sin_sq]

private lemma unorm_sq (θ : ℝ) : (unorm θ).1 ^ 2 + (unorm θ).2 ^ 2 = 1 := by
  simp [unorm, Real.sin_sq_add_cos_sq]

private lemma uvec_add_pi (θ : ℝ) : uvec (θ + Real.pi) = (-(uvec θ).1, -(uvec θ).2) := by
  simp [uvec, Real.cos_add_pi, Real.sin_add_pi]

private lemma unorm_add_pi (θ : ℝ) : unorm (θ + Real.pi) = (-(unorm θ).1, -(unorm θ).2) := by
  simp [unorm, Real.cos_add_pi, Real.sin_add_pi]

private lemma dot2_unorm_add (θ α : ℝ) (w : ℝ × ℝ) :
    dot2 (unorm (θ + α)) w =
      -Real.sin α * dot2 (uvec θ) w + Real.cos α * dot2 (unorm θ) w := by
  simp [dot2, unorm, uvec, Real.sin_add, Real.cos_add]; ring

private lemma cross2_uvec_uvec (a b : ℝ) :
    cross2 (uvec a) (uvec b) = Real.sin (b - a) := by
  simp [cross2, uvec, Real.sin_sub]; ring

private lemma dot2_unorm_wedge (θ α₁ α₂ : ℝ) (w : ℝ × ℝ) :
    Real.sin α₁ * dot2 (unorm (θ + α₂)) w - Real.sin α₂ * dot2 (unorm (θ + α₁)) w =
      -Real.sin (α₂ - α₁) * dot2 (unorm θ) w := by
  rw [dot2_unorm_add, dot2_unorm_add, Real.sin_sub]
  ring

private lemma tri_covers_point {p a b c : ℝ × ℝ}
    (hab : 0 < cross2 (psub a p) (psub b p))
    (hbc : 0 < cross2 (psub b p) (psub c p))
    (hca : 0 < cross2 (psub c p) (psub a p)) :
    ofPair p ∈ convexHull ℝ ({ofPair a, ofPair b, ofPair c} : Set (Fin 2 → ℝ)) := by
  set D : ℝ := cross2 (psub b p) (psub c p) + cross2 (psub c p) (psub a p) +
    cross2 (psub a p) (psub b p)
  have hD : 0 < D := add_pos (add_pos hbc hca) hab
  let w : Fin 3 → ℝ := fun i =>
    if i = 0 then cross2 (psub b p) (psub c p) / D
    else if i = 1 then cross2 (psub c p) (psub a p) / D
    else cross2 (psub a p) (psub b p) / D
  let pts : Fin 3 → (Fin 2 → ℝ) := fun i =>
    if i = 0 then ofPair a else if i = 1 then ofPair b else ofPair c
  refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · simpa [w] using div_nonneg hbc.le hD.le
    · simpa [w] using div_nonneg hca.le hD.le
    · simpa [w] using div_nonneg hab.le hD.le
  · simp only [Fin.sum_univ_three, w, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    rw [← add_div, ← add_div, div_self hD.ne']
  · intro i
    fin_cases i <;> simp [pts]
  · ext k
    fin_cases k <;> {
      simp [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, w, pts, ofPair]
      field_simp [hD.ne']
      dsimp only [D, cross2, psub]
      ring }

private lemma seg_covers_point {p a b c : ℝ × ℝ} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hp1 : s * a.1 + t * b.1 = p.1) (hp2 : s * a.2 + t * b.2 = p.2) :
    ofPair p ∈ convexHull ℝ ({ofPair a, ofPair b, ofPair c} : Set (Fin 2 → ℝ)) := by
  let w : Fin 3 → ℝ := fun i => if i = 0 then s else if i = 1 then t else 0
  let pts : Fin 3 → (Fin 2 → ℝ) := fun i =>
    if i = 0 then ofPair a else if i = 1 then ofPair b else ofPair c
  refine mem_convexHull_of_exists_fintype w pts ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [w, hs, ht]
  · simp [Fin.sum_univ_three, w, hst]
  · intro i
    fin_cases i <;> simp [pts]
  · ext k
    fin_cases k <;> simp [Fin.sum_univ_three, w, pts, ofPair, hp1, hp2]

private lemma line_volume_zero (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {z : ℝ × ℝ | a * z.1 + b * z.2 = c} = 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | a * z.1 + b * z.2 = c} :=
    (isClosed_eq ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const).measurableSet
  rw [Measure.volume_eq_prod ℝ ℝ]
  rcases hab with ha | hb
  · rw [Measure.prod_apply_symm hm]
    have hslice : ∀ y : ℝ, (volume : Measure ℝ)
        ((fun x : ℝ => (x, y)) ⁻¹' {z : ℝ × ℝ | a * z.1 + b * z.2 = c}) = 0 := fun y => by
      have heq : (fun x : ℝ => (x, y)) ⁻¹' {z : ℝ × ℝ | a * z.1 + b * z.2 = c} =
          {(c - b * y) / a} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [ha]; linarith
        · intro h; subst h; field_simp [ha]; ring
      rw [heq, Real.volume_singleton]
    rw [lintegral_congr hslice, lintegral_zero]
  · rw [Measure.prod_apply hm]
    have hslice : ∀ x : ℝ, (volume : Measure ℝ)
        (Prod.mk x ⁻¹' {z : ℝ × ℝ | a * z.1 + b * z.2 = c}) = 0 := fun x => by
      have heq : Prod.mk x ⁻¹' {z : ℝ × ℝ | a * z.1 + b * z.2 = c} =
          {(c - a * x) / b} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hb]; linarith
        · intro h; subst h; field_simp [hb]; ring
      rw [heq, Real.volume_singleton]
    rw [lintegral_congr hslice, lintegral_zero]

private lemma line_volume_zero_of_sq (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {z : ℝ × ℝ | u.1 * z.1 + u.2 * z.2 = c} = 0 := by
  refine line_volume_zero u.1 u.2 c ?_
  by_contra h
  push Not at h
  rw [h.1, h.2] at hu
  norm_num at hu

private def box2 (s : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (s.1 - r) (s.1 + r) ×ˢ Set.Icc (s.2 - r) (s.2 + r)

private def openBox (M : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (-M) M ×ˢ Set.Ioo (-M) M

private lemma measurableSet_box2 (s : ℝ × ℝ) (r : ℝ) : MeasurableSet (box2 s r) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_box2 (s : ℝ × ℝ) (r : ℝ) (hr : 0 < r) :
    (volume : Measure (ℝ × ℝ)).real (box2 s r) = 4 * r ^ 2 := by
  unfold box2 Measure.real
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  have h1 : s.1 + r - (s.1 - r) = 2 * r := by ring
  have h2 : s.2 + r - (s.2 - r) = 2 * r := by ring
  rw [h1, h2, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma volume_box2_ne_top (s : ℝ × ℝ) (r : ℝ) :
    (volume : Measure (ℝ × ℝ)) (box2 s r) ≠ ⊤ := by
  unfold box2
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma box_boundary_volume_zero (M : ℝ) :
    (volume : Measure (ℝ × ℝ)) (box2 (0, 0) M \ openBox M) = 0 := by
  have hsub : box2 (0, 0) M \ openBox M ⊆
      ({z : ℝ × ℝ | 1 * z.1 + 0 * z.2 = -M} ∪
       {z : ℝ × ℝ | 1 * z.1 + 0 * z.2 = M}) ∪
      ({z : ℝ × ℝ | 0 * z.1 + 1 * z.2 = -M} ∪
       {z : ℝ × ℝ | 0 * z.1 + 1 * z.2 = M}) := by
    intro z ⟨⟨hx1, hx2⟩, hno⟩
    simp only [openBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, zero_sub, zero_add]
      at hx1 hx2 hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, zero_mul, add_zero, zero_add]
    by_cases h1 : -M < z.1 ∧ z.1 < M
    · have h2 : ¬(-M < z.2 ∧ z.2 < M) := fun h2' => hno ⟨h1, h2'⟩
      rcases eq_or_lt_of_le hx2.1 with h2l | h2l
      · right; left; exact h2l.symm
      · right; right; exact le_antisymm hx2.2 (not_lt.mp fun hlt => h2 ⟨h2l, hlt⟩)
    · rcases eq_or_lt_of_le hx1.1 with h1l | h1l
      · left; left; exact h1l.symm
      · left; right; exact le_antisymm hx1.2 (not_lt.mp fun hlt => h1 ⟨h1l, hlt⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact measure_union_null (line_volume_zero 1 0 (-M) (Or.inl one_ne_zero))
      (line_volume_zero 1 0 M (Or.inl one_ne_zero))
  · exact measure_union_null (line_volume_zero 0 1 (-M) (Or.inr one_ne_zero))
      (line_volume_zero 0 1 M (Or.inr one_ne_zero))

private noncomputable def rho (T : Finset (ℝ × ℝ)) (M r η : ℝ) (z : ℝ × ℝ) : ℝ :=
  (box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)) z +
  ∑ s ∈ T, (box2 s r).indicator
    (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z

private lemma rho_nonneg {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (_hr : 0 < r) (z : ℝ × ℝ) :
    0 ≤ rho T M r η z := by
  unfold rho
  refine add_nonneg ?_ (Finset.sum_nonneg fun s _ => ?_)
  · rw [Set.indicator_apply]; split_ifs
    · positivity
    · exact le_refl 0
  · rw [Set.indicator_apply]; split_ifs
    · exact div_nonneg (sub_nonneg.mpr hη1) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    · exact le_refl 0

private lemma rho_pos_on_K {T : Finset (ℝ × ℝ)} {M r η : ℝ} (_hη : 0 < η) (hη1 : η ≤ 1)
    (_hM : 0 < M) (_hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ box2 (0, 0) M) :
    η / (4 * M ^ 2) ≤ rho T M r η z := by
  unfold rho
  have h1 : (box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)) z = η / (4 * M ^ 2) :=
    Set.indicator_of_mem hz _
  have h2 : 0 ≤ ∑ s ∈ T, (box2 s r).indicator
      (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z :=
    Finset.sum_nonneg fun s _ => by
      rw [Set.indicator_apply]; split_ifs
      · exact div_nonneg (sub_nonneg.mpr hη1) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      · exact le_refl 0
  linarith

private lemma rho_integrable (T : Finset (ℝ × ℝ)) (M r η : ℝ) :
    Integrable (rho T M r η) (volume : Measure (ℝ × ℝ)) := by
  unfold rho
  refine Integrable.add ?_ (integrable_finset_sum' T _ fun s _ => ?_)
  · exact (integrableOn_const (volume_box2_ne_top (0, 0) M)).integrable_indicator
      (measurableSet_box2 (0, 0) M)
  · exact (integrableOn_const (volume_box2_ne_top s r)).integrable_indicator
      (measurableSet_box2 s r)

private lemma rho_integral_eq_one {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) :
    ∫ z : ℝ × ℝ, rho T M r η z = 1 := by
  unfold rho
  have hi0 : Integrable ((box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)))
      (volume : Measure (ℝ × ℝ)) :=
    (integrableOn_const (volume_box2_ne_top (0, 0) M)).integrable_indicator
      (measurableSet_box2 (0, 0) M)
  have his : ∀ s ∈ T, Integrable
      ((box2 s r).indicator (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))))
      (volume : Measure (ℝ × ℝ)) := fun s _ =>
    (integrableOn_const (volume_box2_ne_top s r)).integrable_indicator
      (measurableSet_box2 s r)
  have hsum_int : Integrable (fun z =>
      ∑ s ∈ T, (box2 s r).indicator (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z)
      (volume : Measure (ℝ × ℝ)) := integrable_finset_sum' T _ his
  rw [integral_add hi0 hsum_int,
    integral_indicator_const _ (measurableSet_box2 (0, 0) M),
    integral_finset_sum' T _ his]
  simp_rw [integral_indicator_const _ (measurableSet_box2 _ r), smul_eq_mul,
    volume_box2 _ _ hr, volume_box2 (0, 0) M hM]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hnc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hM.ne', hr.ne', hnc]
  ring

private noncomputable def rMass (T : Finset (ℝ × ℝ)) (M r η : ℝ) (E : Set (ℝ × ℝ)) :
    ℝ :=
  ∫ z : ℝ × ℝ, E.indicator (rho T M r η) z

private lemma integrable_indicator_rho (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    Integrable (E.indicator (rho T M r η)) (volume : Measure (ℝ × ℝ)) :=
  (rho_integrable T M r η).indicator hE

private lemma rMass_union_disjoint (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    {E₁ E₂ : Set (ℝ × ℝ)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂) :
    rMass T M r η (E₁ ∪ E₂) = rMass T M r η E₁ + rMass T M r η E₂ := by
  unfold rMass
  have heq : (E₁ ∪ E₂).indicator (rho T M r η) =
      fun z => E₁.indicator (rho T M r η) z + E₂.indicator (rho T M r η) z := by
    ext z
    simp [Set.indicator_union_of_disjoint hdisj]
  rw [heq, integral_add (integrable_indicator_rho T M r η hE₁)
    (integrable_indicator_rho T M r η hE₂)]

private lemma rMass_congr_ae (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    {E₁ E₂ : Set (ℝ × ℝ)} (hsub1 : (volume : Measure (ℝ × ℝ)) (E₁ \ E₂) = 0)
    (hsub2 : (volume : Measure (ℝ × ℝ)) (E₂ \ E₁) = 0) :
    rMass T M r η E₁ = rMass T M r η E₂ := by
  unfold rMass
  refine integral_congr_ae ?_
  have h0 : (volume : Measure (ℝ × ℝ)) ((E₁ \ E₂) ∪ (E₂ \ E₁)) = 0 :=
    measure_union_null hsub1 hsub2
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ (E₁ \ E₂) ∪ (E₂ \ E₁) :=
    compl_mem_ae_iff.mpr h0
  filter_upwards [hae] with z hz
  simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hz
  by_cases h1 : z ∈ E₁
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hz.1 h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun hc => h1 (hz.2 hc))]

private lemma rMass_congr_box {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    {E₁ E₂ : Set (ℝ × ℝ)} (heq : E₁ ∩ box2 (0, 0) M = E₂ ∩ box2 (0, 0) M) :
    rMass T M r η E₁ = rMass T M r η E₂ := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hzK : z ∈ box2 (0, 0) M
  · have hiff : z ∈ E₁ ↔ z ∈ E₂ := by
      have h1 : z ∈ E₁ ∩ box2 (0, 0) M ↔ z ∈ E₂ ∩ box2 (0, 0) M := by rw [heq]
      simpa [hzK] using h1
    by_cases h1 : z ∈ E₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
  · have h0 : rho T M r η z = 0 := by
      unfold rho
      rw [Set.indicator_of_notMem hzK, Finset.sum_eq_zero (fun s hs =>
        Set.indicator_of_notMem (fun hzs => hzK (hsub_all s hs hzs)) _)]
      norm_num
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [h0]

private lemma rMass_pos_of_open_nonempty {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    {E : Set (ℝ × ℝ)} (hEo : IsOpen E)
    (hne : (E ∩ openBox M).Nonempty) :
    0 < rMass T M r η E := by
  let U := E ∩ openBox M
  have hUo : IsOpen U := hEo.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hU_sub_K : U ⊆ box2 (0, 0) M := fun z hz => by
    have hzK := hz.2
    exact ⟨⟨le_of_lt (by simpa using hzK.1.1), le_of_lt (by simpa using hzK.1.2)⟩,
      ⟨le_of_lt (by simpa using hzK.2.1), le_of_lt (by simpa using hzK.2.2)⟩⟩
  have hU_pos : 0 < (volume : Measure (ℝ × ℝ)) U := hUo.measure_pos volume hne
  have hU_ne_top : (volume : Measure (ℝ × ℝ)) U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_box2_ne_top (0, 0) M) (measure_mono hU_sub_K)
  have hU_real_pos : 0 < (volume : Measure (ℝ × ℝ)).real U :=
    ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hconst_le : ∫ z : ℝ × ℝ, U.indicator (fun _ => η / (4 * M ^ 2)) z ≤
      rMass T M r η E := by
    refine integral_mono
      ((integrableOn_const hU_ne_top).integrable_indicator hUo.measurableSet)
      (integrable_indicator_rho T M r η hEo.measurableSet) fun z => ?_
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
      exact rho_pos_on_K hη hη1 hM hr (hU_sub_K hz)
    · rw [Set.indicator_of_notMem hz, Set.indicator_apply]
      split_ifs
      · exact rho_nonneg hη.le hη1 hM hr z
      · exact le_refl 0
  rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul] at hconst_le
  exact lt_of_lt_of_le (mul_pos hU_real_pos (by positivity)) hconst_le

private lemma openBox_nonempty_of_rMass_pos {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    {E : Set (ℝ × ℝ)} (hpos : 0 < rMass T M r η E) :
    (E ∩ openBox M).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : E ∩ box2 (0, 0) M ⊆ box2 (0, 0) M \ openBox M := fun z ⟨hzE, hzK⟩ =>
    ⟨hzK, fun h0 => by
      have : z ∈ (∅ : Set (ℝ × ℝ)) := h ▸ ⟨hzE, h0⟩
      exact this⟩
  have hvol0 : (volume : Measure (ℝ × ℝ)) (E ∩ box2 (0, 0) M) = 0 :=
    measure_mono_null hsub (box_boundary_volume_zero M)
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ E ∩ box2 (0, 0) M :=
    compl_mem_ae_iff.mpr hvol0
  have heq : E.indicator (rho T M r η) =ᵐ[volume] 0 := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_inter_iff, not_and] at hz
    by_cases hzE : z ∈ E
    · rw [Set.indicator_of_mem hzE]
      have hzK : z ∉ box2 (0, 0) M := hz hzE
      unfold rho
      rw [Set.indicator_of_notMem hzK, Finset.sum_eq_zero (fun s hs =>
        Set.indicator_of_notMem (fun hzs => hzK (hsub_all s hs hzs)) _)]
      norm_num
    · rw [Set.indicator_of_notMem hzE]; rfl
  have hz_int : rMass T M r η E = 0 := integral_eq_zero_of_ae heq
  linarith

private lemma continuous_rMass_ineqs {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {T : Finset (ℝ × ℝ)} {M r η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 0 < M) (hr : 0 < r)
    (f₁ f₂ f₃ : Y → ℝ × ℝ → ℝ)
    (hcy₁ : ∀ z, Continuous fun y => f₁ y z) (hcy₂ : ∀ z, Continuous fun y => f₂ y z)
    (hcy₃ : ∀ z, Continuous fun y => f₃ y z)
    (hcz₁ : ∀ y, Continuous fun z => f₁ y z) (hcz₂ : ∀ y, Continuous fun z => f₂ y z)
    (hcz₃ : ∀ y, Continuous fun z => f₃ y z)
    (hz₁ : ∀ y, (volume : Measure (ℝ × ℝ)) {z | f₁ y z = 0} = 0)
    (hz₂ : ∀ y, (volume : Measure (ℝ × ℝ)) {z | f₂ y z = 0} = 0)
    (hz₃ : ∀ y, (volume : Measure (ℝ × ℝ)) {z | f₃ y z = 0} = 0) :
    Continuous fun y =>
      rMass T M r η {z | f₁ y z < 0 ∧ f₂ y z < 0 ∧ f₃ y z < 0} := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let E : Y → Set (ℝ × ℝ) := fun y => {z | f₁ y z < 0 ∧ f₂ y z < 0 ∧ f₃ y z < 0}
  have hEo : ∀ y, IsOpen (E y) := fun y => by
    have heq : E y = ({z | f₁ y z < 0} ∩ {z | f₂ y z < 0}) ∩ {z | f₃ y z < 0} := by
      ext z; simp [E, and_assoc]
    rw [heq]
    exact ((isOpen_lt (hcz₁ y) continuous_const).inter
      (isOpen_lt (hcz₂ y) continuous_const)).inter
      (isOpen_lt (hcz₃ y) continuous_const)
  have hmeas : ∀ᶠ y in 𝓝 y₀,
      AEStronglyMeasurable ((E y).indicator (rho T M r η)) volume :=
    Eventually.of_forall fun y =>
      (integrable_indicator_rho T M r η (hEo y).measurableSet).aestronglyMeasurable
  have hbound : ∀ᶠ y in 𝓝 y₀, ∀ᵐ z ∂volume,
      ‖(E y).indicator (rho T M r η) z‖ ≤ rho T M r η z :=
    Eventually.of_forall fun y => Eventually.of_forall fun z => by
      rw [Set.indicator_apply]; split_ifs
      · rw [Real.norm_of_nonneg (rho_nonneg hη0 hη1 hM hr z)]
      · simp [rho_nonneg hη0 hη1 hM hr z]
  have hN0 : (volume : Measure (ℝ × ℝ))
      (({z | f₁ y₀ z = 0} ∪ {z | f₂ y₀ z = 0}) ∪ {z | f₃ y₀ z = 0}) = 0 :=
    measure_union_null (measure_union_null (hz₁ y₀) (hz₂ y₀)) (hz₃ y₀)
  have haeN : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      z ∉ ({z | f₁ y₀ z = 0} ∪ {z | f₂ y₀ z = 0}) ∪ {z | f₃ y₀ z = 0} :=
    compl_mem_ae_iff.mpr hN0
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun y => (E y).indicator (rho T M r η) z) (𝓝 y₀)
        (𝓝 ((E y₀).indicator (rho T M r η) z)) := by
    filter_upwards [haeN] with z hz
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
    rcases hz with ⟨⟨hne1, hne2⟩, hne3⟩
    by_cases hzE : z ∈ E y₀
    · have hev : ∀ᶠ y in 𝓝 y₀,
          (E y).indicator (rho T M r η) z = (E y₀).indicator (rho T M r η) z := by
        have h1 : ∀ᶠ y in 𝓝 y₀, f₁ y z < 0 :=
          (hcy₁ z).continuousAt.eventually (Iio_mem_nhds hzE.1)
        have h2 : ∀ᶠ y in 𝓝 y₀, f₂ y z < 0 :=
          (hcy₂ z).continuousAt.eventually (Iio_mem_nhds hzE.2.1)
        have h3 : ∀ᶠ y in 𝓝 y₀, f₃ y z < 0 :=
          (hcy₃ z).continuousAt.eventually (Iio_mem_nhds hzE.2.2)
        filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
        have hyE : z ∈ E y := ⟨hy1, hy2, hy3⟩
        rw [Set.indicator_of_mem hyE, Set.indicator_of_mem hzE]
      exact tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm)
    · have hev : ∀ᶠ y in 𝓝 y₀,
          (E y).indicator (rho T M r η) z = (E y₀).indicator (rho T M r η) z := by
        have hnot : (0 < f₁ y₀ z) ∨ (0 < f₂ y₀ z) ∨ (0 < f₃ y₀ z) := by
          by_contra hcon
          push Not at hcon
          exact hzE ⟨lt_of_le_of_ne hcon.1 hne1, lt_of_le_of_ne hcon.2.1 hne2,
            lt_of_le_of_ne hcon.2.2 hne3⟩
        rcases hnot with h1p | h2p | h3p
        · filter_upwards [(hcy₁ z).continuousAt.eventually (Ioi_mem_nhds h1p)] with y hy
          have hny : z ∉ E y := fun hc => not_lt.mpr hy.le hc.1
          rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hzE]
        · filter_upwards [(hcy₂ z).continuousAt.eventually (Ioi_mem_nhds h2p)] with y hy
          have hny : z ∉ E y := fun hc => not_lt.mpr hy.le hc.2.1
          rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hzE]
        · filter_upwards [(hcy₃ z).continuousAt.eventually (Ioi_mem_nhds h3p)] with y hy
          have hny : z ∉ E y := fun hc => not_lt.mpr hy.le hc.2.2
          rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hzE]
      exact tendsto_const_nhds.congr' (hev.mono fun y hy => hy.symm)
  exact tendsto_integral_filter_of_dominated_convergence (rho T M r η) hmeas hbound
    (rho_integrable T M r η) hlim

private lemma cont_dot_y {Y : Type*} [TopologicalSpace Y]
    {γ s c : Y → ℝ} {p : Y → ℝ × ℝ}
    (hg : Continuous γ) (hs : Continuous s) (hp : Continuous p) (hc : Continuous c)
    (z : ℝ × ℝ) :
    Continuous fun y => s y * (dot2 (unorm (γ y)) (psub z (p y)) - c y) :=
  hs.mul (((((Real.continuous_sin.comp hg).neg.mul (continuous_const.sub hp.fst)).add
    ((Real.continuous_cos.comp hg).mul (continuous_const.sub hp.snd)))).sub hc)

private lemma cont_dot_z (γ s c : ℝ) (p : ℝ × ℝ) :
    Continuous fun z : ℝ × ℝ => s * (dot2 (unorm γ) (psub z p) - c) :=
  continuous_const.mul (((continuous_const.mul (continuous_fst.sub continuous_const)).add
    (continuous_const.mul (continuous_snd.sub continuous_const))).sub continuous_const)

private lemma dot_line_vol_zero (γ s c : ℝ) (p : ℝ × ℝ) (hs : s ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {z : ℝ × ℝ | s * (dot2 (unorm γ) (psub z p) - c) = 0} = 0 := by
  have heq : {z : ℝ × ℝ | s * (dot2 (unorm γ) (psub z p) - c) = 0} =
      {z : ℝ × ℝ | (unorm γ).1 * z.1 + (unorm γ).2 * z.2 = dot2 (unorm γ) p + c} := by
    ext z; simp only [Set.mem_ofPred_eq, mul_eq_zero, hs, false_or, dot2, psub]
    constructor <;> intro h <;> linarith
  rw [heq]; exact line_volume_zero_of_sq _ (unorm_sq _) _

private lemma continuous_rMass_dot3 {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (T : Finset (ℝ × ℝ)) (M r η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 0 < M) (hr : 0 < r)
    (γ₁ γ₂ γ₃ : Y → ℝ) (s₁ s₂ s₃ : Y → ℝ)
    (p₁ p₂ p₃ : Y → ℝ × ℝ) (c₁ c₂ c₃ : Y → ℝ)
    (hg1 : Continuous γ₁) (hg2 : Continuous γ₂) (hg3 : Continuous γ₃)
    (hs1 : Continuous s₁) (hs2 : Continuous s₂) (hs3 : Continuous s₃)
    (hp1 : Continuous p₁) (hp2 : Continuous p₂) (hp3 : Continuous p₃)
    (hc1 : Continuous c₁) (hc2 : Continuous c₂) (hc3 : Continuous c₃)
    (hnz1 : ∀ y, s₁ y ≠ 0) (hnz2 : ∀ y, s₂ y ≠ 0) (hnz3 : ∀ y, s₃ y ≠ 0) :
    Continuous fun y => rMass T M r η
      {z | s₁ y * (dot2 (unorm (γ₁ y)) (psub z (p₁ y)) - c₁ y) < 0 ∧
           s₂ y * (dot2 (unorm (γ₂ y)) (psub z (p₂ y)) - c₂ y) < 0 ∧
           s₃ y * (dot2 (unorm (γ₃ y)) (psub z (p₃ y)) - c₃ y) < 0} :=
  continuous_rMass_ineqs hη0 hη1 hM hr _ _ _
    (cont_dot_y hg1 hs1 hp1 hc1) (cont_dot_y hg2 hs2 hp2 hc2) (cont_dot_y hg3 hs3 hp3 hc3)
    (fun y => cont_dot_z (γ₁ y) (s₁ y) (c₁ y) (p₁ y))
    (fun y => cont_dot_z (γ₂ y) (s₂ y) (c₂ y) (p₂ y))
    (fun y => cont_dot_z (γ₃ y) (s₃ y) (c₃ y) (p₃ y))
    (fun y => dot_line_vol_zero (γ₁ y) (s₁ y) (c₁ y) (p₁ y) (hnz1 y))
    (fun y => dot_line_vol_zero (γ₂ y) (s₂ y) (c₂ y) (p₂ y) (hnz2 y))
    (fun y => dot_line_vol_zero (γ₃ y) (s₃ y) (c₃ y) (p₃ y) (hnz3 y))

private lemma continuous_rMass_dot2 {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (T : Finset (ℝ × ℝ)) (M r η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 0 < M) (hr : 0 < r)
    (γ₁ γ₂ : Y → ℝ) (s₁ s₂ : Y → ℝ) (p₁ p₂ : Y → ℝ × ℝ) (c₁ c₂ : Y → ℝ)
    (hg1 : Continuous γ₁) (hg2 : Continuous γ₂)
    (hs1 : Continuous s₁) (hs2 : Continuous s₂)
    (hp1 : Continuous p₁) (hp2 : Continuous p₂)
    (hc1 : Continuous c₁) (hc2 : Continuous c₂)
    (hnz1 : ∀ y, s₁ y ≠ 0) (hnz2 : ∀ y, s₂ y ≠ 0) :
    Continuous fun y => rMass T M r η
      {z | s₁ y * (dot2 (unorm (γ₁ y)) (psub z (p₁ y)) - c₁ y) < 0 ∧
           s₂ y * (dot2 (unorm (γ₂ y)) (psub z (p₂ y)) - c₂ y) < 0} := by
  have h := continuous_rMass_ineqs (T := T) (M := M) (r := r) (η := η) hη0 hη1 hM hr
    (fun y z => s₁ y * (dot2 (unorm (γ₁ y)) (psub z (p₁ y)) - c₁ y))
    (fun y z => s₂ y * (dot2 (unorm (γ₂ y)) (psub z (p₂ y)) - c₂ y))
    (fun _ _ => -1)
    (cont_dot_y hg1 hs1 hp1 hc1) (cont_dot_y hg2 hs2 hp2 hc2) (fun _ => continuous_const)
    (fun y => cont_dot_z (γ₁ y) (s₁ y) (c₁ y) (p₁ y))
    (fun y => cont_dot_z (γ₂ y) (s₂ y) (c₂ y) (p₂ y))
    (fun _ => continuous_const)
    (fun y => dot_line_vol_zero (γ₁ y) (s₁ y) (c₁ y) (p₁ y) (hnz1 y))
    (fun y => dot_line_vol_zero (γ₂ y) (s₂ y) (c₂ y) (p₂ y) (hnz2 y))
    (fun _ => by simp)
  have heq : (fun y => rMass T M r η
        {z | s₁ y * (dot2 (unorm (γ₁ y)) (psub z (p₁ y)) - c₁ y) < 0 ∧
             s₂ y * (dot2 (unorm (γ₂ y)) (psub z (p₂ y)) - c₂ y) < 0}) =
      (fun y => rMass T M r η
        {z | s₁ y * (dot2 (unorm (γ₁ y)) (psub z (p₁ y)) - c₁ y) < 0 ∧
             s₂ y * (dot2 (unorm (γ₂ y)) (psub z (p₂ y)) - c₂ y) < 0 ∧ (-1 : ℝ) < 0}) := by
    ext y; congr 1; ext z; simp
  rw [heq]; exact h

private lemma continuous_rMass_dot1 {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (T : Finset (ℝ × ℝ)) (M r η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 0 < M) (hr : 0 < r) (γ₁ : Y → ℝ) (c₁ : Y → ℝ)
    (hg1 : Continuous γ₁) (hc1 : Continuous c₁) :
    Continuous fun y => rMass T M r η {z | dot2 (unorm (γ₁ y)) z - c₁ y < 0} := by
  have h := continuous_rMass_ineqs (T := T) (M := M) (r := r) (η := η) hη0 hη1 hM hr
    (fun y z => 1 * (dot2 (unorm (γ₁ y)) (psub z (0, 0)) - c₁ y))
    (fun _ _ => -1) (fun _ _ => -1)
    (cont_dot_y hg1 continuous_const continuous_const hc1)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun y => cont_dot_z (γ₁ y) 1 (c₁ y) (0, 0))
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun y => dot_line_vol_zero (γ₁ y) 1 (c₁ y) (0, 0) one_ne_zero)
    (fun _ => by simp) (fun _ => by simp)
  have heq : (fun y => rMass T M r η {z | dot2 (unorm (γ₁ y)) z - c₁ y < 0}) =
      (fun y => rMass T M r η
        {z | 1 * (dot2 (unorm (γ₁ y)) (psub z (0, 0)) - c₁ y) < 0 ∧
             (-1 : ℝ) < 0 ∧ (-1 : ℝ) < 0}) := by
    ext y; congr 1; ext z
    simp [psub, show (-1 : ℝ) < 0 by norm_num]
  rw [heq]; exact h

private lemma cont_sec₁ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z}
    (hF : Continuous fun q : X × Y => F q.1 q.2) (y : Y) :
    Continuous fun x => F x y := by
  simpa [Function.comp_def] using hF.comp (continuous_id.prodMk continuous_const)

private lemma cont_sec₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {F : X → Y → Z}
    (hF : Continuous fun q : X × Y => F q.1 q.2) (x : X) :
    Continuous (F x) := by
  simpa [Function.comp_def] using hF.comp (continuous_const.prodMk continuous_id)

private lemma continuous_unique_root {X : Type*} [TopologicalSpace X]
    {a b t₀ : ℝ} (hab : a ≤ b) (F : X → ℝ → ℝ)
    (hFr : ∀ x, Continuous (F x))
    (hFx : ∀ r ∈ Set.Icc a b, Continuous fun x => F x r)
    (hFa : ∀ x, F x a ≤ t₀) (hFb : ∀ x, t₀ ≤ F x b)
    (hF_mono : ∀ x r₁ r₂, r₁ ∈ Set.Icc a b → r₂ ∈ Set.Icc a b →
      r₁ ≤ r₂ → F x r₁ ≤ F x r₂)
    (hF_uniq : ∀ x r₁ r₂, r₁ ∈ Set.Icc a b → r₂ ∈ Set.Icc a b → r₁ < r₂ →
      F x r₁ = t₀ → F x r₂ = t₀ → False) :
    ∃ g : X → ℝ,
      Continuous g ∧ (∀ x, g x ∈ Set.Icc a b) ∧ (∀ x, F x (g x) = t₀) := by
  have hex : ∀ x : X, ∃ r ∈ Set.Icc a b, F x r = t₀ := fun x =>
    intermediate_value_Icc hab (hFr x).continuousOn ⟨hFa x, hFb x⟩
  let g : X → ℝ := fun x => Classical.choose (hex x)
  have hg_mem : ∀ x, g x ∈ Set.Icc a b := fun x => (Classical.choose_spec (hex x)).1
  have hg_eq : ∀ x, F x (g x) = t₀ := fun x => (Classical.choose_spec (hex x)).2
  refine ⟨g, continuous_iff_continuousAt.mpr fun x₀ => ?_, hg_mem, hg_eq⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let r₀ := g x₀
  have hr₀_mem := hg_mem x₀
  have hev_lo : ∀ᶠ x in 𝓝 x₀, r₀ - ε < g x := by
    rcases eq_or_lt_of_le hr₀_mem.1 with ha_eq | ha_lt
    · filter_upwards with x
      have hgx := (hg_mem x).1
      linarith
    · let r₁ := max a (r₀ - ε / 2)
      have hr₁_mem : r₁ ∈ Set.Icc a b :=
        ⟨le_max_left _ _, max_le hab (by linarith [hr₀_mem.2])⟩
      have hr₁_lt : r₁ < r₀ := max_lt ha_lt (by linarith)
      have hF₁_le : F x₀ r₁ ≤ t₀ :=
        (hg_eq x₀) ▸ hF_mono x₀ r₁ r₀ hr₁_mem hr₀_mem hr₁_lt.le
      have hF₁_lt : F x₀ r₁ < t₀ := lt_of_le_of_ne hF₁_le fun heq =>
        hF_uniq x₀ r₁ r₀ hr₁_mem hr₀_mem hr₁_lt heq (hg_eq x₀)
      have hnear : ∀ᶠ x in 𝓝 x₀, F x r₁ < t₀ :=
        (hFx r₁ hr₁_mem).continuousAt.eventually (Iio_mem_nhds hF₁_lt)
      filter_upwards [hnear] with x hx
      have hr₁_lt_gx : r₁ < g x := by
        by_contra hle
        push Not at hle
        have := hF_mono x (g x) r₁ (hg_mem x) hr₁_mem hle
        linarith [hg_eq x]
      have hmax : r₀ - ε / 2 ≤ r₁ := le_max_right _ _
      linarith
  have hev_hi : ∀ᶠ x in 𝓝 x₀, g x < r₀ + ε := by
    rcases eq_or_lt_of_le hr₀_mem.2 with hb_eq | hb_lt
    · filter_upwards with x
      have hgx := (hg_mem x).2
      linarith
    · let r₂ := min b (r₀ + ε / 2)
      have hr₂_mem : r₂ ∈ Set.Icc a b :=
        ⟨le_min hab (by linarith [hr₀_mem.1]), min_le_left _ _⟩
      have hr₀_lt : r₀ < r₂ := lt_min hb_lt (by linarith)
      have hF₂_ge : t₀ ≤ F x₀ r₂ :=
        (hg_eq x₀) ▸ hF_mono x₀ r₀ r₂ hr₀_mem hr₂_mem hr₀_lt.le
      have hF₂_gt : t₀ < F x₀ r₂ := lt_of_le_of_ne hF₂_ge fun heq =>
        hF_uniq x₀ r₀ r₂ hr₀_mem hr₂_mem hr₀_lt (hg_eq x₀) heq.symm
      have hnear : ∀ᶠ x in 𝓝 x₀, t₀ < F x r₂ :=
        (hFx r₂ hr₂_mem).continuousAt.eventually (Ioi_mem_nhds hF₂_gt)
      filter_upwards [hnear] with x hx
      have hgx_lt_r₂ : g x < r₂ := by
        by_contra hle
        push Not at hle
        have := hF_mono x r₂ (g x) hr₂_mem (hg_mem x) hle
        linarith [hg_eq x]
      have hmin : r₂ ≤ r₀ + ε / 2 := min_le_right _ _
      linarith
  filter_upwards [hev_lo, hev_hi] with x hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma convex_openBox_mem {M s : ℝ} {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ openBox M) (hz₂ : z₂ ∈ openBox M) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2) ∈ openBox M := by
  by_cases h0 : s = 0
  · subst h0; simpa using hz₁
  · by_cases h1 : s = 1
    · subst h1; simpa using hz₂
    · have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
      have hs1' : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 h1)
      simp only [openBox, Set.mem_prod, Set.mem_Ioo] at hz₁ hz₂ ⊢
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have t1 := mul_pos hs1' (by linarith [hz₁.1.1] : 0 < z₁.1 + M)
        have t2 := mul_pos hs0' (by linarith [hz₂.1.1] : 0 < z₂.1 + M)
        linarith [add_pos t1 t2]
      · have t1 := mul_pos hs1' (by linarith [hz₁.1.2] : 0 < M - z₁.1)
        have t2 := mul_pos hs0' (by linarith [hz₂.1.2] : 0 < M - z₂.1)
        linarith [add_pos t1 t2]
      · have t1 := mul_pos hs1' (by linarith [hz₁.2.1] : 0 < z₁.2 + M)
        have t2 := mul_pos hs0' (by linarith [hz₂.2.1] : 0 < z₂.2 + M)
        linarith [add_pos t1 t2]
      · have t1 := mul_pos hs1' (by linarith [hz₁.2.2] : 0 < M - z₁.2)
        have t2 := mul_pos hs0' (by linarith [hz₂.2.2] : 0 < M - z₂.2)
        linarith [add_pos t1 t2]

private lemma linear_crossing_open_pt {M : ℝ}
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ openBox M) (hz₂ : z₂ ∈ openBox M)
    (P : ℝ × ℝ → Prop)
    (hPseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      P ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2))
    (φ₁ φ₂ : (ℝ × ℝ) → ℝ)
    (hφ1_lin : ∀ a b : ℝ, a + b = 1 →
      φ₁ (a * z₁.1 + b * z₂.1, a * z₁.2 + b * z₂.2) = a * φ₁ z₁ + b * φ₁ z₂)
    (hφ2_lin : ∀ a b : ℝ, a + b = 1 →
      φ₂ (a * z₁.1 + b * z₂.1, a * z₁.2 + b * z₂.2) = a * φ₂ z₁ + b * φ₂ z₂)
    (h1_neg : φ₁ z₁ < 0) (h1_pos : 0 < φ₁ z₂)
    (hcross : ∀ z, P z → φ₁ z = 0 → φ₂ z < 0) :
    ({z | P z ∧ 0 < φ₁ z ∧ φ₂ z < 0} ∩ openBox M).Nonempty := by
  let s₀ := -φ₁ z₁ / (φ₁ z₂ - φ₁ z₁)
  have hden : 0 < φ₁ z₂ - φ₁ z₁ := by linarith
  have hs0_pos : 0 < s₀ := div_pos (by linarith) hden
  have hs0_lt1 : s₀ < 1 := (div_lt_one hden).mpr (by linarith)
  let pt : ℝ → ℝ × ℝ :=
    fun s => ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2)
  have hφ1_0 : φ₁ (pt s₀) = 0 := by
    rw [hφ1_lin (1 - s₀) s₀ (by ring)]
    dsimp only [s₀]; field_simp [hden.ne']; ring
  have hP0 : P (pt s₀) := hPseg s₀ ⟨hs0_pos.le, hs0_lt1.le⟩
  have hφ2_0 : φ₂ (pt s₀) < 0 := hcross (pt s₀) hP0 hφ1_0
  let δ := min ((1 - s₀) / 2) ((-φ₂ (pt s₀)) / (2 * (|φ₂ z₁| + |φ₂ z₂| + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  let s₁ := s₀ + δ
  have hs1_lt1 : s₁ < 1 := by
    have : δ ≤ (1 - s₀) / 2 := min_le_left _ _
    linarith
  have hmem_open : pt s₁ ∈ openBox M := convex_openBox_mem hz₁ hz₂ (by linarith) hs1_lt1.le
  have hP1' : P (pt s₁) := hPseg s₁ ⟨by linarith, hs1_lt1.le⟩
  have hφ1_1 : 0 < φ₁ (pt s₁) := by
    rw [hφ1_lin (1 - s₁) s₁ (by ring)]
    have hmul : 0 < (s₁ - s₀) * (φ₁ z₂ - φ₁ z₁) := mul_pos (by linarith) hden
    have heq : (1 - s₁) * φ₁ z₁ + s₁ * φ₁ z₂ =
        ((1 - s₀) * φ₁ z₁ + s₀ * φ₁ z₂) +
          (s₁ - s₀) * (φ₁ z₂ - φ₁ z₁) := by ring
    rw [heq, ← hφ1_lin (1 - s₀) s₀ (by ring), hφ1_0, zero_add]
    exact hmul
  have hφ2_1 : φ₂ (pt s₁) < 0 := by
    have heq : φ₂ (pt s₁) = φ₂ (pt s₀) + δ * (φ₂ z₂ - φ₂ z₁) := by
      rw [hφ2_lin (1 - s₁) s₁ (by ring), hφ2_lin (1 - s₀) s₀ (by ring)]
      dsimp only [s₁]; ring
    have hdiff : δ * |φ₂ z₂ - φ₂ z₁| ≤ (-φ₂ (pt s₀)) / 2 := by
      have h1 : δ ≤ (-φ₂ (pt s₀)) / (2 * (|φ₂ z₁| + |φ₂ z₂| + 1)) :=
        min_le_right _ _
      have h2 : |φ₂ z₂ - φ₂ z₁| ≤ |φ₂ z₁| + |φ₂ z₂| + 1 := by
        have := abs_sub (φ₂ z₂) (φ₂ z₁)
        linarith [abs_nonneg (φ₂ z₁), abs_nonneg (φ₂ z₂)]
      calc δ * |φ₂ z₂ - φ₂ z₁|
          ≤ δ * (|φ₂ z₁| + |φ₂ z₂| + 1) := mul_le_mul_of_nonneg_left h2 hδ_pos.le
        _ ≤ ((-φ₂ (pt s₀)) / (2 * (|φ₂ z₁| + |φ₂ z₂| + 1))) *
            (|φ₂ z₁| + |φ₂ z₂| + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (-φ₂ (pt s₀)) / 2 := by field_simp
    have hle := le_abs_self (φ₂ z₂ - φ₂ z₁)
    nlinarith [mul_le_mul_of_nonneg_left hle hδ_pos.le]
  exact ⟨pt s₁, ⟨hP1', hφ1_1, hφ2_1⟩, hmem_open⟩

private lemma isOpen_dot_lin (s : ℝ) (u : ℝ × ℝ) (c : ℝ) :
    IsOpen {z : ℝ × ℝ | s * (dot2 u z - c) < 0} :=
  isOpen_lt (continuous_const.mul (((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).sub continuous_const)) continuous_const

private lemma isOpen_dot_lt (u : ℝ × ℝ) (c : ℝ) :
    IsOpen {z : ℝ × ℝ | dot2 u z - c < 0} :=
  isOpen_lt (((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).sub continuous_const) continuous_const

private lemma isOpen_dot_gt (u : ℝ × ℝ) (c : ℝ) :
    IsOpen {z : ℝ × ℝ | c - dot2 u z < 0} :=
  isOpen_lt (continuous_const.sub ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))) continuous_const

private lemma isOpen_dot_psub (s : ℝ) (u p : ℝ × ℝ) :
    IsOpen {z : ℝ × ℝ | s * dot2 u (psub z p) < 0} := by
  have heq : {z : ℝ × ℝ | s * dot2 u (psub z p) < 0} =
      {z : ℝ × ℝ | s * (dot2 u z - dot2 u p) < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, dot2, psub]; constructor <;> intro h <;> linarith
  rw [heq]; exact isOpen_dot_lin s u (dot2 u p)

private lemma rMass_split_dot (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (c : ℝ) :
    rMass T M r η E =
      rMass T M r η (E ∩ {z | dot2 u z - c < 0}) +
      rMass T M r η (E ∩ {z | c - dot2 u z < 0}) := by
  let L := {z : ℝ × ℝ | u.1 * z.1 + u.2 * z.2 = c}
  have hL : (volume : Measure (ℝ × ℝ)) L = 0 := line_volume_zero_of_sq u hu c
  let E₁ := E ∩ {z | dot2 u z - c < 0}
  let E₂ := E ∩ {z | c - dot2 u z < 0}
  have hm1 : MeasurableSet E₁ := hE.inter (isOpen_dot_lt u c).measurableSet
  have hm2 : MeasurableSet E₂ := hE.inter (isOpen_dot_gt u c).measurableSet
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun z h1 h2 => by
    simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2; linarith
  have hsub1 : (volume : Measure (ℝ × ℝ)) (E \ (E₁ ∪ E₂)) = 0 := by
    refine measure_mono_null (fun z ⟨hzE, hnot⟩ => ?_) hL
    simp only [L, Set.mem_ofPred_eq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot (Or.inl ⟨hzE, by simpa [dot2] using sub_neg.mpr hlt⟩)
    · exact hnot (Or.inr ⟨hzE, by simpa [dot2] using sub_neg.mpr hgt⟩)
  have hsub2 : (volume : Measure (ℝ × ℝ)) ((E₁ ∪ E₂) \ E) = 0 := by
    have heq : (E₁ ∪ E₂) \ E = ∅ := by
      ext z; simp only [E₁, E₂, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact fun hc => hc h
    rw [heq, measure_empty]
  rw [rMass_congr_ae T M r η hsub1 hsub2, rMass_union_disjoint T M r η hm1 hm2 hdisj]

private lemma isOpen_and {P Q : (ℝ × ℝ) → Prop}
    (hP : IsOpen {z | P z}) (hQ : IsOpen {z | Q z}) : IsOpen {z | P z ∧ Q z} := by
  have heq : {z : ℝ × ℝ | P z ∧ Q z} = {z | P z} ∩ {z | Q z} := rfl
  rw [heq]; exact hP.inter hQ

private lemma isOpen_dot_pos_psub (u p : ℝ × ℝ) :
    IsOpen {z : ℝ × ℝ | 0 < dot2 u (psub z p)} := by
  have heq : {z : ℝ × ℝ | 0 < dot2 u (psub z p)} =
      {z | -1 * dot2 u (psub z p) < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, neg_one_mul, neg_lt_zero]
  rw [heq]; exact isOpen_dot_psub (-1) u p

private lemma isOpen_dot_neg_psub (u p : ℝ × ℝ) :
    IsOpen {z : ℝ × ℝ | dot2 u (psub z p) < 0} := by
  have heq : {z : ℝ × ℝ | dot2 u (psub z p) < 0} =
      {z | 1 * dot2 u (psub z p) < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, one_mul]
  rw [heq]; exact isOpen_dot_psub 1 u p

private lemma isOpen_neg_dot_neg_psub (u p : ℝ × ℝ) :
    IsOpen {z : ℝ × ℝ | -dot2 u (psub z p) < 0} := by
  have heq : {z : ℝ × ℝ | -dot2 u (psub z p) < 0} =
      {z | -1 * dot2 u (psub z p) < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, neg_one_mul]
  rw [heq]; exact isOpen_dot_psub (-1) u p

private lemma dot2_psub_affine (u p z₁ z₂ : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    dot2 u (psub (a * z₁.1 + b * z₂.1, a * z₁.2 + b * z₂.2) p) =
      a * dot2 u (psub z₁ p) + b * dot2 u (psub z₂ p) := by
  calc dot2 u (psub (a * z₁.1 + b * z₂.1, a * z₁.2 + b * z₂.2) p)
      = u.1 * (a * z₁.1 + b * z₂.1 - (a + b) * p.1) +
          u.2 * (a * z₁.2 + b * z₂.2 - (a + b) * p.2) := by
        simp only [dot2, psub, hab, one_mul]
    _ = a * dot2 u (psub z₁ p) + b * dot2 u (psub z₂ p) := by
        simp only [dot2, psub]; ring

private lemma dot2_bound_box {M : ℝ} (hM : 0 < M) (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    {z : ℝ × ℝ} (hz : z ∈ box2 (0, 0) M) : |dot2 u z| < 2 * M := by
  simp only [box2, Set.mem_prod, Set.mem_Icc, zero_sub, zero_add] at hz
  have hu1 : |u.1| ≤ 1 := abs_le.mpr
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.2] : u.1 ^ 2 ≤ 1 ^ 2) (by norm_num))
  have hu2 : |u.2| ≤ 1 := abs_le.mpr
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.1] : u.2 ^ 2 ≤ 1 ^ 2) (by norm_num))
  have hsum_sq : (|u.1| + |u.2|) ^ 2 ≤ 2 := by
    have : (|u.1| - |u.2|) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [sq_abs u.1, sq_abs u.2]
  have hsum_lt : |u.1| + |u.2| < 2 := by nlinarith
  have h1 : |z.1| ≤ M := abs_le.mpr hz.1
  have h2 : |z.2| ≤ M := abs_le.mpr hz.2
  calc |dot2 u z|
      ≤ |u.1 * z.1| + |u.2 * z.2| := abs_add_le _ _
    _ = |u.1| * |z.1| + |u.2| * |z.2| := by rw [abs_mul, abs_mul]
    _ ≤ |u.1| * M + |u.2| * M := add_le_add
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|u.1| + |u.2|) * M := by ring
    _ < 2 * M := mul_lt_mul_of_pos_right hsum_lt hM

private noncomputable def hpHbelow (T : Finset (ℝ × ℝ)) (M r η θ c : ℝ) : ℝ :=
  rMass T M r η {z | dot2 (unorm θ) z - c < 0}

private lemma hpHbelow_cont (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r) :
    Continuous fun q : ℝ × ℝ => hpHbelow T M r η q.1 q.2 :=
  continuous_rMass_dot1 T M r η hη0 hη1 hM hr
    (fun q : ℝ × ℝ => q.1) (fun q => q.2) continuous_fst continuous_snd

private lemma hpHbelow_lo (T : Finset (ℝ × ℝ)) (M r η : ℝ) (hM : 0 < M)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M) (θ : ℝ) :
    hpHbelow T M r η θ (-(2 * M)) = 0 := by
  have heq : {z : ℝ × ℝ | dot2 (unorm θ) z - (-(2 * M)) < 0} ∩ box2 (0, 0) M =
      (∅ : Set (ℝ × ℝ)) ∩ box2 (0, 0) M := by
    ext z; simp only [Set.empty_inter, Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff,
      Set.mem_ofPred_eq, not_and]
    intro hlt hzK
    linarith [(abs_lt.mp (dot2_bound_box hM (unorm θ) (unorm_sq θ) hzK)).1]
  dsimp only [hpHbelow]
  rw [rMass_congr_box hsub_all heq]
  unfold rMass; simp

private lemma hpHbelow_hi (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M) (θ : ℝ) :
    hpHbelow T M r η θ (2 * M) = 1 := by
  have heq : {z : ℝ × ℝ | dot2 (unorm θ) z - 2 * M < 0} ∩ box2 (0, 0) M =
      Set.univ ∩ box2 (0, 0) M := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    refine ⟨fun h => h.2, fun hzK => ⟨?_, hzK⟩⟩
    linarith [(abs_lt.mp (dot2_bound_box hM (unorm θ) (unorm_sq θ) hzK)).2]
  dsimp only [hpHbelow]
  rw [rMass_congr_box hsub_all heq]
  unfold rMass; simp [rho_integral_eq_one hn hM hr]

private lemma hpHbelow_mono (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    (θ c₁ c₂ : ℝ) (hc : c₁ ≤ c₂) :
    hpHbelow T M r η θ c₁ ≤ hpHbelow T M r η θ c₂ := by
  refine integral_mono
    (integrable_indicator_rho T M r η (isOpen_dot_lt (unorm θ) c₁).measurableSet)
    (integrable_indicator_rho T M r η (isOpen_dot_lt (unorm θ) c₂).measurableSet) fun z => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exfalso; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  · exact rho_nonneg hη0 hη1 hM hr z
  · exact le_refl _

private lemma hpAbove_rel (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) (θ c : ℝ) :
    rMass T M r η {z | c - dot2 (unorm θ) z < 0} = 1 - hpHbelow T M r η θ c := by
  have hsp := rMass_split_dot T M r η MeasurableSet.univ (unorm θ) (unorm_sq θ) c
  have huniv : rMass T M r η Set.univ = 1 := by
    unfold rMass; simp [rho_integral_eq_one hn hM hr]
  rw [huniv] at hsp
  simp only [Set.univ_inter] at hsp
  dsimp only [hpHbelow]; linarith

private lemma hpHbelow_uniq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (θ c₁ c₂ : ℝ) (hc12 : c₁ < c₂)
    (h1 : hpHbelow T M r η θ c₁ = 1 / 2) (h2 : hpHbelow T M r η θ c₂ = 1 / 2) : False := by
  have hE1 : ({z : ℝ × ℝ | dot2 (unorm θ) z - c₁ < 0} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all
      (by rw [show rMass T M r η {z | dot2 (unorm θ) z - c₁ < 0} = hpHbelow T M r η θ c₁
        from rfl, h1]; norm_num)
  have hE2 : ({z : ℝ × ℝ | c₂ - dot2 (unorm θ) z < 0} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all
      (by rw [hpAbove_rel T M r η hn hM hr, h2]; norm_num)
  rcases hE1 with ⟨z₁, hz1, hz1o⟩
  rcases hE2 with ⟨z₂, hz2, hz2o⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2
  let st := {z : ℝ × ℝ | c₁ - dot2 (unorm θ) z < 0 ∧ dot2 (unorm θ) z - c₂ < 0}
  have hst_o : IsOpen st :=
    (isOpen_dot_gt (unorm θ) c₁).inter (isOpen_dot_lt (unorm θ) c₂)
  have hst_ne : (st ∩ openBox M).Nonempty := by
    let d1 := dot2 (unorm θ) z₁
    let d2 := dot2 (unorm θ) z₂
    have hdd : d1 < c₁ ∧ c₂ < d2 := ⟨by linarith, by linarith⟩
    let s := ((c₁ + c₂) / 2 - d1) / (d2 - d1)
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let zm := ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2)
    refine ⟨zm, ?_, convex_openBox_mem hz1o hz2o hs0.le hs1.le⟩
    have hdm : dot2 (unorm θ) zm = (1 - s) * d1 + s * d2 := by
      simp only [zm, d1, d2, dot2]; ring
    have hval : dot2 (unorm θ) zm = (c₁ + c₂) / 2 := by
      rw [hdm]; dsimp only [s]; field_simp [(by linarith : d2 - d1 ≠ 0)]; ring
    simp only [st, Set.mem_ofPred_eq]; constructor <;> linarith
  have hst_pos : 0 < rMass T M r η st :=
    rMass_pos_of_open_nonempty hη hη1.le hM hr hst_o hst_ne
  have hdisj_sc : Disjoint {z : ℝ × ℝ | dot2 (unorm θ) z - c₁ < 0} st :=
    Set.disjoint_left.mpr fun z ha hb => by
      simp only [st, Set.mem_ofPred_eq] at ha hb; linarith
  have ho_lo := isOpen_dot_lt (unorm θ) c₁
  have hsub_u : rMass T M r η ({z | dot2 (unorm θ) z - c₁ < 0} ∪ st) ≤
      hpHbelow T M r η θ c₂ := by
    refine integral_mono
      (integrable_indicator_rho T M r η (ho_lo.union hst_o).measurableSet)
      (integrable_indicator_rho T M r η (isOpen_dot_lt (unorm θ) c₂).measurableSet) fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_union, st, Set.mem_ofPred_eq] at ha hb
      rcases ha with ha | ⟨_, ha⟩ <;> linarith
    · exact rho_nonneg hη.le hη1.le hM hr z
    · exact le_refl _
  rw [rMass_union_disjoint T M r η ho_lo.measurableSet hst_o.measurableSet hdisj_sc] at hsub_u
  have h1' : rMass T M r η {z | dot2 (unorm θ) z - c₁ < 0} = 1 / 2 := h1
  linarith only [hsub_u, h1', h2, hst_pos]

private lemma exists_halfplane_fun (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M) :
    ∃ cFun : ℝ → ℝ, Continuous cFun ∧ (∀ θ, cFun θ ∈ Set.Icc (-(2 * M)) (2 * M)) ∧
      (∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2) ∧
      (∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2) ∧
      (∀ θ, cFun (θ + Real.pi) = -cFun θ) := by
  have hH_cont := hpHbelow_cont T M r η hη.le hη1.le hM hr
  obtain ⟨cFun, hc_cont, hc_mem, hc_eq⟩ := continuous_unique_root (t₀ := 1 / 2)
    (by linarith : -(2 * M) ≤ 2 * M) (hpHbelow T M r η)
    (cont_sec₂ hH_cont) (fun c _ => cont_sec₁ hH_cont c)
    (fun θ => by rw [hpHbelow_lo T M r η hM hsub_all]; norm_num)
    (fun θ => by rw [hpHbelow_hi T M r η hn hM hr hsub_all]; norm_num)
    (fun θ c₁ c₂ _ _ hle => hpHbelow_mono T M r η hη.le hη1.le hM hr θ c₁ c₂ hle)
    (fun θ c₁ c₂ _ _ hlt h1 h2 =>
      hpHbelow_uniq T M r η hn hM hr hη hη1 hsub_all θ c₁ c₂ hlt h1 h2)
  have hc_above : ∀ θ,
      rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2 := fun θ => by
    rw [hpAbove_rel T M r η hn hM hr θ (cFun θ), hc_eq θ]; norm_num
  have hc_pi : ∀ θ, cFun (θ + Real.pi) = -cFun θ := fun θ => by
    have hval : hpHbelow T M r η (θ + Real.pi) (-cFun θ) = 1 / 2 := by
      have heq_set : {z : ℝ × ℝ | dot2 (unorm (θ + Real.pi)) z - (-cFun θ) < 0} =
          {z : ℝ × ℝ | cFun θ - dot2 (unorm θ) z < 0} := by
        ext z
        simp only [Set.mem_ofPred_eq, dot2, unorm_add_pi]
        constructor <;> intro h <;> linarith
      dsimp only [hpHbelow]; rw [heq_set, hc_above θ]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpHbelow_uniq T M r η hn hM hr hη hη1 hsub_all
        (θ + Real.pi) (cFun (θ + Real.pi)) (-cFun θ) hlt (hc_eq _) hval
    · exact hpHbelow_uniq T M r η hn hM hr hη hη1 hsub_all
        (θ + Real.pi) (-cFun θ) (cFun (θ + Real.pi)) hgt hval (hc_eq _)
  exact ⟨cFun, hc_cont, hc_mem, hc_eq, hc_above, hc_pi⟩

private noncomputable def pLine (cFun : ℝ → ℝ) (θ x : ℝ) : ℝ × ℝ :=
  (x * (uvec θ).1 + cFun θ * (unorm θ).1, x * (uvec θ).2 + cFun θ * (unorm θ).2)

private lemma hpLine_cont {cFun : ℝ → ℝ} (hc : Continuous cFun) :
    Continuous fun q : ℝ × ℝ => pLine cFun q.1 q.2 :=
  ((continuous_snd.mul (Real.continuous_cos.comp continuous_fst)).add
    ((hc.comp continuous_fst).mul (Real.continuous_sin.comp continuous_fst).neg)).prodMk
  ((continuous_snd.mul (Real.continuous_sin.comp continuous_fst)).add
    ((hc.comp continuous_fst).mul (Real.continuous_cos.comp continuous_fst)))

private lemma dot_unorm_pLine (cFun : ℝ → ℝ) (θ x _z : ℝ) (zpt : ℝ × ℝ) :
    dot2 (unorm θ) (psub zpt (pLine cFun θ x)) = dot2 (unorm θ) zpt - cFun θ := by
  have hsq := Real.sin_sq_add_cos_sq θ
  calc dot2 (unorm θ) (psub zpt (pLine cFun θ x))
      = -Real.sin θ * zpt.1 + Real.cos θ * zpt.2 -
          cFun θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        simp only [dot2, psub, pLine, unorm, uvec]; ring
    _ = dot2 (unorm θ) zpt - cFun θ := by
        rw [hsq, mul_one]; simp only [dot2, unorm]

private lemma dot_uvec_pLine (cFun : ℝ → ℝ) (θ x : ℝ) (zpt : ℝ × ℝ) :
    dot2 (uvec θ) (psub zpt (pLine cFun θ x)) = dot2 (uvec θ) zpt - x := by
  have hsq := Real.cos_sq_add_sin_sq θ
  calc dot2 (uvec θ) (psub zpt (pLine cFun θ x))
      = Real.cos θ * zpt.1 + Real.sin θ * zpt.2 -
          x * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        simp only [dot2, psub, pLine, unorm, uvec]; ring
    _ = dot2 (uvec θ) zpt - x := by
        rw [hsq, mul_one]; simp only [dot2, uvec]

private lemma pLine_add_pi (cFun : ℝ → ℝ) (hc_pi : ∀ θ, cFun (θ + Real.pi) = -cFun θ)
    (θ x : ℝ) : pLine cFun (θ + Real.pi) (-x) = pLine cFun θ x := by
  ext <;> simp [pLine, uvec_add_pi, unorm_add_pi, hc_pi θ]

private lemma aRight_wedge {θ α₁ α₂ : ℝ} {p z : ℝ × ℝ}
    (hα1 : 0 ≤ α₁) (h12 : α₁ < α₂) (hα2 : α₂ ≤ Real.pi)
    (hηp : 0 < dot2 (unorm θ) (psub z p))
    (h1 : dot2 (unorm (θ + α₁)) (psub z p) < 0) :
    dot2 (unorm (θ + α₂)) (psub z p) < 0 := by
  rcases eq_or_lt_of_le hα1 with rfl | hα1_pos
  · exfalso; rw [add_zero] at h1; linarith
  · rcases eq_or_lt_of_le hα2 with rfl | hα2_lt
    · simp only [unorm_add_pi, dot2, psub] at hηp ⊢
      linarith
    · have hs1 : 0 < Real.sin α₁ := Real.sin_pos_of_pos_of_lt_pi hα1_pos (lt_trans h12 hα2_lt)
      have hs2 : 0 < Real.sin α₂ := Real.sin_pos_of_pos_of_lt_pi (lt_trans hα1_pos h12) hα2_lt
      have hs12 : 0 < Real.sin (α₂ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) (by linarith)
      have hw := dot2_unorm_wedge θ α₁ α₂ (psub z p)
      have hneg : Real.sin α₁ * dot2 (unorm (θ + α₂)) (psub z p) < 0 := by
        nlinarith [mul_neg_of_pos_of_neg hs2 h1, mul_pos hs12 hηp]
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hs1.le hge]

private noncomputable def arMass (T : Finset (ℝ × ℝ)) (M r η : ℝ) (cFun : ℝ → ℝ)
    (q : ℝ × ℝ) (α : ℝ) : ℝ :=
  rMass T M r η {z | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
    dot2 (unorm (q.1 + α)) (psub z (pLine cFun q.1 q.2)) < 0}

private lemma arMass_cont (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    {cFun : ℝ → ℝ} (hc_cont : Continuous cFun) :
    Continuous fun y : (ℝ × ℝ) × ℝ => arMass T M r η cFun y.1 y.2 := by
  have hpOf_cont := hpLine_cont hc_cont
  have h := continuous_rMass_dot2 T M r η hη0 hη1 hM hr
    (fun y : (ℝ × ℝ) × ℝ => y.1.1) (fun y => y.1.1 + y.2)
    (fun _ => -1) (fun _ => 1)
    (fun y => pLine cFun y.1.1 y.1.2) (fun y => pLine cFun y.1.1 y.1.2)
    (fun _ => 0) (fun _ => 0)
    continuous_fst.fst (continuous_fst.fst.add continuous_snd)
    continuous_const continuous_const
    (hpOf_cont.comp continuous_fst) (hpOf_cont.comp continuous_fst)
    continuous_const continuous_const
    (fun _ => by norm_num) (fun _ => one_ne_zero)
  have heq : (fun y : (ℝ × ℝ) × ℝ => arMass T M r η cFun y.1 y.2) =
      (fun y : (ℝ × ℝ) × ℝ => rMass T M r η
        {z | -1 * (dot2 (unorm y.1.1) (psub z (pLine cFun y.1.1 y.1.2)) - 0) < 0 ∧
             1 * (dot2 (unorm (y.1.1 + y.2))
               (psub z (pLine cFun y.1.1 y.1.2)) - 0) < 0}) := by
    ext y; dsimp only [arMass]; congr 1; ext z
    simp only [Set.mem_ofPred_eq, sub_zero, neg_one_mul, neg_lt_zero, one_mul]
  rw [heq]; exact h

private lemma arMass_zero (T : Finset (ℝ × ℝ)) (M r η : ℝ) (cFun : ℝ → ℝ)
    (q : ℝ × ℝ) : arMass T M r η cFun q 0 = 0 := by
  have he : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
      dot2 (unorm (q.1 + 0)) (psub z (pLine cFun q.1 q.2)) < 0} = ∅ := by
    ext z; simp only [add_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith
  dsimp only [arMass]; rw [he]; unfold rMass; simp only [Set.indicator_empty]
  exact integral_zero (ℝ × ℝ) ℝ

private lemma arMass_pi (T : Finset (ℝ × ℝ)) (M r η : ℝ) (cFun : ℝ → ℝ)
    (q : ℝ × ℝ) (hc_above : rMass T M r η {z | cFun q.1 - dot2 (unorm q.1) z < 0} = 1 / 2) :
    arMass T M r η cFun q Real.pi = 1 / 2 := by
  have he : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
      dot2 (unorm (q.1 + Real.pi)) (psub z (pLine cFun q.1 q.2)) < 0} =
      {z : ℝ × ℝ | cFun q.1 - dot2 (unorm q.1) z < 0} := by
    ext z
    have hdn := dot_unorm_pLine cFun q.1 q.2 0 z
    simp only [dot2, psub] at hdn
    simp only [Set.mem_ofPred_eq, dot2, unorm_add_pi, psub]
    constructor <;> intro h
    · linarith
    · exact ⟨by linarith, by linarith⟩
  dsimp only [arMass]; rw [he]; exact hc_above

private lemma arMass_mono (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    (cFun : ℝ → ℝ) (q : ℝ × ℝ) (α₁ α₂ : ℝ)
    (h1m : α₁ ∈ Set.Icc 0 Real.pi) (h2m : α₂ ∈ Set.Icc 0 Real.pi) (hle : α₁ ≤ α₂) :
    arMass T M r η cFun q α₁ ≤ arMass T M r η cFun q α₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · refine integral_mono
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_pos_psub (unorm q.1) (pLine cFun q.1 q.2))
          (isOpen_dot_neg_psub (unorm (q.1 + α₁))
            (pLine cFun q.1 q.2))).measurableSet)
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_pos_psub (unorm q.1) (pLine cFun q.1 q.2))
          (isOpen_dot_neg_psub (unorm (q.1 + α₂))
            (pLine cFun q.1 q.2))).measurableSet)
      fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_ofPred_eq] at ha hb
      exact hb ⟨ha.1, aRight_wedge h1m.1 hlt h2m.2 ha.1 ha.2⟩
    · exact rho_nonneg hη0 hη1 hM hr z
    · exact le_refl _

private lemma arMass_uniq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (t₀ : ℝ) (ht0 : 0 < t₀) (ht0h : t₀ < 1 / 2)
    (q : ℝ × ℝ) (α₁ α₂ : ℝ)
    (h1m : α₁ ∈ Set.Icc 0 Real.pi) (h2m : α₂ ∈ Set.Icc 0 Real.pi) (h12 : α₁ < α₂)
    (h1eq : arMass T M r η cFun q α₁ = t₀) (h2eq : arMass T M r η cFun q α₂ = t₀) : False := by
  have hα1_pos : 0 < α₁ := by
    rcases eq_or_lt_of_le h1m.1 with rfl | hp
    · rw [arMass_zero] at h1eq; linarith
    · exact hp
  have hα2_lt : α₂ < Real.pi := by
    rcases eq_or_lt_of_le h2m.2 with hp | hlt
    · rw [hp, arMass_pi T M r η cFun q (hc_above q.1)] at h2eq; linarith
    · exact hlt
  have hA1_ne : ({z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
      dot2 (unorm (q.1 + α₁)) (psub z (pLine cFun q.1 q.2)) < 0} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all
      (by rw [show rMass T M r η _ = arMass T M r η cFun q α₁ from rfl, h1eq]; exact ht0)
  have hA2_rem : rMass T M r η {z | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
      0 < dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2))} = 1 / 2 - t₀ := by
    have hA_meas : MeasurableSet {z : ℝ × ℝ |
        0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} := by
      have heq : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} =
          {z : ℝ × ℝ | cFun q.1 - dot2 (unorm q.1) z < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun q.1 q.2 0 z]
        constructor <;> intro h <;> linarith
      rw [heq]; exact (isOpen_dot_gt (unorm q.1) (cFun q.1)).measurableSet
    have hsp := rMass_split_dot T M r η hA_meas (unorm (q.1 + α₂)) (unorm_sq _)
      (dot2 (unorm (q.1 + α₂)) (pLine cFun q.1 q.2))
    have hA_tot : rMass T M r η {z |
        0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} = 1 / 2 := by
      have heq : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} =
          {z : ℝ × ℝ | cFun q.1 - dot2 (unorm q.1) z < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun q.1 q.2 0 z]
        constructor <;> intro h <;> linarith
      rw [heq]; exact hc_above q.1
    have hS1 : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} ∩
        {z | dot2 (unorm (q.1 + α₂)) z -
          dot2 (unorm (q.1 + α₂)) (pLine cFun q.1 q.2) < 0} =
        {z | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
          dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    have hS2 : {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2))} ∩
        {z | dot2 (unorm (q.1 + α₂)) (pLine cFun q.1 q.2) -
          dot2 (unorm (q.1 + α₂)) z < 0} =
        {z | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
          0 < dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    rw [hA_tot, hS1, hS2] at hsp
    have hAr : rMass T M r η {z | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
        dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2)) < 0} = t₀ := h2eq
    linarith
  have hA2_ne : ({z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
      0 < dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2))} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all (by rw [hA2_rem]; linarith)
  rcases hA1_ne with ⟨z₁, hz1, hz1o⟩
  rcases hA2_ne with ⟨z₂, hz2, hz2o⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2
  let φ₁ : (ℝ × ℝ) → ℝ :=
    fun z => dot2 (unorm (q.1 + α₁)) (psub z (pLine cFun q.1 q.2))
  let φ₂ : (ℝ × ℝ) → ℝ :=
    fun z => dot2 (unorm (q.1 + α₂)) (psub z (pLine cFun q.1 q.2))
  have h1_neg : φ₁ z₁ < 0 := hz1.2
  have h1_pos : 0 < φ₁ z₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq0 | hlt0
    · have hs1 : 0 < Real.sin α₁ :=
        Real.sin_pos_of_pos_of_lt_pi hα1_pos (lt_trans h12 hα2_lt)
      have hs12 : 0 < Real.sin (α₂ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) (by linarith)
      have hw := dot2_unorm_wedge q.1 α₁ α₂ (psub z₂ (pLine cFun q.1 q.2))
      dsimp only [φ₁] at heq0
      rw [heq0, mul_zero, sub_zero] at hw
      have hpos1 : 0 < Real.sin α₁ * φ₂ z₂ := mul_pos hs1 hz2.2
      have hneg1 : -Real.sin (α₂ - α₁) *
          dot2 (unorm q.1) (psub z₂ (pLine cFun q.1 q.2)) < 0 := by
        nlinarith [mul_pos hs12 hz2.1]
      linarith
    · exact not_lt.mpr hz2.2.le (aRight_wedge h1m.1 h12 h2m.2 hz2.1 hlt0)
  have hgap := linear_crossing_open_pt hz1o hz2o
    (fun z => 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)))
    (fun s hs => by
      rw [dot2_psub_affine _ _ z₁ z₂ (1 - s) s (by ring)]
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0_pos
      · rw [← hs0]; linarith [hz1.1]
      · rcases eq_or_lt_of_le hs.2 with hs1 | hs1_lt
        · rw [hs1]; linarith [hz2.1]
        · exact add_pos (mul_pos (by linarith) hz1.1) (mul_pos hs0_pos hz2.1))
    φ₁ φ₂
    (fun a b hab => dot2_psub_affine _ _ z₁ z₂ a b hab)
    (fun a b hab => dot2_psub_affine _ _ z₁ z₂ a b hab)
    h1_neg h1_pos
    (fun z hzP hz1_0 => by
      have hs1 : 0 < Real.sin α₁ :=
        Real.sin_pos_of_pos_of_lt_pi hα1_pos (lt_trans h12 hα2_lt)
      have hs12 : 0 < Real.sin (α₂ - α₁) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) (by linarith)
      have hw := dot2_unorm_wedge q.1 α₁ α₂ (psub z (pLine cFun q.1 q.2))
      dsimp only [φ₁] at hz1_0
      rw [hz1_0, mul_zero, sub_zero] at hw
      have hneg : Real.sin α₁ * φ₂ z < 0 := by nlinarith [mul_pos hs12 hzP]
      by_contra hge; push Not at hge
      linarith [mul_nonneg hs1.le hge])
  let G := {z : ℝ × ℝ | 0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧
    0 < φ₁ z ∧ φ₂ z < 0}
  have hGo : IsOpen G := by
    dsimp only [G, φ₁, φ₂]
    exact isOpen_and (isOpen_dot_pos_psub (unorm q.1) (pLine cFun q.1 q.2))
      (isOpen_and (isOpen_dot_pos_psub (unorm (q.1 + α₁)) (pLine cFun q.1 q.2))
        (isOpen_dot_neg_psub (unorm (q.1 + α₂)) (pLine cFun q.1 q.2)))
  have hG_pos : 0 < rMass T M r η G := rMass_pos_of_open_nonempty hη hη1.le hM hr hGo hgap
  let E₁ := {z : ℝ × ℝ |
    0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧ φ₁ z < 0}
  let E₂ := {z : ℝ × ℝ |
    0 < dot2 (unorm q.1) (psub z (pLine cFun q.1 q.2)) ∧ φ₂ z < 0}
  have hdisj_G : Disjoint E₁ G := Set.disjoint_left.mpr fun z ha hb => by
    simp only [E₁, G, Set.mem_ofPred_eq] at ha hb; linarith
  have hE1o : IsOpen E₁ := by
    dsimp only [E₁, φ₁]
    exact isOpen_and (isOpen_dot_pos_psub _ _) (isOpen_dot_neg_psub _ _)
  have hE2o : IsOpen E₂ := by
    dsimp only [E₂, φ₂]
    exact isOpen_and (isOpen_dot_pos_psub _ _) (isOpen_dot_neg_psub _ _)
  have hsub_u : rMass T M r η (E₁ ∪ G) ≤ arMass T M r η cFun q α₂ := by
    refine integral_mono
      (integrable_indicator_rho T M r η (hE1o.union hGo).measurableSet)
      (integrable_indicator_rho T M r η hE2o.measurableSet) fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_union, E₁, G, Set.mem_ofPred_eq] at ha hb
      rcases ha with ⟨hP, h1⟩ | ⟨hP, _, h2⟩
      · exact hb ⟨hP, aRight_wedge h1m.1 h12 h2m.2 hP h1⟩
      · exact hb ⟨hP, h2⟩
    · exact rho_nonneg hη.le hη1.le hM hr z
    · exact le_refl _
  rw [rMass_union_disjoint T M r η hE1o.measurableSet hGo.measurableSet hdisj_G] at hsub_u
  have h1' : rMass T M r η E₁ = t₀ := h1eq
  linarith only [hsub_u, h1', h2eq, hG_pos]

private lemma exists_alpha_one (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_cont : Continuous cFun)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (t₀ : ℝ) (ht0 : 0 < t₀) (ht0h : t₀ < 1 / 2) :
    ∃ αFun : ℝ × ℝ → ℝ,
      Continuous αFun ∧
      (∀ q : ℝ × ℝ, αFun q ∈ Set.Icc 0 Real.pi) ∧
      (∀ q : ℝ × ℝ, arMass T M r η cFun q (αFun q) = t₀) := by
  have hAr_cont := arMass_cont T M r η hη.le hη1.le hM hr hc_cont
  exact continuous_unique_root (t₀ := t₀) Real.pi_pos.le
    (arMass T M r η cFun)
    (cont_sec₂ hAr_cont) (fun α _ => cont_sec₁ hAr_cont α)
    (fun q => by rw [arMass_zero]; exact ht0.le)
    (fun q => by rw [arMass_pi T M r η cFun q (hc_above q.1)]; exact ht0h.le)
    (arMass_mono T M r η hη.le hη1.le hM hr cFun)
    (arMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_above t₀ ht0 ht0h)

private lemma exists_alpha_funs (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_cont : Continuous cFun)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2) :
    ∃ α₁Fun α₂Fun : ℝ × ℝ → ℝ,
      Continuous α₁Fun ∧ Continuous α₂Fun ∧
      (∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < α₂Fun q ∧ α₂Fun q < Real.pi) ∧
      (∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6) ∧
      (∀ q : ℝ × ℝ, arMass T M r η cFun q (α₂Fun q) = 1 / 3) := by
  obtain ⟨α₁Fun, hα₁_cont, hα₁_mem, hα₁_eq⟩ :=
    exists_alpha_one T M r η hM hr hη hη1 hsub_all cFun hc_cont hc_above
      (1 / 6) (by norm_num) (by norm_num)
  obtain ⟨α₂Fun, hα₂_cont, hα₂_mem, hα₂_eq⟩ :=
    exists_alpha_one T M r η hM hr hη hη1 hsub_all cFun hc_cont hc_above
      (1 / 3) (by norm_num) (by norm_num)
  have hα_order : ∀ q, 0 < α₁Fun q ∧ α₁Fun q < α₂Fun q ∧ α₂Fun q < Real.pi :=
    fun q => by
    have h1p : 0 < α₁Fun q := lt_of_le_of_ne (hα₁_mem q).1 fun h0 => by
      have h := hα₁_eq q; rw [← h0, arMass_zero] at h; norm_num at h
    have h2l : α₂Fun q < Real.pi := lt_of_le_of_ne (hα₂_mem q).2 fun hpi => by
      have h := hα₂_eq q
      rw [hpi, arMass_pi T M r η cFun q (hc_above q.1)] at h
      norm_num at h
    have h12 : α₁Fun q < α₂Fun q := by
      by_contra hle; push Not at hle
      have hm := arMass_mono T M r η hη.le hη1.le hM hr cFun q (α₂Fun q) (α₁Fun q)
        (hα₂_mem q) (hα₁_mem q) hle
      rw [hα₂_eq q, hα₁_eq q] at hm
      norm_num at hm
    exact ⟨h1p, h12, h2l⟩
  exact ⟨α₁Fun, α₂Fun, hα₁_cont, hα₂_cont, hα_order, hα₁_eq, hα₂_eq⟩

private noncomputable def xmMass (T : Finset (ℝ × ℝ)) (M r η : ℝ) (cFun : ℝ → ℝ)
    (α₁Fun : ℝ × ℝ → ℝ) (θ x : ℝ) : ℝ :=
  rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
    0 < dot2 (unorm (θ + α₁Fun (θ, x))) (psub z (pLine cFun θ x))}

private lemma xmMass_cont (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    {cFun : ℝ → ℝ} (hc_cont : Continuous cFun)
    {α₁Fun : ℝ × ℝ → ℝ} (hα₁_cont : Continuous α₁Fun) :
    Continuous fun q : ℝ × ℝ => xmMass T M r η cFun α₁Fun q.1 q.2 := by
  have hpOf_cont := hpLine_cont hc_cont
  have h := continuous_rMass_dot2 T M r η hη0 hη1 hM hr
    (fun q : ℝ × ℝ => q.1) (fun q => q.1 + α₁Fun q)
    (fun _ => 1) (fun _ => -1)
    (fun _ => (0, 0)) (fun q => pLine cFun q.1 q.2)
    (fun q => cFun q.1) (fun _ => 0)
    continuous_fst (continuous_fst.add hα₁_cont)
    continuous_const continuous_const
    continuous_const hpOf_cont
    (hc_cont.comp continuous_fst) continuous_const
    (fun _ => one_ne_zero) (fun _ => by norm_num)
  have heq : (fun q : ℝ × ℝ => xmMass T M r η cFun α₁Fun q.1 q.2) =
      (fun q : ℝ × ℝ => rMass T M r η
        {z | 1 * (dot2 (unorm q.1) (psub z (0, 0)) - cFun q.1) < 0 ∧
             -1 * (dot2 (unorm (q.1 + α₁Fun q))
               (psub z (pLine cFun q.1 q.2)) - 0) < 0}) := by
    ext q; dsimp only [xmMass]; congr 1; ext z
    simp only [Set.mem_ofPred_eq, psub, sub_zero, Prod.mk.eta, one_mul, neg_one_mul, neg_lt_zero]
  rw [heq]; exact h

private lemma xmMass_lo (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_mem : ∀ θ, cFun θ ∈ Set.Icc (-(2 * M)) (2 * M))
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ : ℝ) : xmMass T M r η cFun α₁Fun θ (-(100 * M)) = 0 := by
  let x := -(100 * M)
  have hA_pi6 : arMass T M r η cFun (θ, x) (Real.pi / 6) = 1 / 2 := by
    have heq : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x)) ∧
        dot2 (unorm (θ + Real.pi / 6)) (psub z (pLine cFun θ x)) < 0} ∩ box2 (0, 0) M =
        {z : ℝ × ℝ | cFun θ - dot2 (unorm θ) z < 0} ∩ box2 (0, 0) M := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot_unorm_pLine cFun θ x 0 z]
      refine ⟨fun ⟨⟨h1, _⟩, hz⟩ => ⟨by linarith, hz⟩, fun ⟨h1, hz⟩ => ⟨⟨by linarith, ?_⟩, hz⟩⟩
      rw [dot2_unorm_add, dot_uvec_pLine, dot_unorm_pLine cFun θ x 0 z]
      have hu := (abs_lt.mp (dot2_bound_box hM (uvec θ) (uvec_sq θ) hz)).1
      have hc := hc_mem θ
      have hd := (abs_lt.mp (dot2_bound_box hM (unorm θ) (unorm_sq θ) hz)).2
      have hcos : Real.cos (Real.pi / 6) ≤ 1 := Real.cos_le_one _
      have hdu : 98 * M < dot2 (uvec θ) z - x := by dsimp only [x]; linarith
      have hdn : 0 < dot2 (unorm θ) z - cFun θ := by linarith
      have hdn_hi : dot2 (unorm θ) z - cFun θ < 4 * M := by linarith [hc.1, hc.2, hd]
      rw [Real.sin_pi_div_six]
      have hcos_mul : Real.cos (Real.pi / 6) * (dot2 (unorm θ) z - cFun θ) ≤ 4 * M :=
        le_of_lt (calc Real.cos (Real.pi / 6) * (dot2 (unorm θ) z - cFun θ)
            ≤ 1 * (dot2 (unorm θ) z - cFun θ) := mul_le_mul_of_nonneg_right hcos hdn.le
          _ = dot2 (unorm θ) z - cFun θ := one_mul _
          _ < 4 * M := hdn_hi)
      linarith
    dsimp only [arMass]
    rw [rMass_congr_box hsub_all heq]
    exact hc_above θ
  have hα_lt : α₁Fun (θ, x) < Real.pi / 6 := by
    by_contra hge; push Not at hge
    have hm := arMass_mono T M r η hη.le hη1.le hM hr cFun (θ, x) (Real.pi / 6) (α₁Fun (θ, x))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩ hge
    rw [hA_pi6, hα₁_eq (θ, x)] at hm
    norm_num at hm
  have hα_pos := (hα₁_range (θ, x)).1
  have hα_lt2 : α₁Fun (θ, x) < Real.pi / 2 := lt_trans hα_lt (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin (α₁Fun (θ, x)) :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_trans hα_lt2 (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos (α₁Fun (θ, x)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_pos], hα_lt2⟩
  have heq_empty : {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
      0 < dot2 (unorm (θ + α₁Fun (θ, x))) (psub z (pLine cFun θ x))} ∩ box2 (0, 0) M =
      (∅ : Set (ℝ × ℝ)) ∩ box2 (0, 0) M := by
    ext z
    simp only [Set.empty_inter, Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff,
      Set.mem_ofPred_eq, not_and]
    rintro ⟨h1, h2⟩ hz
    rw [dot2_unorm_add, dot_uvec_pLine, dot_unorm_pLine cFun θ x 0 z] at h2
    have hu := (abs_lt.mp (dot2_bound_box hM (uvec θ) (uvec_sq θ) hz)).1
    have hdu : 98 * M < dot2 (uvec θ) z - x := by dsimp only [x]; linarith
    have hneg1 : -Real.sin (α₁Fun (θ, x)) * (dot2 (uvec θ) z - x) < 0 := by
      rw [neg_mul, neg_lt_zero]; exact mul_pos hsin (by linarith)
    have hneg2 : Real.cos (α₁Fun (θ, x)) * (dot2 (unorm θ) z - cFun θ) < 0 :=
      mul_neg_of_pos_of_neg hcos h1
    linarith
  dsimp only [xmMass]
  rw [rMass_congr_box hsub_all heq_empty]
  unfold rMass; simp

private lemma xmMass_hi (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_mem : ∀ θ, cFun θ ∈ Set.Icc (-(2 * M)) (2 * M))
    (hc_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ : ℝ) : xmMass T M r η cFun α₁Fun θ (100 * M) = 1 / 2 := by
  let x := 100 * M
  have hA_5pi6 : arMass T M r η cFun (θ, x) (5 * Real.pi / 6) = 0 := by
    have heq_empty : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x)) ∧
        dot2 (unorm (θ + 5 * Real.pi / 6)) (psub z (pLine cFun θ x)) < 0} ∩ box2 (0, 0) M =
        (∅ : Set (ℝ × ℝ)) ∩ box2 (0, 0) M := by
      ext z
      simp only [Set.empty_inter, Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff,
        Set.mem_ofPred_eq, not_and]
      rintro ⟨h1, h2⟩ hz
      rw [dot2_unorm_add, dot_uvec_pLine, dot_unorm_pLine cFun θ x 0 z] at h2
      have hu := (abs_lt.mp (dot2_bound_box hM (uvec θ) (uvec_sq θ) hz)).2
      have hc := hc_mem θ
      have hd := (abs_lt.mp (dot2_bound_box hM (unorm θ) (unorm_sq θ) hz)).2
      have hdu : dot2 (uvec θ) z - x < -(98 * M) := by dsimp only [x]; linarith
      have hdn : 0 < dot2 (unorm θ) z - cFun θ := by
        have := dot_unorm_pLine cFun θ x 0 z; linarith
      have hdn_hi : dot2 (unorm θ) z - cFun θ < 4 * M := by linarith [hc.1, hc.2, hd]
      have hsin5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
        have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
        rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
      have hcos5 : -1 ≤ Real.cos (5 * Real.pi / 6) := Real.neg_one_le_cos _
      have hcos_mul : -(4 * M) < Real.cos (5 * Real.pi / 6) * (dot2 (unorm θ) z - cFun θ) := by
        have := mul_le_mul_of_nonneg_right hcos5 hdn.le
        linarith
      rw [hsin5] at h2
      linarith
    dsimp only [arMass]
    rw [rMass_congr_box hsub_all heq_empty]
    unfold rMass; simp
  have hα_gt : 5 * Real.pi / 6 < α₁Fun (θ, x) := by
    by_contra hle; push Not at hle
    have hm := arMass_mono T M r η hη.le hη1.le hM hr cFun (θ, x) (α₁Fun (θ, x))
      (5 * Real.pi / 6) ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    rw [hα₁_eq (θ, x), hA_5pi6] at hm
    norm_num at hm
  have hα_lt_pi := (hα₁_range (θ, x)).2
  have hα_gt2 : Real.pi / 2 < α₁Fun (θ, x) := lt_trans (by linarith [Real.pi_pos]) hα_gt
  have hsin : 0 < Real.sin (α₁Fun (θ, x)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans (by linarith [Real.pi_pos]) hα_gt2) hα_lt_pi
  have hcos : Real.cos (α₁Fun (θ, x)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hα_gt2
      (lt_trans hα_lt_pi (by linarith [Real.pi_pos]))
  have heq_below : {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
      0 < dot2 (unorm (θ + α₁Fun (θ, x))) (psub z (pLine cFun θ x))} ∩ box2 (0, 0) M =
      {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0} ∩ box2 (0, 0) M := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨h1, _⟩, hz⟩ => ⟨h1, hz⟩, fun ⟨h1, hz⟩ => ⟨⟨h1, ?_⟩, hz⟩⟩
    rw [dot2_unorm_add, dot_uvec_pLine, dot_unorm_pLine cFun θ x 0 z]
    have hu := (abs_lt.mp (dot2_bound_box hM (uvec θ) (uvec_sq θ) hz)).2
    have hdu : dot2 (uvec θ) z - x < -(98 * M) := by dsimp only [x]; linarith
    have hpos1 : 0 < -Real.sin (α₁Fun (θ, x)) * (dot2 (uvec θ) z - x) :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos hsin) (by linarith)
    have hpos2 : 0 < Real.cos (α₁Fun (θ, x)) * (dot2 (unorm θ) z - cFun θ) :=
      mul_pos_of_neg_of_neg hcos h1
    linarith
  dsimp only [xmMass]
  rw [rMass_congr_box hsub_all heq_below]
  exact hc_eq θ

private lemma xmAlpha_strict (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ x₁ x₂ : ℝ) (hx12 : x₁ < x₂) : α₁Fun (θ, x₁) < α₁Fun (θ, x₂) := by
  by_contra hle; push Not at hle
  let α := α₁Fun (θ, x₂)
  have hα_ord := hα₁_range (θ, x₂)
  have hshift : ∀ z, dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₂)) =
      dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁)) + (x₂ - x₁) * Real.sin α := by
    intro z
    rw [dot2_unorm_add, dot2_unorm_add, dot_uvec_pLine, dot_uvec_pLine,
      dot_unorm_pLine cFun θ x₁ 0 z, dot_unorm_pLine cFun θ x₂ 0 z]
    ring
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_ord.1 hα_ord.2
  have hΔ : 0 < (x₂ - x₁) * Real.sin α := mul_pos (by linarith) hsin
  have hA1_eq : arMass T M r η cFun (θ, x₁) α = 1 / 6 := by
    have hle_mass : arMass T M r η cFun (θ, x₂) α ≤ arMass T M r η cFun (θ, x₁) α := by
      refine integral_mono
        (integrable_indicator_rho T M r η
          (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pLine cFun θ x₂))
            (isOpen_dot_neg_psub (unorm (θ + α)) (pLine cFun θ x₂))).measurableSet)
        (integrable_indicator_rho T M r η
          (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pLine cFun θ x₁))
            (isOpen_dot_neg_psub (unorm (θ + α)) (pLine cFun θ x₁))).measurableSet)
        fun z => ?_
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs with ha hb hb
      · exact le_refl _
      · exfalso
        simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ _ 0 z] at ha hb
        exact hb ⟨ha.1, by linarith [hshift z, ha.2]⟩
      · exact rho_nonneg hη.le hη1.le hM hr z
      · exact le_refl _
    have hm1 := arMass_mono T M r η hη.le hη1.le hM hr cFun (θ, x₁) α (α₁Fun (θ, x₁))
      ⟨hα_ord.1.le, hα_ord.2.le⟩ ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩ hle
    have h16_2 : arMass T M r η cFun (θ, x₂) α = 1 / 6 := hα₁_eq (θ, x₂)
    have h16_1 : arMass T M r η cFun (θ, x₁) (α₁Fun (θ, x₁)) = 1 / 6 := hα₁_eq (θ, x₁)
    linarith
  have h_ne1 : ({z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₂)) ∧
      dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₂)) < 0} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all
      (by dsimp only [α]; rw [show rMass T M r η _ = arMass T M r η cFun (θ, x₂) (α₁Fun (θ, x₂))
        from rfl, hα₁_eq (θ, x₂)]; norm_num)
  have h_rem1 : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧
      0 < dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁))} = 1 / 2 - 1 / 6 := by
    have hA_meas : MeasurableSet {z : ℝ × ℝ |
        0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} := by
      have heq : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} =
          {z : ℝ × ℝ | cFun θ - dot2 (unorm θ) z < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ x₁ 0 z]
        constructor <;> intro h <;> linarith
      rw [heq]; exact (isOpen_dot_gt (unorm θ) (cFun θ)).measurableSet
    have hsp := rMass_split_dot T M r η hA_meas (unorm (θ + α)) (unorm_sq _)
      (dot2 (unorm (θ + α)) (pLine cFun θ x₁))
    have hA_tot : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} = 1 / 2 := by
      have heq : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} =
          {z : ℝ × ℝ | cFun θ - dot2 (unorm θ) z < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ x₁ 0 z]
        constructor <;> intro h <;> linarith
      rw [heq]; exact hc_above θ
    have hS1 : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} ∩
        {z | dot2 (unorm (θ + α)) z - dot2 (unorm (θ + α)) (pLine cFun θ x₁) < 0} =
        {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧
          dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    have hS2 : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁))} ∩
        {z | dot2 (unorm (θ + α)) (pLine cFun θ x₁) - dot2 (unorm (θ + α)) z < 0} =
        {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧
          0 < dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    rw [hA_tot, hS1, hS2] at hsp
    have hAr : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧
        dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁)) < 0} = 1 / 6 := hA1_eq
    linarith
  have h_ne2 : ({z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧
      0 < dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁))} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all (by rw [h_rem1]; norm_num)
  rcases h_ne1 with ⟨z₁, hz1, hz1o⟩
  rcases h_ne2 with ⟨z₂, hz2, hz2o⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2
  let φ₁ : (ℝ × ℝ) → ℝ := fun z => dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₂))
  let φ₂ : (ℝ × ℝ) → ℝ := fun z => dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁))
  have h1_neg : φ₁ z₁ < 0 := hz1.2
  have h1_pos : 0 < φ₁ z₂ := by dsimp only [φ₁]; linarith [hshift z₂, hz2.2]
  have hgap := linear_crossing_open_pt hz1o hz2o
    (fun z => 0 < dot2 (unorm θ) z - cFun θ)
    (fun s hs => by
      have hz1d : 0 < dot2 (unorm θ) z₁ - cFun θ := by
        linarith [dot_unorm_pLine cFun θ x₂ 0 z₁, hz1.1]
      have hz2d : 0 < dot2 (unorm θ) z₂ - cFun θ := by
        linarith [dot_unorm_pLine cFun θ x₁ 0 z₂, hz2.1]
      have hl : dot2 (unorm θ) ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2) -
          cFun θ = (1 - s) * (dot2 (unorm θ) z₁ - cFun θ) +
            s * (dot2 (unorm θ) z₂ - cFun θ) := by
        simp only [dot2]; ring
      rw [hl]
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0_pos
      · rw [← hs0]; linarith
      · rcases eq_or_lt_of_le hs.2 with hs1 | hs1_lt
        · rw [hs1]; linarith
        · exact add_pos (mul_pos (by linarith) hz1d) (mul_pos hs0_pos hz2d))
    φ₁ φ₂
    (fun a b hab => dot2_psub_affine _ _ z₁ z₂ a b hab)
    (fun a b hab => dot2_psub_affine _ _ z₁ z₂ a b hab)
    h1_neg h1_pos
    (fun z _ hz1_0 => by dsimp only [φ₁, φ₂] at hz1_0 ⊢; linarith [hshift z])
  let G := {z : ℝ × ℝ | 0 < dot2 (unorm θ) z - cFun θ ∧ 0 < φ₁ z ∧ φ₂ z < 0}
  have hGo : IsOpen G := by
    have heq : G = ({z | cFun θ - dot2 (unorm θ) z < 0} ∩
        {z | -1 * dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₂)) < 0}) ∩
        {z | 1 * dot2 (unorm (θ + α)) (psub z (pLine cFun θ x₁)) < 0} := by
      ext z; simp only [G, φ₁, φ₂, Set.mem_inter_iff, Set.mem_ofPred_eq, neg_one_mul,
        neg_lt_zero, one_mul, and_assoc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩
    rw [heq]; exact ((isOpen_dot_gt (unorm θ) (cFun θ)).inter
      (isOpen_dot_psub (-1) (unorm (θ + α)) (pLine cFun θ x₂))).inter
      (isOpen_dot_psub 1 (unorm (θ + α)) (pLine cFun θ x₁))
  have hG_pos : 0 < rMass T M r η G := rMass_pos_of_open_nonempty hη hη1.le hM hr hGo hgap
  let E₂ := {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₂)) ∧ φ₁ z < 0}
  let E₁ := {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ x₁)) ∧ φ₂ z < 0}
  have hdisj_G : Disjoint E₂ G := Set.disjoint_left.mpr fun z ha hb => by
    simp only [E₂, G, Set.mem_ofPred_eq] at ha hb; linarith
  have hE2o : IsOpen E₂ := by
    dsimp only [E₂, φ₁]
    exact isOpen_and (isOpen_dot_pos_psub _ _) (isOpen_dot_neg_psub _ _)
  have hE1o : IsOpen E₁ := by
    dsimp only [E₁, φ₂]
    exact isOpen_and (isOpen_dot_pos_psub _ _) (isOpen_dot_neg_psub _ _)
  have hsub_u : rMass T M r η (E₂ ∪ G) ≤ arMass T M r η cFun (θ, x₁) α := by
    refine integral_mono
      (integrable_indicator_rho T M r η (hE2o.union hGo).measurableSet)
      (integrable_indicator_rho T M r η hE1o.measurableSet) fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_union, E₂, G, Set.mem_ofPred_eq,
        dot_unorm_pLine cFun θ _ 0 z] at ha hb
      rcases ha with ⟨hP, h1⟩ | ⟨hP, _, h2⟩
      · exact hb ⟨hP, by linarith [hshift z]⟩
      · exact hb ⟨hP, h2⟩
    · exact rho_nonneg hη.le hη1.le hM hr z
    · exact le_refl _
  rw [rMass_union_disjoint T M r η hE2o.measurableSet hGo.measurableSet hdisj_G] at hsub_u
  have he2 : rMass T M r η E₂ = 1 / 6 := by
    dsimp only [E₂, φ₁, α]
    exact hα₁_eq (θ, x₂)
  have he1 : arMass T M r η cFun (θ, x₁) α = 1 / 6 := hA1_eq
  linarith only [hsub_u, he2, he1, hG_pos]

private lemma xmMass_wedge (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ x₁ x₂ : ℝ) (z : ℝ × ℝ) (hx12 : x₁ < x₂)
    (hηn : dot2 (unorm θ) z - cFun θ < 0)
    (hz1 : 0 < dot2 (unorm (θ + α₁Fun (θ, x₁))) (psub z (pLine cFun θ x₁))) :
    0 < dot2 (unorm (θ + α₁Fun (θ, x₂))) (psub z (pLine cFun θ x₂)) := by
  let a1 := α₁Fun (θ, x₁)
  let a2 := α₁Fun (θ, x₂)
  have ha12 : a1 < a2 := xmAlpha_strict T M r η hM hr hη hη1 hsub_all cFun hc_above
    α₁Fun hα₁_range hα₁_eq θ x₁ x₂ hx12
  have h1o := hα₁_range (θ, x₁)
  have h2o := hα₁_range (θ, x₂)
  have hs1 : 0 < Real.sin a1 := Real.sin_pos_of_pos_of_lt_pi h1o.1 h1o.2
  have hs2 : 0 < Real.sin a2 := Real.sin_pos_of_pos_of_lt_pi h2o.1 h2o.2
  have hs12 : 0 < Real.sin (a2 - a1) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha12) (by linarith only [h1o.1, h2o.2])
  have hid : Real.sin a2 * dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁)) -
      Real.sin a1 * dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) =
      -(x₂ - x₁) * Real.sin a1 * Real.sin a2 +
        Real.sin (a2 - a1) * (dot2 (unorm θ) z - cFun θ) := by
    rw [dot2_unorm_add, dot2_unorm_add, dot_uvec_pLine, dot_uvec_pLine,
      dot_unorm_pLine cFun θ x₁ 0 z, dot_unorm_pLine cFun θ x₂ 0 z, Real.sin_sub]
    ring
  have hprod_pos : 0 < Real.sin a1 * dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) := by
    have hterm1 : 0 < Real.sin a2 * dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁)) :=
      mul_pos hs2 hz1
    have hdx : -(x₂ - x₁) < 0 := by linarith only [hx12]
    have hterm2 : -(x₂ - x₁) * Real.sin a1 * Real.sin a2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdx hs1) hs2
    have hterm3 : Real.sin (a2 - a1) * (dot2 (unorm θ) z - cFun θ) < 0 :=
      mul_neg_of_pos_of_neg hs12 hηn
    linarith only [hid, hterm1, hterm2, hterm3]
  by_contra hle; push Not at hle
  linarith only [hprod_pos, mul_nonpos_of_nonneg_of_nonpos hs1.le hle]

private lemma xmMass_mono (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ x₁ x₂ : ℝ) (hle : x₁ ≤ x₂) :
    xmMass T M r η cFun α₁Fun θ x₁ ≤ xmMass T M r η cFun α₁Fun θ x₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · refine integral_mono
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_lt (unorm θ) (cFun θ))
          (isOpen_dot_pos_psub (unorm (θ + α₁Fun (θ, x₁)))
            (pLine cFun θ x₁))).measurableSet)
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_lt (unorm θ) (cFun θ))
          (isOpen_dot_pos_psub (unorm (θ + α₁Fun (θ, x₂)))
            (pLine cFun θ x₂))).measurableSet)
      fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_ofPred_eq] at ha hb
      exact hb ⟨ha.1, xmMass_wedge T M r η hM hr hη hη1 hsub_all cFun hc_above
        α₁Fun hα₁_range hα₁_eq θ x₁ x₂ z hlt ha.1 ha.2⟩
    · exact rho_nonneg hη.le hη1.le hM hr z
    · exact le_refl _

private lemma xmMass_uniq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (θ x₁ x₂ : ℝ) (hx12 : x₁ < x₂)
    (h1eq : xmMass T M r η cFun α₁Fun θ x₁ = 1 / 6)
    (h2eq : xmMass T M r η cFun α₁Fun θ x₂ = 1 / 6) : False := by
  let a1 := α₁Fun (θ, x₁)
  let a2 := α₁Fun (θ, x₂)
  have ha12 : a1 < a2 := xmAlpha_strict T M r η hM hr hη hη1 hsub_all cFun hc_above
    α₁Fun hα₁_range hα₁_eq θ x₁ x₂ hx12
  have h1o := hα₁_range (θ, x₁)
  have h2o := hα₁_range (θ, x₂)
  have hs1 : 0 < Real.sin a1 := Real.sin_pos_of_pos_of_lt_pi h1o.1 h1o.2
  have hs2 : 0 < Real.sin a2 := Real.sin_pos_of_pos_of_lt_pi h2o.1 h2o.2
  have hs12 : 0 < Real.sin (a2 - a1) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha12) (by linarith only [h1o.1, h2o.2])
  have hB1_ne : ({z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
      0 < dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁))} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all
      (by dsimp only [a1]; rw [show rMass T M r η _ = xmMass T M r η cFun α₁Fun θ x₁ from rfl,
        h1eq]; norm_num)
  have hB2_rem : rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
      dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) < 0} = 1 / 2 - 1 / 6 := by
    have hsp := rMass_split_dot T M r η (isOpen_dot_lt (unorm θ) (cFun θ)).measurableSet
      (unorm (θ + a2)) (unorm_sq _) (dot2 (unorm (θ + a2)) (pLine cFun θ x₂))
    have hb : rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2 := hc_eq θ
    have hS1 : {z | dot2 (unorm θ) z - cFun θ < 0} ∩
        {z | dot2 (unorm (θ + a2)) z - dot2 (unorm (θ + a2)) (pLine cFun θ x₂) < 0} =
        {z | dot2 (unorm θ) z - cFun θ < 0 ∧
          dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hbc⟩ <;> exact ⟨ha, by linarith⟩
    have hS2 : {z | dot2 (unorm θ) z - cFun θ < 0} ∩
        {z | dot2 (unorm (θ + a2)) (pLine cFun θ x₂) - dot2 (unorm (θ + a2)) z < 0} =
        {z | dot2 (unorm θ) z - cFun θ < 0 ∧
          0 < dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hbc⟩ <;> exact ⟨ha, by linarith⟩
    rw [hb, hS1, hS2] at hsp
    have h2' : rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
        0 < dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂))} = 1 / 6 := h2eq
    linarith only [hsp, h2']
  have hB2_ne : ({z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
      dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) < 0} ∩ openBox M).Nonempty :=
    openBox_nonempty_of_rMass_pos hsub_all (by rw [hB2_rem]; norm_num)
  rcases hB1_ne with ⟨z₁, hz1, hz1o⟩
  rcases hB2_ne with ⟨z₂, hz2, hz2o⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2
  let φ₁ : (ℝ × ℝ) → ℝ := fun z => -dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁))
  let φ₂ : (ℝ × ℝ) → ℝ := fun z => -dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂))
  have h1_neg : φ₁ z₁ < 0 := by dsimp only [φ₁]; linarith only [hz1.2]
  have h1_pos : 0 < φ₁ z₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq0 | hlt0
    · have hid : Real.sin a2 * dot2 (unorm (θ + a1)) (psub z₂ (pLine cFun θ x₁)) -
          Real.sin a1 * dot2 (unorm (θ + a2)) (psub z₂ (pLine cFun θ x₂)) =
          -(x₂ - x₁) * Real.sin a1 * Real.sin a2 +
            Real.sin (a2 - a1) * (dot2 (unorm θ) z₂ - cFun θ) := by
        rw [dot2_unorm_add, dot2_unorm_add, dot_uvec_pLine, dot_uvec_pLine,
          dot_unorm_pLine cFun θ x₁ 0 z₂, dot_unorm_pLine cFun θ x₂ 0 z₂, Real.sin_sub]
        ring
      have hz2_0 : dot2 (unorm (θ + a1)) (psub z₂ (pLine cFun θ x₁)) = 0 := by
        dsimp only [φ₁] at heq0; linarith only [heq0]
      rw [hz2_0, mul_zero, zero_sub] at hid
      have hpos_lhs : 0 < -(Real.sin a1 * dot2 (unorm (θ + a2)) (psub z₂ (pLine cFun θ x₂))) := by
        nlinarith only [mul_neg_of_pos_of_neg hs1 hz2.2]
      have hterm2 : -(x₂ - x₁) * Real.sin a1 * Real.sin a2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hx12]) hs1) hs2
      have hterm3 : Real.sin (a2 - a1) * (dot2 (unorm θ) z₂ - cFun θ) < 0 :=
        mul_neg_of_pos_of_neg hs12 hz2.1
      linarith only [hid, hpos_lhs, hterm2, hterm3]
    · exact not_lt.mpr hz2.2.le
        (xmMass_wedge T M r η hM hr hη hη1 hsub_all cFun hc_above α₁Fun hα₁_range hα₁_eq
          θ x₁ x₂ z₂ hx12 hz2.1 (by dsimp only [φ₁] at hlt0; linarith))
  have hgap := linear_crossing_open_pt hz1o hz2o
    (fun z => dot2 (unorm θ) z - cFun θ < 0)
    (fun s hs => by
      have hl : dot2 (unorm θ) ((1 - s) * z₁.1 + s * z₂.1, (1 - s) * z₁.2 + s * z₂.2) -
          cFun θ = (1 - s) * (dot2 (unorm θ) z₁ - cFun θ) +
            s * (dot2 (unorm θ) z₂ - cFun θ) := by
        simp only [dot2]; ring
      rw [hl]
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0_pos
      · rw [← hs0]; linarith only [hz1.1]
      · rcases eq_or_lt_of_le hs.2 with hs1' | hs1_lt
        · rw [hs1']; linarith only [hz2.1]
        · exact add_neg (mul_neg_of_pos_of_neg (by linarith only [hs1_lt]) hz1.1)
            (mul_neg_of_pos_of_neg hs0_pos hz2.1))
    φ₁ φ₂
    (fun a b hab => by
      dsimp only [φ₁]; rw [dot2_psub_affine _ _ z₁ z₂ a b hab]; ring)
    (fun a b hab => by
      dsimp only [φ₂]; rw [dot2_psub_affine _ _ z₁ z₂ a b hab]; ring)
    h1_neg h1_pos
    (fun z hzP hz1_0 => by
      have hid : Real.sin a2 * dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁)) -
          Real.sin a1 * dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) =
          -(x₂ - x₁) * Real.sin a1 * Real.sin a2 +
            Real.sin (a2 - a1) * (dot2 (unorm θ) z - cFun θ) := by
        rw [dot2_unorm_add, dot2_unorm_add, dot_uvec_pLine, dot_uvec_pLine,
          dot_unorm_pLine cFun θ x₁ 0 z, dot_unorm_pLine cFun θ x₂ 0 z, Real.sin_sub]
        ring
      have hz_0 : dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁)) = 0 := by
        dsimp only [φ₁] at hz1_0; linarith only [hz1_0]
      rw [hz_0, mul_zero, zero_sub] at hid
      have hterm2 : -(x₂ - x₁) * Real.sin a1 * Real.sin a2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hx12]) hs1) hs2
      have hterm3 : Real.sin (a2 - a1) * (dot2 (unorm θ) z - cFun θ) < 0 :=
        mul_neg_of_pos_of_neg hs12 hzP
      have hpos_prod : 0 < Real.sin a1 * dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) := by
        linarith only [hid, hterm2, hterm3]
      have hpos2 : 0 < dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) := by
        by_contra hnp; push Not at hnp
        linarith only [hpos_prod, mul_nonpos_of_nonneg_of_nonpos hs1.le hnp]
      dsimp only [φ₂]; linarith only [hpos2])
  let G := {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧ 0 < φ₁ z ∧ φ₂ z < 0}
  have hGo : IsOpen G := by
    have heq : G = ({z | dot2 (unorm θ) z - cFun θ < 0} ∩
        {z | 1 * dot2 (unorm (θ + a1)) (psub z (pLine cFun θ x₁)) < 0}) ∩
        {z | -1 * dot2 (unorm (θ + a2)) (psub z (pLine cFun θ x₂)) < 0} := by
      ext z; simp only [G, φ₁, φ₂, Set.mem_inter_iff, Set.mem_ofPred_eq, one_mul,
        neg_one_mul, neg_lt_zero, and_assoc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [heq]; exact ((isOpen_dot_lt (unorm θ) (cFun θ)).inter
      (isOpen_dot_psub 1 _ _)).inter (isOpen_dot_psub (-1) _ _)
  have hG_pos : 0 < rMass T M r η G := rMass_pos_of_open_nonempty hη hη1.le hM hr hGo hgap
  let E₁ := {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧ φ₁ z < 0}
  let E₂ := {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧ φ₂ z < 0}
  have hdisj_G : Disjoint E₁ G := Set.disjoint_left.mpr fun z ha hb => by
    simp only [E₁, G, Set.mem_ofPred_eq] at ha hb; linarith
  have hE1o : IsOpen E₁ := by
    dsimp only [E₁, φ₁]
    exact isOpen_and (isOpen_dot_lt _ _) (isOpen_neg_dot_neg_psub _ _)
  have hE2o : IsOpen E₂ := by
    dsimp only [E₂, φ₂]
    exact isOpen_and (isOpen_dot_lt _ _) (isOpen_neg_dot_neg_psub _ _)
  have hsub_u : rMass T M r η (E₁ ∪ G) ≤ xmMass T M r η cFun α₁Fun θ x₂ := by
    have hB2_eq : xmMass T M r η cFun α₁Fun θ x₂ = rMass T M r η E₂ := by
      dsimp only [xmMass]
      congr 1; ext z
      simp only [E₂, φ₂, a2, Set.mem_ofPred_eq, neg_lt_zero]
    rw [hB2_eq]
    refine integral_mono
      (integrable_indicator_rho T M r η (hE1o.union hGo).measurableSet)
      (integrable_indicator_rho T M r η hE2o.measurableSet) fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with ha hb hb
    · exact le_refl _
    · exfalso
      simp only [Set.mem_union, E₁, G, Set.mem_ofPred_eq, φ₁, φ₂] at ha hb
      rcases ha with ⟨hP, h1⟩ | ⟨hP, _, h2⟩
      · exact hb ⟨hP, by
          linarith only [xmMass_wedge T M r η hM hr hη hη1 hsub_all cFun hc_above
            α₁Fun hα₁_range hα₁_eq θ x₁ x₂ z hx12 hP (by linarith only [h1])]⟩
      · exact hb ⟨hP, h2⟩
    · exact rho_nonneg hη.le hη1.le hM hr z
    · exact le_refl _
  rw [rMass_union_disjoint T M r η hE1o.measurableSet hGo.measurableSet hdisj_G] at hsub_u
  have he1 : rMass T M r η E₁ = 1 / 6 := by
    have h1' := h1eq
    dsimp only [xmMass] at h1'
    rw [← h1']
    congr 1; ext z
    simp only [E₁, φ₁, a1, Set.mem_ofPred_eq, neg_lt_zero]
  linarith only [hsub_u, he1, h2eq, hG_pos]

private lemma exists_xmid_fun (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M)
    (cFun : ℝ → ℝ) (hc_cont : Continuous cFun)
    (hc_mem : ∀ θ, cFun θ ∈ Set.Icc (-(2 * M)) (2 * M))
    (hc_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (hc_pi : ∀ θ, cFun (θ + Real.pi) = -cFun θ)
    (α₁Fun : ℝ × ℝ → ℝ) (hα₁_cont : Continuous α₁Fun)
    (hα₁_range : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6) :
    ∃ xMid : ℝ → ℝ, Continuous xMid ∧
      (∀ θ, xMid θ ∈ Set.Icc (-(100 * M)) (100 * M)) ∧
      (∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
        0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ)))
          (psub z (pLine cFun θ (xMid θ)))} = 1 / 6) ∧
      (∀ θ, α₁Fun (θ + Real.pi, -xMid θ) = α₁Fun (θ, xMid θ)) ∧
      (∀ θ, xMid (θ + Real.pi) = -xMid θ) := by
  have hB1_cont := xmMass_cont T M r η hη.le hη1.le hM hr hc_cont hα₁_cont
  obtain ⟨xMid, hxMid_cont, hxMid_mem, hxMid_eq⟩ := continuous_unique_root (t₀ := 1 / 6)
    (by linarith : -(100 * M) ≤ 100 * M) (xmMass T M r η cFun α₁Fun)
    (cont_sec₂ hB1_cont) (fun x _ => cont_sec₁ hB1_cont x)
    (fun θ => by
      rw [xmMass_lo T M r η hM hr hη hη1 hsub_all cFun hc_mem hc_above α₁Fun hα₁_range hα₁_eq]
      norm_num)
    (fun θ => by
      rw [xmMass_hi T M r η hM hr hη hη1 hsub_all cFun hc_mem hc_eq α₁Fun hα₁_range hα₁_eq]
      norm_num)
    (fun θ x₁ x₂ _ _ hle =>
      xmMass_mono T M r η hM hr hη hη1 hsub_all cFun hc_above α₁Fun hα₁_range hα₁_eq θ x₁ x₂ hle)
    (fun θ x₁ x₂ _ _ hlt h1 h2 =>
      xmMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_eq hc_above α₁Fun hα₁_range hα₁_eq
        θ x₁ x₂ hlt h1 h2)
  have hα_pi : ∀ θ, α₁Fun (θ + Real.pi, -xMid θ) = α₁Fun (θ, xMid θ) := fun θ => by
    have hval : arMass T M r η cFun (θ + Real.pi, -xMid θ) (α₁Fun (θ, xMid θ)) = 1 / 6 := by
      have heq_s : {z : ℝ × ℝ |
          0 < dot2 (unorm (θ + Real.pi)) (psub z (pLine cFun (θ + Real.pi) (-xMid θ))) ∧
          dot2 (unorm (θ + Real.pi + α₁Fun (θ, xMid θ)))
            (psub z (pLine cFun (θ + Real.pi) (-xMid θ))) < 0} =
          {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
            0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ))) (psub z (pLine cFun θ (xMid θ)))} := by
        ext z
        rw [pLine_add_pi cFun hc_pi,
          show θ + Real.pi + α₁Fun (θ, xMid θ) = (θ + α₁Fun (θ, xMid θ)) + Real.pi by ring]
        have hn1 := dot_unorm_pLine cFun θ (xMid θ) 0 z
        simp only [Set.mem_ofPred_eq, dot2, psub, unorm_add_pi] at hn1 ⊢
        constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by linarith only [h1, hn1], by linarith only [h2]⟩
      dsimp only [arMass]; rw [heq_s]; exact hxMid_eq θ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact arMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_above (1 / 6) (by norm_num)
        (by norm_num) (θ + Real.pi, -xMid θ) (α₁Fun (θ + Real.pi, -xMid θ)) (α₁Fun (θ, xMid θ))
        ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩ ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩
        hlt (hα₁_eq _) hval
    · exact arMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_above (1 / 6) (by norm_num)
        (by norm_num) (θ + Real.pi, -xMid θ) (α₁Fun (θ, xMid θ)) (α₁Fun (θ + Real.pi, -xMid θ))
        ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩ ⟨(hα₁_range _).1.le, (hα₁_range _).2.le⟩
        hgt hval (hα₁_eq _)
  have hxMid_pi : ∀ θ, xMid (θ + Real.pi) = -xMid θ := fun θ => by
    have hxm := hxMid_mem θ
    have hmem_neg : -xMid θ ∈ Set.Icc (-(100 * M)) (100 * M) :=
      ⟨by linarith only [hxm.2], by linarith only [hxm.1]⟩
    have hval : xmMass T M r η cFun α₁Fun (θ + Real.pi) (-xMid θ) = 1 / 6 := by
      have heq_s : {z : ℝ × ℝ | dot2 (unorm (θ + Real.pi)) z - cFun (θ + Real.pi) < 0 ∧
          0 < dot2 (unorm (θ + Real.pi + α₁Fun (θ + Real.pi, -xMid θ)))
            (psub z (pLine cFun (θ + Real.pi) (-xMid θ)))} =
          {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ))) ∧
            dot2 (unorm (θ + α₁Fun (θ, xMid θ))) (psub z (pLine cFun θ (xMid θ))) < 0} := by
        ext z
        rw [hα_pi θ, pLine_add_pi cFun hc_pi, hc_pi,
          show θ + Real.pi + α₁Fun (θ, xMid θ) = (θ + α₁Fun (θ, xMid θ)) + Real.pi by ring]
        have hn1 := dot_unorm_pLine cFun θ (xMid θ) 0 z
        simp only [Set.mem_ofPred_eq, dot2, psub, unorm_add_pi] at hn1 ⊢
        constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by linarith only [h1, hn1], by linarith only [h2]⟩
      dsimp only [xmMass]; rw [heq_s]; exact hα₁_eq (θ, xMid θ)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact xmMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_eq hc_above α₁Fun hα₁_range hα₁_eq
        (θ + Real.pi) (xMid (θ + Real.pi)) (-xMid θ) hlt (hxMid_eq _) hval
    · exact xmMass_uniq T M r η hM hr hη hη1 hsub_all cFun hc_eq hc_above α₁Fun hα₁_range hα₁_eq
        (θ + Real.pi) (-xMid θ) (xMid (θ + Real.pi)) hgt hval (hxMid_eq _)
  exact ⟨xMid, hxMid_cont, hxMid_mem, hxMid_eq, hα_pi, hxMid_pi⟩

private noncomputable def b2Mass (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ) (θ : ℝ) : ℝ :=
  rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
    dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0 ∧
    0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ))}

private lemma b2Mass_cont (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    {pStar : ℝ → ℝ × ℝ} {a1Star a2Star : ℝ → ℝ}
    (hp : Continuous pStar) (ha1 : Continuous a1Star) (ha2 : Continuous a2Star) :
    Continuous (b2Mass T M r η pStar a1Star a2Star) := by
  have h := continuous_rMass_dot3 T M r η hη0 hη1 hM hr
    (fun θ => θ) (fun θ => θ + a1Star θ) (fun θ => θ + a2Star θ)
    (fun _ => 1) (fun _ => 1) (fun _ => -1)
    pStar pStar pStar
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    continuous_id (continuous_id.add ha1) (continuous_id.add ha2)
    continuous_const continuous_const continuous_const
    hp hp hp
    continuous_const continuous_const continuous_const
    (fun _ => one_ne_zero) (fun _ => one_ne_zero) (fun _ => by norm_num)
  have heq : b2Mass T M r η pStar a1Star a2Star =
      (fun θ => rMass T M r η
        {z | 1 * (dot2 (unorm θ) (psub z (pStar θ)) - 0) < 0 ∧
             1 * (dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) - 0) < 0 ∧
             -1 * (dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) - 0) < 0}) := by
    ext θ; dsimp only [b2Mass]; congr 1; ext z
    simp only [Set.mem_ofPred_eq, sub_zero, one_mul, neg_one_mul, neg_lt_zero]
  rw [heq]; exact h

private noncomputable def sectorA12 (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star : ℝ → ℝ) (θ a : ℝ) : ℝ :=
  rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
    0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) ∧
    dot2 (unorm (θ + a)) (psub z (pStar θ)) < 0}

private lemma sectorA12_mono (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM : 0 < M) (hr : 0 < r)
    (pStar : ℝ → ℝ × ℝ) (a1Star : ℝ → ℝ) (θ a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    sectorA12 T M r η pStar a1Star θ a ≤ sectorA12 T M r η pStar a1Star θ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · refine integral_mono
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pStar θ))
          (isOpen_and (isOpen_dot_pos_psub (unorm (θ + a1Star θ)) (pStar θ))
            (isOpen_dot_neg_psub (unorm (θ + a)) (pStar θ)))).measurableSet)
      (integrable_indicator_rho T M r η
        (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pStar θ))
          (isOpen_and (isOpen_dot_pos_psub (unorm (θ + a1Star θ)) (pStar θ))
            (isOpen_dot_neg_psub (unorm (θ + b)) (pStar θ)))).measurableSet)
      fun z => ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exfalso
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact h2 ⟨h1.1, h1.2.1, aRight_wedge ha hlt hb h1.1 h1.2.2⟩
    · exact rho_nonneg hη0 hη1 hM hr z
    · exact le_refl _

private lemma sectorA12_eq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ) (θ : ℝ)
    (ho : 0 < a1Star θ ∧ a1Star θ < a2Star θ ∧ a2Star θ < Real.pi)
    (hm1 : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} = 1 / 6)
    (hm2 : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} = 1 / 3) :
    sectorA12 T M r η pStar a1Star θ (a2Star θ) = 1 / 6 := by
  have hmA2 : MeasurableSet {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} :=
    (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pStar θ))
      (isOpen_dot_neg_psub (unorm (θ + a2Star θ)) (pStar θ))).measurableSet
  have hsp := rMass_split_dot T M r η hmA2 (unorm (θ + a1Star θ)) (unorm_sq _)
    (dot2 (unorm (θ + a1Star θ)) (pStar θ))
  have hS1 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
        dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} ∩
      {z | dot2 (unorm (θ + a1Star θ)) z - dot2 (unorm (θ + a1Star θ)) (pStar θ) < 0} =
      {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
        dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
    refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, by linarith only [h3]⟩, fun ⟨h1, h3⟩ =>
      ⟨⟨h1, aRight_wedge ho.1.le ho.2.1 ho.2.2.le h1 h3⟩, by linarith only [h3]⟩⟩
  have hS2 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
        dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} ∩
      {z | dot2 (unorm (θ + a1Star θ)) (pStar θ) - dot2 (unorm (θ + a1Star θ)) z < 0} =
      {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
        0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) ∧
        dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
    constructor <;> rintro h
    · exact ⟨h.1.1, by linarith only [h.2], h.1.2⟩
    · exact ⟨⟨h.1, h.2.2⟩, by linarith only [h.2.1]⟩
  rw [hS1, hS2] at hsp
  dsimp only [sectorA12]; linarith only [hsp, hm1, hm2]

private lemma sixSectors_of_eq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ) (θ : ℝ)
    (ho : 0 < a1Star θ ∧ a1Star θ < a2Star θ ∧ a2Star θ < Real.pi)
    (hm1 : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} = 1 / 6)
    (hm2 : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} = 1 / 3)
    (hAtot : rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} = 1 / 2)
    (hBtot : rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} = 1 / 2)
    (hxmid : rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
      0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ))} = 1 / 6)
    (hB2_eq : b2Mass T M r η pStar a1Star a2Star θ = 1 / 6) :
    ∃ p : ℝ × ℝ, ∃ θ₀ α₁ α₂ : ℝ,
      0 < α₁ ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
      rMass T M r η {z | 0 < dot2 (unorm θ₀) (psub z p) ∧
        dot2 (unorm (θ₀ + α₁)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ₀ + α₁)) (psub z p) ∧
        dot2 (unorm (θ₀ + α₂)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ₀ + α₂)) (psub z p) ∧
        0 < dot2 (unorm θ₀) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm θ₀) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ₀ + α₁)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ₀ + α₁)) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ₀ + α₂)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ₀ + α₂)) (psub z p) < 0 ∧
        dot2 (unorm θ₀) (psub z p) < 0} = 1 / 6 := by
  refine ⟨pStar θ, θ, a1Star θ, a2Star θ, ho.1, ho.2.1, ho.2.2, hm1, ?_, ?_, hxmid, ?_, ?_⟩
  · have hmA2 : MeasurableSet {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
        dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} :=
      (isOpen_and (isOpen_dot_pos_psub (unorm θ) (pStar θ))
        (isOpen_dot_neg_psub (unorm (θ + a2Star θ)) (pStar θ))).measurableSet
    have hsp := rMass_split_dot T M r η hmA2 (unorm (θ + a1Star θ)) (unorm_sq _)
      (dot2 (unorm (θ + a1Star θ)) (pStar θ))
    have hS1 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
          dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} ∩
        {z | dot2 (unorm (θ + a1Star θ)) z - dot2 (unorm (θ + a1Star θ)) (pStar θ) < 0} =
        {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
          dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, by linarith only [h3]⟩, fun ⟨h1, h3⟩ =>
        ⟨⟨h1, aRight_wedge ho.1.le ho.2.1 ho.2.2.le h1 h3⟩, by linarith only [h3]⟩⟩
    have hS2 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
          dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} ∩
        {z | dot2 (unorm (θ + a1Star θ)) (pStar θ) - dot2 (unorm (θ + a1Star θ)) z < 0} =
        {z | 0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) ∧
          dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      refine ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨by linarith only [h3], h2⟩, fun ⟨h3, h2⟩ => ?_⟩
      refine ⟨⟨?_, h2⟩, by linarith only [h3]⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq0 | hlt0
      · have hs1 := Real.sin_pos_of_pos_of_lt_pi ho.1 (lt_trans ho.2.1 ho.2.2)
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (lt_trans ho.1 ho.2.1) ho.2.2
        have hw := dot2_unorm_wedge θ (a1Star θ) (a2Star θ) (psub z (pStar θ))
        simp only [dot2, psub] at hw heq0 h2 h3
        rw [heq0, mul_zero] at hw
        nlinarith only [hw, mul_neg_of_pos_of_neg hs1 h2, mul_pos hs2 h3]
      · have hs1 := Real.sin_pos_of_pos_of_lt_pi ho.1 (lt_trans ho.2.1 ho.2.2)
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (lt_trans ho.1 ho.2.1) ho.2.2
        have hs12 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho.2.1)
          (by linarith only [ho.1, ho.2.2])
        have hw := dot2_unorm_wedge θ (a1Star θ) (a2Star θ) (psub z (pStar θ))
        simp only [dot2, psub] at hw hlt0 h2 h3
        nlinarith only [hw, mul_neg_of_pos_of_neg hs1 h2, mul_pos hs2 h3,
          mul_neg_of_pos_of_neg hs12 hlt0]
    rw [hS1, hS2] at hsp
    linarith only [hsp, hm1, hm2]
  · have hmA : MeasurableSet {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} :=
      (isOpen_dot_pos_psub (unorm θ) (pStar θ)).measurableSet
    have hsp := rMass_split_dot T M r η hmA (unorm (θ + a2Star θ)) (unorm_sq _)
      (dot2 (unorm (θ + a2Star θ)) (pStar θ))
    have hS1 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} ∩
        {z | dot2 (unorm (θ + a2Star θ)) z - dot2 (unorm (θ + a2Star θ)) (pStar θ) < 0} =
        {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
          dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    have hS2 : {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} ∩
        {z | dot2 (unorm (θ + a2Star θ)) (pStar θ) - dot2 (unorm (θ + a2Star θ)) z < 0} =
        {z | 0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) ∧
          0 < dot2 (unorm θ) (psub z (pStar θ))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      refine ⟨fun ⟨ha, hb⟩ => ⟨by linarith, ha⟩, fun ⟨hb, ha⟩ => ⟨ha, by linarith⟩⟩
    rw [hAtot, hS1, hS2] at hsp
    linarith only [hsp, hm2]
  · have heq : {z : ℝ × ℝ | dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0 ∧
        0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ))} =
        {z : ℝ × ℝ | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
          dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0 ∧
          0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ))} := by
      ext z; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq0 | hlt0
      · have hs1 := Real.sin_pos_of_pos_of_lt_pi ho.1 (lt_trans ho.2.1 ho.2.2)
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (lt_trans ho.1 ho.2.1) ho.2.2
        have hw := dot2_unorm_wedge θ (a1Star θ) (a2Star θ) (psub z (pStar θ))
        rw [← heq0, mul_zero] at hw
        nlinarith only [hw, mul_pos hs1 h2, mul_neg_of_pos_of_neg hs2 h1]
      · exact not_lt.mpr h2.le (aRight_wedge ho.1.le ho.2.1 ho.2.2.le hlt0 h1)
    rw [heq]; exact hB2_eq
  · have hmB : MeasurableSet {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} :=
      (isOpen_dot_neg_psub (unorm θ) (pStar θ)).measurableSet
    have hsp1 := rMass_split_dot T M r η hmB (unorm (θ + a1Star θ)) (unorm_sq _)
      (dot2 (unorm (θ + a1Star θ)) (pStar θ))
    have hS1_a : {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} ∩
        {z | dot2 (unorm (θ + a1Star θ)) (pStar θ) - dot2 (unorm (θ + a1Star θ)) z < 0} =
        {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
          0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    let R1 := {z : ℝ × ℝ | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
      dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0}
    have hS1_b : {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} ∩
        {z | dot2 (unorm (θ + a1Star θ)) z - dot2 (unorm (θ + a1Star θ)) (pStar θ) < 0} = R1 := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R1, dot2, psub]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩
    rw [hBtot, hS1_a, hS1_b, hxmid] at hsp1
    have hR1 : rMass T M r η R1 = 1 / 3 := by linarith only [hsp1]
    have hmR1 : MeasurableSet R1 :=
      (isOpen_and (isOpen_dot_neg_psub (unorm θ) (pStar θ))
        (isOpen_dot_neg_psub (unorm (θ + a1Star θ)) (pStar θ))).measurableSet
    have hsp2 := rMass_split_dot T M r η hmR1 (unorm (θ + a2Star θ)) (unorm_sq _)
      (dot2 (unorm (θ + a2Star θ)) (pStar θ))
    have hS2_a : R1 ∩ {z | dot2 (unorm (θ + a2Star θ)) (pStar θ) -
          dot2 (unorm (θ + a2Star θ)) z < 0} =
        {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
          dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0 ∧
          0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ))} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R1, dot2, psub]
      refine ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, by linarith⟩,
        fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hb⟩, by linarith⟩⟩
    have hS2_b : R1 ∩ {z | dot2 (unorm (θ + a2Star θ)) z -
          dot2 (unorm (θ + a2Star θ)) (pStar θ) < 0} =
        {z | dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0 ∧
          dot2 (unorm θ) (psub z (pStar θ)) < 0} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R1, dot2, psub]
      refine ⟨fun ⟨⟨ha, _⟩, hc⟩ => ⟨by linarith only [hc], ha⟩, fun ⟨hc, ha⟩ => ?_⟩
      refine ⟨⟨ha, ?_⟩, by linarith only [hc]⟩
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq0 | hlt0
      · have hs1 := Real.sin_pos_of_pos_of_lt_pi ho.1 (lt_trans ho.2.1 ho.2.2)
        have hs2 := Real.sin_pos_of_pos_of_lt_pi (lt_trans ho.1 ho.2.1) ho.2.2
        have hs12 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ho.2.1)
          (by linarith only [ho.1, ho.2.2])
        have hw := dot2_unorm_wedge θ (a1Star θ) (a2Star θ) (psub z (pStar θ))
        simp only [dot2, psub] at hw heq0 ha hc
        rw [← heq0, mul_zero, sub_zero] at hw
        nlinarith only [hw, mul_neg_of_pos_of_neg hs1 hc, mul_neg_of_pos_of_neg hs12 ha]
      · have ha' : 0 < dot2 (unorm θ) (psub (pStar θ) z) := by
          simp only [dot2, psub]; linarith only [ha]
        have hb' : dot2 (unorm (θ + a1Star θ)) (psub (pStar θ) z) < 0 := by
          simp only [dot2, psub]; linarith only [hlt0]
        have hc' := aRight_wedge ho.1.le ho.2.1 ho.2.2.le ha' hb'
        simp only [dot2, psub] at hc' hc; linarith only [hc', hc]
    rw [hR1, hS2_a, hS2_b] at hsp2
    have hb2' : rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
        dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0 ∧
        0 < dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ))} = 1 / 6 := hB2_eq
    linarith only [hsp2, hb2']

private lemma b2Mass_zero_eq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ)
    (hp_sym : pStar Real.pi = pStar 0) (ha_sym : a1Star Real.pi = a1Star 0) :
    b2Mass T M r η pStar a1Star a2Star 0 =
      sectorA12 T M r η pStar a1Star Real.pi (a2Star 0) := by
  have hu0 : unorm Real.pi = (-(unorm 0).1, -(unorm 0).2) := by
    simpa only [zero_add] using unorm_add_pi 0
  have hu1 : unorm (Real.pi + a1Star 0) =
      (-(unorm (0 + a1Star 0)).1, -(unorm (0 + a1Star 0)).2) := by
    rw [show Real.pi + a1Star 0 = (0 + a1Star 0) + Real.pi by ring, unorm_add_pi]
  have hu2 : unorm (Real.pi + a2Star 0) =
      (-(unorm (0 + a2Star 0)).1, -(unorm (0 + a2Star 0)).2) := by
    rw [show Real.pi + a2Star 0 = (0 + a2Star 0) + Real.pi by ring, unorm_add_pi]
  dsimp only [b2Mass, sectorA12]
  congr 1; ext z
  rw [hp_sym, ha_sym, hu0, hu1, hu2]
  simp only [Set.mem_ofPred_eq, dot2, psub]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

private lemma b2Mass_pi_eq (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ)
    (hp_sym : pStar Real.pi = pStar 0) (ha_sym : a1Star Real.pi = a1Star 0) :
    b2Mass T M r η pStar a1Star a2Star Real.pi =
      sectorA12 T M r η pStar a1Star 0 (a2Star Real.pi) := by
  have hu0 : unorm Real.pi = (-(unorm 0).1, -(unorm 0).2) := by
    simpa only [zero_add] using unorm_add_pi 0
  have hu1 : unorm (Real.pi + a1Star 0) =
      (-(unorm (0 + a1Star 0)).1, -(unorm (0 + a1Star 0)).2) := by
    rw [show Real.pi + a1Star 0 = (0 + a1Star 0) + Real.pi by ring, unorm_add_pi]
  have hu2 : unorm (Real.pi + a2Star Real.pi) =
      (-(unorm (0 + a2Star Real.pi)).1, -(unorm (0 + a2Star Real.pi)).2) := by
    rw [show Real.pi + a2Star Real.pi = (0 + a2Star Real.pi) + Real.pi by ring, unorm_add_pi]
  dsimp only [b2Mass, sectorA12]
  congr 1; ext z
  rw [hp_sym, ha_sym, hu0, hu1, hu2]
  simp only [Set.mem_ofPred_eq, dot2, psub]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

private lemma exists_six_sectors_ivt (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM0 : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (pStar : ℝ → ℝ × ℝ) (a1Star a2Star : ℝ → ℝ)
    (hpStar_cont : Continuous pStar) (ha1Star_cont : Continuous a1Star)
    (ha2Star_cont : Continuous a2Star)
    (hp_sym : pStar Real.pi = pStar 0) (ha_sym : a1Star Real.pi = a1Star 0)
    (ho : ∀ θ, 0 < a1Star θ ∧ a1Star θ < a2Star θ ∧ a2Star θ < Real.pi)
    (hm1 : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} = 1 / 6)
    (hm2 : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} = 1 / 3)
    (hAtot : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} = 1 / 2)
    (hBtot : ∀ θ, rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} = 1 / 2)
    (hxmid : ∀ θ, rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
      0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ))} = 1 / 6) :
    ∃ p : ℝ × ℝ, ∃ θ α₁ α₂ : ℝ,
      0 < α₁ ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
      rMass T M r η {z | 0 < dot2 (unorm θ) (psub z p) ∧
        dot2 (unorm (θ + α₁)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₁)) (psub z p) ∧
        dot2 (unorm (θ + α₂)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₂)) (psub z p) ∧
        0 < dot2 (unorm θ) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm θ) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₁)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₁)) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₂)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₂)) (psub z p) < 0 ∧
        dot2 (unorm θ) (psub z p) < 0} = 1 / 6 := by
  have hB2_cont : Continuous (b2Mass T M r η pStar a1Star a2Star) :=
    b2Mass_cont T M r η hη.le hη1.le hM0 hr hpStar_cont ha1Star_cont ha2Star_cont
  have hA12_eq : ∀ θ, sectorA12 T M r η pStar a1Star θ (a2Star θ) = 1 / 6 := fun θ =>
    sectorA12_eq T M r η pStar a1Star a2Star θ (ho θ) (hm1 θ) (hm2 θ)
  have hB2_0 := b2Mass_zero_eq T M r η pStar a1Star a2Star hp_sym ha_sym
  have hB2_pi := b2Mass_pi_eq T M r η pStar a1Star a2Star hp_sym ha_sym
  have ho0 := ho 0
  have hopi := ho Real.pi
  rcases le_total (a2Star 0) (a2Star Real.pi) with h0pi | hpi0
  · have hlo : b2Mass T M r η pStar a1Star a2Star 0 ≤ 1 / 6 := by
      rw [hB2_0, ← hA12_eq Real.pi]
      exact sectorA12_mono T M r η hη.le hη1.le hM0 hr pStar a1Star Real.pi
        (a2Star 0) (a2Star Real.pi) (le_trans ho0.1.le ho0.2.1.le) h0pi hopi.2.2.le
    have hhi : 1 / 6 ≤ b2Mass T M r η pStar a1Star a2Star Real.pi := by
      rw [hB2_pi, ← hA12_eq 0]
      exact sectorA12_mono T M r η hη.le hη1.le hM0 hr pStar a1Star 0
        (a2Star 0) (a2Star Real.pi) (le_trans ho0.1.le ho0.2.1.le) h0pi hopi.2.2.le
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc Real.pi_pos.le hB2_cont.continuousOn ⟨hlo, hhi⟩
    exact sixSectors_of_eq T M r η pStar a1Star a2Star θ (ho θ) (hm1 θ) (hm2 θ)
      (hAtot θ) (hBtot θ) (hxmid θ) hθ
  · have hlo : b2Mass T M r η pStar a1Star a2Star Real.pi ≤ 1 / 6 := by
      rw [hB2_pi, ← hA12_eq 0]
      exact sectorA12_mono T M r η hη.le hη1.le hM0 hr pStar a1Star 0
        (a2Star Real.pi) (a2Star 0) (le_trans hopi.1.le hopi.2.1.le) hpi0 ho0.2.2.le
    have hhi : 1 / 6 ≤ b2Mass T M r η pStar a1Star a2Star 0 := by
      rw [hB2_0, ← hA12_eq Real.pi]
      exact sectorA12_mono T M r η hη.le hη1.le hM0 hr pStar a1Star Real.pi
        (a2Star Real.pi) (a2Star 0) (le_trans hopi.1.le hopi.2.1.le) hpi0 ho0.2.2.le
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hB2_cont.continuousOn ⟨hlo, hhi⟩
    exact sixSectors_of_eq T M r η pStar a1Star a2Star θ (ho θ) (hm1 θ) (hm2 θ)
      (hAtot θ) (hBtot θ) (hxmid θ) hθ

private lemma star_hAtot (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (cFun xMid : ℝ → ℝ)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (θ : ℝ) :
    rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ)))} = 1 / 2 := by
  have heq : {z : ℝ × ℝ | 0 < dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ)))} =
      {z : ℝ × ℝ | cFun θ - dot2 (unorm θ) z < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ _ 0 z]
    constructor <;> intro h <;> linarith
  rw [heq]; exact hc_above θ

private lemma star_hBtot (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (cFun xMid : ℝ → ℝ)
    (hc_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2)
    (θ : ℝ) :
    rMass T M r η {z | dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ))) < 0} = 1 / 2 := by
  have heq : {z : ℝ × ℝ | dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ))) < 0} =
      {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0} := by
    ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ _ 0 z]
  rw [heq]; exact hc_eq θ

private lemma star_hxmid (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (cFun xMid : ℝ → ℝ) (α₁Fun : ℝ × ℝ → ℝ)
    (hxMid_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
      0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ))) (psub z (pLine cFun θ (xMid θ)))} = 1 / 6)
    (θ : ℝ) :
    rMass T M r η {z | dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ))) < 0 ∧
      0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ)))
        (psub z (pLine cFun θ (xMid θ)))} = 1 / 6 := by
  have heq : {z : ℝ × ℝ | dot2 (unorm θ) (psub z (pLine cFun θ (xMid θ))) < 0 ∧
        0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ))) (psub z (pLine cFun θ (xMid θ)))} =
      {z : ℝ × ℝ | dot2 (unorm θ) z - cFun θ < 0 ∧
        0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ))) (psub z (pLine cFun θ (xMid θ)))} := by
    ext z; simp only [Set.mem_ofPred_eq, dot_unorm_pLine cFun θ _ 0 z]
  rw [heq]; exact hxMid_eq θ

private lemma exists_six_sectors_from_funs (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hM0 : 0 < M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (cFun : ℝ → ℝ) (hc_cont : Continuous cFun)
    (hc_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0} = 1 / 2)
    (hc_above : ∀ θ, rMass T M r η {z | cFun θ - dot2 (unorm θ) z < 0} = 1 / 2)
    (hc_pi : ∀ θ, cFun (θ + Real.pi) = -cFun θ)
    (α₁Fun α₂Fun : ℝ × ℝ → ℝ)
    (hα₁_cont : Continuous α₁Fun) (hα₂_cont : Continuous α₂Fun)
    (hα_order : ∀ q : ℝ × ℝ, 0 < α₁Fun q ∧ α₁Fun q < α₂Fun q ∧ α₂Fun q < Real.pi)
    (hα₁_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₁Fun q) = 1 / 6)
    (hα₂_eq : ∀ q : ℝ × ℝ, arMass T M r η cFun q (α₂Fun q) = 1 / 3)
    (xMid : ℝ → ℝ) (hxMid_cont : Continuous xMid)
    (hxMid_eq : ∀ θ, rMass T M r η {z | dot2 (unorm θ) z - cFun θ < 0 ∧
      0 < dot2 (unorm (θ + α₁Fun (θ, xMid θ)))
        (psub z (pLine cFun θ (xMid θ)))} = 1 / 6)
    (hα_pi : ∀ θ, α₁Fun (θ + Real.pi, -xMid θ) = α₁Fun (θ, xMid θ))
    (hxMid_pi : ∀ θ, xMid (θ + Real.pi) = -xMid θ) :
    ∃ p : ℝ × ℝ, ∃ θ α₁ α₂ : ℝ,
      0 < α₁ ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
      rMass T M r η {z | 0 < dot2 (unorm θ) (psub z p) ∧
        dot2 (unorm (θ + α₁)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₁)) (psub z p) ∧
        dot2 (unorm (θ + α₂)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₂)) (psub z p) ∧
        0 < dot2 (unorm θ) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm θ) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₁)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₁)) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₂)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₂)) (psub z p) < 0 ∧
        dot2 (unorm θ) (psub z p) < 0} = 1 / 6 := by
  let pStar : ℝ → ℝ × ℝ := fun θ => pLine cFun θ (xMid θ)
  let a1Star : ℝ → ℝ := fun θ => α₁Fun (θ, xMid θ)
  let a2Star : ℝ → ℝ := fun θ => α₂Fun (θ, xMid θ)
  have hpStar_cont : Continuous pStar := by
    dsimp only [pStar, pLine, uvec, unorm]
    exact ((hxMid_cont.mul Real.continuous_cos).add
      (hc_cont.mul Real.continuous_sin.neg)).prodMk
      ((hxMid_cont.mul Real.continuous_sin).add
      (hc_cont.mul Real.continuous_cos))
  have ha1Star_cont : Continuous a1Star := by
    dsimp only [a1Star]
    exact hα₁_cont.comp (continuous_id.prodMk hxMid_cont)
  have ha2Star_cont : Continuous a2Star := by
    dsimp only [a2Star]
    exact hα₂_cont.comp (continuous_id.prodMk hxMid_cont)
  have hp_sym : pStar Real.pi = pStar 0 := by
    have hp := show pStar (0 + Real.pi) = pStar 0 by
      dsimp only [pStar]; rw [hxMid_pi, pLine_add_pi cFun hc_pi]
    simpa only [zero_add] using hp
  have ha_sym : a1Star Real.pi = a1Star 0 := by
    have ha := show a1Star (0 + Real.pi) = a1Star 0 by
      dsimp only [a1Star]; rw [hxMid_pi, hα_pi]
    simpa only [zero_add] using ha
  have hm1' : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ)) < 0} = 1 / 6 := by
    intro θ; dsimp only [pStar, a1Star]
    have h := hα₁_eq (θ, xMid θ); dsimp only [arMass] at h; exact h
  have hm2' : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ)) ∧
      dot2 (unorm (θ + a2Star θ)) (psub z (pStar θ)) < 0} = 1 / 3 := by
    intro θ; dsimp only [pStar, a2Star]
    have h := hα₂_eq (θ, xMid θ); dsimp only [arMass] at h; exact h
  have hAtot' : ∀ θ, rMass T M r η {z | 0 < dot2 (unorm θ) (psub z (pStar θ))} = 1 / 2 := by
    intro θ; dsimp only [pStar]; exact star_hAtot T M r η cFun xMid hc_above θ
  have hBtot' : ∀ θ, rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0} = 1 / 2 := by
    intro θ; dsimp only [pStar]; exact star_hBtot T M r η cFun xMid hc_eq θ
  have hxmid' : ∀ θ, rMass T M r η {z | dot2 (unorm θ) (psub z (pStar θ)) < 0 ∧
      0 < dot2 (unorm (θ + a1Star θ)) (psub z (pStar θ))} = 1 / 6 := by
    intro θ; dsimp only [pStar, a1Star]
    exact star_hxmid T M r η cFun xMid α₁Fun hxMid_eq θ
  exact exists_six_sectors_ivt T M r η hM0 hr hη hη1 pStar a1Star a2Star
    hpStar_cont ha1Star_cont ha2Star_cont hp_sym ha_sym
    (fun θ => hα_order (θ, xMid θ)) hm1' hm2' hAtot' hBtot' hxmid'

private lemma exists_six_sectors (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 1 ≤ M) (hr : 0 < r) (hη : 0 < η) (hη1 : η < 1)
    (hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M) :
    ∃ p : ℝ × ℝ, ∃ θ α₁ α₂ : ℝ,
      0 < α₁ ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
      rMass T M r η {z | 0 < dot2 (unorm θ) (psub z p) ∧
        dot2 (unorm (θ + α₁)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₁)) (psub z p) ∧
        dot2 (unorm (θ + α₂)) (psub z p) < 0} = 1 / 6 ∧
      rMass T M r η {z | 0 < dot2 (unorm (θ + α₂)) (psub z p) ∧
        0 < dot2 (unorm θ) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm θ) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₁)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₁)) (psub z p) < 0 ∧
        0 < dot2 (unorm (θ + α₂)) (psub z p)} = 1 / 6 ∧
      rMass T M r η {z | dot2 (unorm (θ + α₂)) (psub z p) < 0 ∧
        dot2 (unorm θ) (psub z p) < 0} = 1 / 6 := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨cFun, hc_cont, hc_mem, hc_eq, hc_above, hc_pi⟩ :=
    exists_halfplane_fun T M r η hn hM0 hr hη hη1 hsub_all
  obtain ⟨α₁Fun, α₂Fun, hα₁_cont, hα₂_cont, hα_order, hα₁_eq, hα₂_eq⟩ :=
    exists_alpha_funs T M r η hM0 hr hη hη1 hsub_all cFun hc_cont hc_above
  obtain ⟨xMid, hxMid_cont, _, hxMid_eq, hα_pi, hxMid_pi⟩ :=
    exists_xmid_fun T M r η hM0 hr hη hη1 hsub_all cFun hc_cont hc_mem hc_eq hc_above hc_pi
      α₁Fun hα₁_cont (fun q => ⟨(hα_order q).1, lt_trans (hα_order q).2.1 (hα_order q).2.2⟩)
      hα₁_eq
  exact exists_six_sectors_from_funs T M r η hM0 hr hη hη1 cFun hc_cont hc_eq hc_above hc_pi
    α₁Fun α₂Fun hα₁_cont hα₂_cont hα_order hα₁_eq hα₂_eq
    xMid hxMid_cont hxMid_eq hα_pi hxMid_pi

private lemma strip_lemma {T : Finset (ℝ × ℝ)} {M r : ℝ} (_hM : 0 < M) (hr : 0 < r)
    (hcoord : ∀ s ∈ T, |s.1| + |s.2| ≤ M)
    (hgen : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      16 * M * r < |cross2 (psub b a) (psub c a)|)
    (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (p : ℝ × ℝ) :
    (T.filter fun s => |dot2 u (psub s p)| ≤ 2 * r).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at ha hb hc
  have h1 : |dot2 u (psub b a)| ≤ 4 * r := by
    have hdiff : dot2 u (psub b a) = dot2 u (psub b p) - dot2 u (psub a p) := by
      simp only [dot2, psub]; ring
    rw [hdiff]
    have htri := abs_sub (dot2 u (psub b p)) (dot2 u (psub a p))
    linarith [hb.2, ha.2]
  have h2 : |dot2 u (psub c a)| ≤ 4 * r := by
    have hdiff : dot2 u (psub c a) = dot2 u (psub c p) - dot2 u (psub a p) := by
      simp only [dot2, psub]; ring
    rw [hdiff]
    have htri := abs_sub (dot2 u (psub c p)) (dot2 u (psub a p))
    linarith [hc.2, ha.2]
  have hu1 : |u.1| ≤ 1 := abs_le.mpr
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.2] : u.1 ^ 2 ≤ 1 ^ 2) (by norm_num))
  have hu2 : |u.2| ≤ 1 := abs_le.mpr
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.1] : u.2 ^ 2 ≤ 1 ^ 2) (by norm_num))
  have hb_bd : |u.1 * (psub b a).2 - u.2 * (psub b a).1| ≤ 2 * M := by
    have hsum : |(psub b a).1| + |(psub b a).2| ≤ 2 * M := by
      have hm1 := hcoord a ha.1; have hm2 := hcoord b hb.1
      have h1a := abs_sub b.1 a.1; have h2a := abs_sub b.2 a.2
      simp only [psub]; linarith
    calc |u.1 * (psub b a).2 - u.2 * (psub b a).1|
        ≤ |u.1 * (psub b a).2| + |u.2 * (psub b a).1| := abs_sub _ _
      _ = |u.1| * |(psub b a).2| + |u.2| * |(psub b a).1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |(psub b a).2| + 1 * |(psub b a).1| :=
          add_le_add (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _))
      _ ≤ 2 * M := by linarith
  have hc_bd : |u.1 * (psub c a).2 - u.2 * (psub c a).1| ≤ 2 * M := by
    have hsum : |(psub c a).1| + |(psub c a).2| ≤ 2 * M := by
      have hm1 := hcoord a ha.1; have hm2 := hcoord c hc.1
      have h1a := abs_sub c.1 a.1; have h2a := abs_sub c.2 a.2
      simp only [psub]; linarith
    calc |u.1 * (psub c a).2 - u.2 * (psub c a).1|
        ≤ |u.1 * (psub c a).2| + |u.2 * (psub c a).1| := abs_sub _ _
      _ = |u.1| * |(psub c a).2| + |u.2| * |(psub c a).1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |(psub c a).2| + 1 * |(psub c a).1| :=
          add_le_add (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _))
      _ ≤ 2 * M := by linarith
  have hid : cross2 (psub b a) (psub c a) =
      dot2 u (psub b a) * (u.1 * (psub c a).2 - u.2 * (psub c a).1) -
      dot2 u (psub c a) * (u.1 * (psub b a).2 - u.2 * (psub b a).1) := by
    have : (u.1 ^ 2 + u.2 ^ 2) * cross2 (psub b a) (psub c a) =
        dot2 u (psub b a) * (u.1 * (psub c a).2 - u.2 * (psub c a).1) -
        dot2 u (psub c a) * (u.1 * (psub b a).2 - u.2 * (psub b a).1) := by
      simp only [cross2, dot2, psub]; ring
    rw [hu, one_mul] at this; exact this
  have hle_cross : |cross2 (psub b a) (psub c a)| ≤ 16 * M * r := by
    calc |cross2 (psub b a) (psub c a)|
        ≤ |dot2 u (psub b a) * (u.1 * (psub c a).2 - u.2 * (psub c a).1)| +
          |dot2 u (psub c a) * (u.1 * (psub b a).2 - u.2 * (psub b a).1)| := by
          rw [hid]; exact abs_sub _ _
      _ = |dot2 u (psub b a)| * |u.1 * (psub c a).2 - u.2 * (psub c a).1| +
          |dot2 u (psub c a)| * |u.1 * (psub b a).2 - u.2 * (psub b a).1| := by
          rw [abs_mul, abs_mul]
      _ ≤ (4 * r) * (2 * M) + (4 * r) * (2 * M) :=
          add_le_add (mul_le_mul h1 hc_bd (abs_nonneg _) (by positivity))
            (mul_le_mul h2 hb_bd (abs_nonneg _) (by positivity))
      _ = 16 * M * r := by ring
  linarith [hgen a ha.1 b hb.1 c hc.1 hab hac hbc]

private lemma rMass_le_eta_plus_count (T : Finset (ℝ × ℝ)) (M r η : ℝ)
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    rMass T M r η E ≤ η + ((1 - η) / (T.card : ℝ)) *
      ((T.filter fun s => (E ∩ box2 s r).Nonempty).card : ℝ) := by
  have hi0 : Integrable ((E ∩ box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)))
      (volume : Measure (ℝ × ℝ)) :=
    (integrableOn_const (ne_top_of_le_ne_top (volume_box2_ne_top (0, 0) M)
      (measure_mono Set.inter_subset_right))).integrable_indicator
      (hE.inter (measurableSet_box2 (0, 0) M))
  have his : ∀ s ∈ T, Integrable
      ((E ∩ box2 s r).indicator (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))))
      (volume : Measure (ℝ × ℝ)) := fun s _ =>
    (integrableOn_const (ne_top_of_le_ne_top (volume_box2_ne_top s r)
      (measure_mono Set.inter_subset_right))).integrable_indicator
      (hE.inter (measurableSet_box2 s r))
  have heq : E.indicator (rho T M r η) = fun z =>
      (E ∩ box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)) z +
      ∑ s ∈ T, (E ∩ box2 s r).indicator (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z := by
    ext z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      have hKeq : (box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)) z =
          (E ∩ box2 (0, 0) M).indicator (fun _ => η / (4 * M ^ 2)) z := by
        by_cases hzK : z ∈ box2 (0, 0) M
        · have h1 : z ∈ E ∩ box2 (0, 0) M := ⟨hz, hzK⟩
          rw [Set.indicator_of_mem hzK, Set.indicator_of_mem h1]
        · have h2 : z ∉ E ∩ box2 (0, 0) M := fun h => hzK h.2
          rw [Set.indicator_of_notMem hzK, Set.indicator_of_notMem h2]
      have hTeq : ∑ s ∈ T, (box2 s r).indicator
            (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z =
          ∑ s ∈ T, (E ∩ box2 s r).indicator
            (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hzs : z ∈ box2 s r
        · have h1 : z ∈ E ∩ box2 s r := ⟨hz, hzs⟩
          rw [Set.indicator_of_mem hzs, Set.indicator_of_mem h1]
        · have h2 : z ∉ E ∩ box2 s r := fun h => hzs h.2
          rw [Set.indicator_of_notMem hzs, Set.indicator_of_notMem h2]
      unfold rho
      exact congrArg₂ (· + ·) hKeq hTeq
    · have hnz : z ∉ E := hz
      have hne0 : z ∉ E ∩ box2 (0, 0) M := fun h => hnz h.1
      have hsum0 : ∑ s ∈ T, (E ∩ box2 s r).indicator
          (fun _ => (1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) z = 0 :=
        Finset.sum_eq_zero fun s _ =>
          Set.indicator_of_notMem (fun (h : z ∈ E ∩ box2 s r) => hnz h.1) _
      rw [Set.indicator_of_notMem hnz, Set.indicator_of_notMem hne0, zero_add, hsum0]
  have hsum_int := integrable_finset_sum' T _ his
  unfold rMass
  rw [heq, integral_add hi0 hsum_int,
    integral_indicator_const _ (hE.inter (measurableSet_box2 (0, 0) M)),
    integral_finset_sum' T _ his]
  simp_rw [integral_indicator_const _ (hE.inter (measurableSet_box2 _ r)), smul_eq_mul]
  have hvolK : (volume : Measure (ℝ × ℝ)).real (E ∩ box2 (0, 0) M) ≤ 4 * M ^ 2 := by
    rw [← volume_box2 (0, 0) M hM]
    exact measureReal_mono Set.inter_subset_right (volume_box2_ne_top (0, 0) M)
  have hterm1 : (volume : Measure (ℝ × ℝ)).real (E ∩ box2 (0, 0) M) * (η / (4 * M ^ 2)) ≤ η := by
    calc (volume : Measure (ℝ × ℝ)).real (E ∩ box2 (0, 0) M) * (η / (4 * M ^ 2))
        ≤ (4 * M ^ 2) * (η / (4 * M ^ 2)) := mul_le_mul_of_nonneg_right hvolK (by positivity)
      _ = η := by field_simp [hM.ne']
  have hsum_le : ∑ s ∈ T, (volume : Measure (ℝ × ℝ)).real (E ∩ box2 s r) *
      ((1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) ≤
      ((1 - η) / (T.card : ℝ)) *
        ((T.filter fun s => (E ∩ box2 s r).Nonempty).card : ℝ) := by
    have heach : ∀ s ∈ T, (volume : Measure (ℝ × ℝ)).real (E ∩ box2 s r) *
        ((1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) ≤
        if (E ∩ box2 s r).Nonempty then (1 - η) / (T.card : ℝ) else 0 := by
      intro s _
      split_ifs with hne
      · have hvol_s : (volume : Measure (ℝ × ℝ)).real (E ∩ box2 s r) ≤ 4 * r ^ 2 := by
          rw [← volume_box2 s r hr]
          exact measureReal_mono Set.inter_subset_right (volume_box2_ne_top s r)
        have hc : (1 - η) / ((T.card : ℝ) * (4 * r ^ 2)) ≥ 0 :=
          div_nonneg (sub_nonneg.mpr hη1) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        calc (volume : Measure (ℝ × ℝ)).real (E ∩ box2 s r) *
              ((1 - η) / ((T.card : ℝ) * (4 * r ^ 2)))
            ≤ (4 * r ^ 2) * ((1 - η) / ((T.card : ℝ) * (4 * r ^ 2))) :=
              mul_le_mul_of_nonneg_right hvol_s hc
          _ = (1 - η) / (T.card : ℝ) := by
              have hnc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
              field_simp [hnc, hr.ne']
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.real, measure_empty,
          ENNReal.toReal_zero, zero_mul]
    calc ∑ s ∈ T, (volume : Measure (ℝ × ℝ)).real (E ∩ box2 s r) *
          ((1 - η) / ((T.card : ℝ) * (4 * r ^ 2)))
        ≤ ∑ s ∈ T, if (E ∩ box2 s r).Nonempty then (1 - η) / (T.card : ℝ) else 0 :=
          Finset.sum_le_sum heach
      _ = ((T.filter fun s => (E ∩ box2 s r).Nonempty).card : ℝ) *
          ((1 - η) / (T.card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((1 - η) / (T.card : ℝ)) *
          ((T.filter fun s => (E ∩ box2 s r).Nonempty).card : ℝ) := by ring
  linarith

private lemma sector_card_lower_bound {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hn : 0 < T.card) (hM : 0 < M) (hr : 0 < r) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hcoord : ∀ s ∈ T, |s.1| + |s.2| ≤ M)
    (hgen : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      16 * M * r < |cross2 (psub b a) (psub c a)|)
    (u₁ u₂ : ℝ × ℝ) (hu1 : u₁.1 ^ 2 + u₁.2 ^ 2 = 1) (hu2 : u₂.1 ^ 2 + u₂.2 ^ 2 = 1)
    (p : ℝ × ℝ)
    (hmass : rMass T M r η {z | dot2 u₁ (psub z p) < 0 ∧ dot2 u₂ (psub z p) < 0} = 1 / 6) :
    (1 / 6 - η) * (T.card : ℝ) ≤
      ((T.filter fun s => dot2 u₁ (psub s p) < 0 ∧ dot2 u₂ (psub s p) < 0).card : ℝ) + 4 := by
  let E : Set (ℝ × ℝ) := {z | dot2 u₁ (psub z p) < 0 ∧ dot2 u₂ (psub z p) < 0}
  have hEo : IsOpen E := by
    have h1 : IsOpen {z : ℝ × ℝ | dot2 u₁ (psub z p) < 0} := by
      have heq : {z : ℝ × ℝ | dot2 u₁ (psub z p) < 0} = {z | dot2 u₁ z - dot2 u₁ p < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot2, psub]; constructor <;> intro h <;> linarith
      rw [heq]; exact isOpen_dot_lt u₁ (dot2 u₁ p)
    have h2 : IsOpen {z : ℝ × ℝ | dot2 u₂ (psub z p) < 0} := by
      have heq : {z : ℝ × ℝ | dot2 u₂ (psub z p) < 0} = {z | dot2 u₂ z - dot2 u₂ p < 0} := by
        ext z; simp only [Set.mem_ofPred_eq, dot2, psub]; constructor <;> intro h <;> linarith
      rw [heq]; exact isOpen_dot_lt u₂ (dot2 u₂ p)
    exact h1.inter h2
  have hbound := rMass_le_eta_plus_count T M r η hn hM hr hη0 hη1.le hEo.measurableSet
  rw [hmass] at hbound
  let Fhit := T.filter fun s => (E ∩ box2 s r).Nonempty
  let Fin_E := T.filter fun s => dot2 u₁ (psub s p) < 0 ∧ dot2 u₂ (psub s p) < 0
  let F_strip1 := T.filter fun s => |dot2 u₁ (psub s p)| ≤ 2 * r
  let F_strip2 := T.filter fun s => |dot2 u₂ (psub s p)| ≤ 2 * r
  have hsub_hit : Fhit ⊆ Fin_E ∪ (F_strip1 ∪ F_strip2) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rcases hs with ⟨hsT, ⟨z, hzE, hzs⟩⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases hsE : dot2 u₁ (psub s p) < 0 ∧ dot2 u₂ (psub s p) < 0
    · exact Or.inl ⟨hsT, hsE⟩
    · right
      have hdiff_le : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → |dot2 u (psub s z)| ≤ 2 * r := by
        intro u hu
        have hu1' : |u.1| ≤ 1 := abs_le.mpr
          (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.2] : u.1 ^ 2 ≤ 1 ^ 2) (by norm_num))
        have hu2' : |u.2| ≤ 1 := abs_le.mpr
          (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.1] : u.2 ^ 2 ≤ 1 ^ 2) (by norm_num))
        simp only [box2, Set.mem_prod, Set.mem_Icc] at hzs
        have h1z : |s.1 - z.1| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2z : |s.2 - z.2| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |dot2 u (psub s z)|
            ≤ |u.1 * (s.1 - z.1)| + |u.2 * (s.2 - z.2)| := abs_add_le _ _
          _ = |u.1| * |s.1 - z.1| + |u.2| * |s.2 - z.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * r + 1 * r := add_le_add (mul_le_mul hu1' h1z (abs_nonneg _) zero_le_one)
              (mul_le_mul hu2' h2z (abs_nonneg _) zero_le_one)
          _ = 2 * r := by ring
      by_cases hs1 : dot2 u₁ (psub s p) < 0
      · right
        have hs2 : 0 ≤ dot2 u₂ (psub s p) := not_lt.mp fun hlt => hsE ⟨hs1, hlt⟩
        have hsub2 : dot2 u₂ (psub s z) = dot2 u₂ (psub s p) - dot2 u₂ (psub z p) := by
          simp only [dot2, psub]; ring
        have hd2 := hdiff_le u₂ hu2
        have h_abs : |dot2 u₂ (psub s p)| = dot2 u₂ (psub s p) := abs_of_nonneg hs2
        have h_le2 := (abs_le.mp hd2).2
        refine ⟨hsT, ?_⟩
        linarith [hzE.2]
      · left
        have hs1' : 0 ≤ dot2 u₁ (psub s p) := not_lt.mp hs1
        have hsub1 : dot2 u₁ (psub s z) = dot2 u₁ (psub s p) - dot2 u₁ (psub z p) := by
          simp only [dot2, psub]; ring
        have hd1 := hdiff_le u₁ hu1
        have h_abs : |dot2 u₁ (psub s p)| = dot2 u₁ (psub s p) := abs_of_nonneg hs1'
        have h_le1 := (abs_le.mp hd1).2
        refine ⟨hsT, ?_⟩
        linarith [hzE.1]
  have hc1 := strip_lemma hM hr hcoord hgen u₁ hu1 p
  have hc2 := strip_lemma hM hr hcoord hgen u₂ hu2 p
  have hc1' : F_strip1.card ≤ 2 := hc1
  have hc2' : F_strip2.card ≤ 2 := hc2
  have hcard_le : Fhit.card ≤ Fin_E.card + 4 := by
    calc Fhit.card
        ≤ (Fin_E ∪ (F_strip1 ∪ F_strip2)).card := Finset.card_le_card hsub_hit
      _ ≤ Fin_E.card + (F_strip1 ∪ F_strip2).card := Finset.card_union_le _ _
      _ ≤ Fin_E.card + (F_strip1.card + F_strip2.card) := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ Fin_E.card + 4 := by omega
  have hfrac : (1 / 6 - η) * (T.card : ℝ) ≤ (Fhit.card : ℝ) := by
    have hnc : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hn
    have hm : 1 / 6 - η ≤ ((1 - η) / (T.card : ℝ)) * (Fhit.card : ℝ) := by
      dsimp only [Fhit]; linarith [hbound]
    have hm2 : (1 / 6 - η) * (T.card : ℝ) ≤ (1 - η) * (Fhit.card : ℝ) := by
      calc (1 / 6 - η) * (T.card : ℝ)
          ≤ (((1 - η) / (T.card : ℝ)) * (Fhit.card : ℝ)) * (T.card : ℝ) :=
            mul_le_mul_of_nonneg_right hm hnc.le
        _ = (1 - η) * (Fhit.card : ℝ) := by field_simp [hnc.ne']
    have hF_le : (1 - η) * (Fhit.card : ℝ) ≤ (Fhit.card : ℝ) := by
      have hFn : (0 : ℝ) ≤ (Fhit.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans hm2 hF_le
  have hcast : (Fhit.card : ℝ) ≤ (Fin_E.card : ℝ) + 4 := by exact_mod_cast hcard_le
  linarith

private def inCone (u₁ u₂ p z : ℝ × ℝ) : Prop :=
  0 < cross2 u₁ (psub z p) ∧ 0 < cross2 (psub z p) u₂

private lemma inCone_cramer {u₁ u₂ p z : ℝ × ℝ} (hd : 0 < cross2 u₁ u₂)
    (hz : inCone u₁ u₂ p z) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      psub z p = (a * u₁.1 + b * u₂.1, a * u₁.2 + b * u₂.2) := by
  let d := cross2 u₁ u₂
  have hd' : d ≠ 0 := hd.ne'
  refine ⟨cross2 (psub z p) u₂ / d, cross2 u₁ (psub z p) / d,
    div_pos hz.2 hd, div_pos hz.1 hd, ?_⟩
  ext
  · dsimp only [psub]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']
    dsimp only [d, cross2]; ring
  · dsimp only [psub]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']
    dsimp only [d, cross2]; ring

private lemma cone_union_subset {u₁ u₂ u₃ p z : ℝ × ℝ}
    (h12 : 0 < cross2 u₁ u₂) (h23 : 0 < cross2 u₂ u₃) (h13 : 0 < cross2 u₁ u₃)
    (hz : inCone u₁ u₂ p z ∨ inCone u₂ u₃ p z) :
    inCone u₁ u₃ p z := by
  rcases hz with hA | hB
  · obtain ⟨a, b, ha, hb, heq⟩ := inCone_cramer h12 hA
    refine ⟨?_, ?_⟩
    · dsimp only [cross2] at *; rw [heq]; nlinarith [mul_pos hb h13]
    · dsimp only [cross2] at *; rw [heq]; nlinarith [mul_pos ha h13, mul_pos hb h23]
  · obtain ⟨a, b, ha, hb, heq⟩ := inCone_cramer h23 hB
    refine ⟨?_, ?_⟩
    · dsimp only [cross2] at *; rw [heq]; nlinarith [mul_pos ha h12, mul_pos hb h13]
    · dsimp only [cross2] at *; rw [heq]; nlinarith [mul_pos ha h23]

private lemma alt_cone_covers {u₀ u₁ u₂ p x y z : ℝ × ℝ}
    (h01 : 0 < cross2 u₀ u₁) (h12 : 0 < cross2 u₁ u₂) (h02 : 0 < cross2 u₀ u₂)
    (hx : inCone u₀ u₁ p x)
    (hy : inCone u₂ (-u₀.1, -u₀.2) p y)
    (hz : inCone (-u₁.1, -u₁.2) (-u₂.1, -u₂.2) p z) :
    ofPair p ∈ convexHull ℝ ({ofPair x, ofPair y, ofPair z} : Set (Fin 2 → ℝ)) := by
  have h2n0 : 0 < cross2 u₂ (-u₀.1, -u₀.2) := by dsimp only [cross2] at h02 ⊢; linarith
  have hn12 : 0 < cross2 (-u₁.1, -u₁.2) (-u₂.1, -u₂.2) := by dsimp only [cross2] at h12 ⊢; linarith
  obtain ⟨a, b, ha, hb, hx_eq⟩ := inCone_cramer h01 hx
  obtain ⟨c, d, hc, hd, hy_eq⟩ := inCone_cramer h2n0 hy
  obtain ⟨e, f, he, hf, hz_eq⟩ := inCone_cramer hn12 hz
  refine tri_covers_point ?_ ?_ ?_
  · rw [hx_eq, hy_eq]; simp only [cross2] at *
    nlinarith [mul_pos ha (mul_pos hc h02), mul_pos hb (mul_pos hc h12),
      mul_pos hb (mul_pos hd h01)]
  · rw [hy_eq, hz_eq]; simp only [cross2] at *
    nlinarith [mul_pos hc (mul_pos he h12), mul_pos hd (mul_pos he h01),
      mul_pos hd (mul_pos hf h02)]
  · rw [hz_eq, hx_eq]; simp only [cross2] at *
    nlinarith [mul_pos he (mul_pos ha h01), mul_pos hf (mul_pos ha h02),
      mul_pos hf (mul_pos hb h12)]

private lemma opp_cone_covers {u₀ u₁ p x y z : ℝ × ℝ}
    (h01 : 0 < cross2 u₀ u₁)
    (hx : inCone u₀ u₁ p x)
    (hy : inCone (-u₀.1, -u₀.2) (-u₁.1, -u₁.2) p y)
    (hz : (0 ≤ cross2 (psub x p) (psub y p) → inCone (-u₁.1, -u₁.2) u₀ p z) ∧
          (cross2 (psub x p) (psub y p) < 0 → inCone u₁ (-u₀.1, -u₀.2) p z)) :
    ofPair p ∈ convexHull ℝ ({ofPair x, ofPair y, ofPair z} : Set (Fin 2 → ℝ)) := by
  have hn01 : 0 < cross2 (-u₀.1, -u₀.2) (-u₁.1, -u₁.2) := by dsimp only [cross2] at h01 ⊢; linarith
  obtain ⟨a, b, ha, hb, hx_eq⟩ := inCone_cramer h01 hx
  obtain ⟨c, d, hc, hd, hy_eq⟩ := inCone_cramer hn01 hy
  rcases lt_trichotomy (cross2 (psub x p) (psub y p)) 0 with hneg | heq0 | hpos
  · have hz_c := hz.2 hneg
    have h1n0 : 0 < cross2 u₁ (-u₀.1, -u₀.2) := by dsimp only [cross2] at h01 ⊢; linarith
    obtain ⟨s, t, hs, ht, hz_eq⟩ := inCone_cramer h1n0 hz_c
    have hyx : 0 < cross2 (psub y p) (psub x p) := by
      dsimp only [cross2] at hneg ⊢; linarith
    have heq' : ofPair p ∈ convexHull ℝ ({ofPair y, ofPair x, ofPair z} : Set (Fin 2 → ℝ)) := by
      refine tri_covers_point hyx ?_ ?_
      · rw [hx_eq, hz_eq]; simp only [cross2] at *
        nlinarith [mul_pos ha (mul_pos hs h01), mul_pos hb (mul_pos ht h01)]
      · rw [hz_eq, hy_eq]; simp only [cross2] at *
        nlinarith [mul_pos hs (mul_pos hc h01), mul_pos ht (mul_pos hd h01)]
    have hset : ({ofPair y, ofPair x, ofPair z} : Set (Fin 2 → ℝ)) =
        {ofPair x, ofPair y, ofPair z} := by
      ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [← hset]
  · have hcross0 : cross2 (psub x p) (psub y p) = 0 := heq0
    rw [hx_eq, hy_eq] at hcross0
    have hrel : b * c = a * d := by
      have : (b * c - a * d) * cross2 u₀ u₁ = 0 := by
        dsimp only [cross2] at hcross0 ⊢; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h01.ne')
    have hcd : 0 < c + a := by linarith
    have hbcad : b * c - a * d = 0 := sub_eq_zero.mpr hrel
    refine seg_covers_point (c / (c + a)) (a / (c + a)) (div_nonneg hc.le hcd.le)
      (div_nonneg ha.le hcd.le) (by rw [← add_div, div_self hcd.ne']) ?_ ?_
    · have hpx : x.1 - p.1 = a * u₀.1 + b * u₁.1 := congrArg Prod.fst hx_eq
      have hpy : y.1 - p.1 = c * (-u₀.1) + d * (-u₁.1) := congrArg Prod.fst hy_eq
      field_simp [hcd.ne']
      linear_combination c * hpx + a * hpy + u₁.1 * hbcad
    · have hpx : x.2 - p.2 = a * u₀.2 + b * u₁.2 := congrArg Prod.snd hx_eq
      have hpy : y.2 - p.2 = c * (-u₀.2) + d * (-u₁.2) := congrArg Prod.snd hy_eq
      field_simp [hcd.ne']
      linear_combination c * hpx + a * hpy + u₁.2 * hbcad
  · have hz_c := hz.1 hpos.le
    have hn10 : 0 < cross2 (-u₁.1, -u₁.2) u₀ := by dsimp only [cross2] at h01 ⊢; linarith
    obtain ⟨s, t, hs, ht, hz_eq⟩ := inCone_cramer hn10 hz_c
    refine tri_covers_point hpos ?_ ?_
    · rw [hy_eq, hz_eq]; simp only [cross2] at *
      nlinarith [mul_pos hc (mul_pos hs h01), mul_pos hd (mul_pos ht h01)]
    · rw [hz_eq, hx_eq]; simp only [cross2] at *
      nlinarith [mul_pos hs (mul_pos ha h01), mul_pos ht (mul_pos hb h01)]

private lemma exists_genpos_six_sectors {T : Finset (ℝ × ℝ)} (hn_pos : 0 < T.card)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hgen : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      cross2 (psub b a) (psub c a) ≠ 0) :
    ∃ M r : ℝ, 1 ≤ M ∧ 0 < r ∧ (∀ s ∈ T, |s.1| + |s.2| ≤ M) ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        16 * M * r < |cross2 (psub b a) (psub c a)|) ∧
      ∃ p : ℝ × ℝ, ∃ θ α₁ α₂ : ℝ,
        0 < α₁ ∧ α₁ < α₂ ∧ α₂ < Real.pi ∧
        rMass T M r η {z | 0 < dot2 (unorm θ) (psub z p) ∧
          dot2 (unorm (θ + α₁)) (psub z p) < 0} = 1 / 6 ∧
        rMass T M r η {z | 0 < dot2 (unorm (θ + α₁)) (psub z p) ∧
          dot2 (unorm (θ + α₂)) (psub z p) < 0} = 1 / 6 ∧
        rMass T M r η {z | 0 < dot2 (unorm (θ + α₂)) (psub z p) ∧
          0 < dot2 (unorm θ) (psub z p)} = 1 / 6 ∧
        rMass T M r η {z | dot2 (unorm θ) (psub z p) < 0 ∧
          0 < dot2 (unorm (θ + α₁)) (psub z p)} = 1 / 6 ∧
        rMass T M r η {z | dot2 (unorm (θ + α₁)) (psub z p) < 0 ∧
          0 < dot2 (unorm (θ + α₂)) (psub z p)} = 1 / 6 ∧
        rMass T M r η {z | dot2 (unorm (θ + α₂)) (psub z p) < 0 ∧
          dot2 (unorm θ) (psub z p) < 0} = 1 / 6 := by
  let M₀ : ℝ := 1 + ∑ s ∈ T, (|s.1| + |s.2|)
  have hM₀ : 1 ≤ M₀ := by
    have hnn : 0 ≤ ∑ s ∈ T, (|s.1| + |s.2|) :=
      Finset.sum_nonneg fun s _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hcoord0 : ∀ s ∈ T, |s.1| + |s.2| ≤ M₀ := fun s hs => by
    have hsingle : |s.1| + |s.2| ≤ ∑ t ∈ T, (|t.1| + |t.2|) :=
      Finset.single_le_sum (f := fun t : ℝ × ℝ => |t.1| + |t.2|)
        (fun t _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hs
    linarith
  let triples := T ×ˢ (T ×ˢ T)
  let factor : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x =>
    if x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 then
      min 1 |cross2 (psub x.2.1 x.1) (psub x.2.2 x.1)|
    else 1
  have hfac_pos : ∀ x ∈ triples, 0 < factor x := fun x hx => by
    dsimp only [factor]; split_ifs with h
    · exact lt_min zero_lt_one (abs_pos.mpr (hgen x.1 (Finset.mem_product.mp hx).1
        x.2.1 (Finset.mem_product.mp (Finset.mem_product.mp hx).2).1
        x.2.2 (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2 h.1 h.2.1 h.2.2))
    · exact zero_lt_one
  have hfac_le1 : ∀ x ∈ triples, factor x ≤ 1 := fun x _ => by
    dsimp only [factor]; split_ifs
    · exact min_le_left _ _
    · exact le_refl 1
  let A_min : ℝ := ∏ x ∈ triples, factor x
  have hAmin_pos : 0 < A_min := Finset.prod_pos hfac_pos
  have hAmin1 : A_min ≤ 1 :=
    finset_prod_le_one triples factor (fun x hx => (hfac_pos x hx).le) hfac_le1
  have hAmin_le : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      A_min ≤ |cross2 (psub b a) (psub c a)| := by
    intro a ha b hb c hc hab hac hbc
    let x0 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (a, b, c)
    have hx0 : x0 ∈ triples := Finset.mk_mem_product ha (Finset.mk_mem_product hb hc)
    have hprod_le : A_min ≤ factor x0 := by
      dsimp only [A_min]
      rw [← Finset.mul_prod_erase triples factor hx0]
      have hrem_le : ∏ y ∈ triples.erase x0, factor y ≤ 1 :=
        finset_prod_le_one (triples.erase x0) factor
          (fun y hy => (hfac_pos y (Finset.mem_of_mem_erase hy)).le)
          (fun y hy => hfac_le1 y (Finset.mem_of_mem_erase hy))
      calc factor x0 * ∏ y ∈ triples.erase x0, factor y
          ≤ factor x0 * 1 := mul_le_mul_of_nonneg_left hrem_le (hfac_pos x0 hx0).le
        _ = factor x0 := mul_one _
    have hfx0 : factor x0 ≤ |cross2 (psub b a) (psub c a)| := by
      dsimp only [factor, x0]
      split_ifs with h
      · exact min_le_right _ _
      · exact absurd ⟨hab, hac, hbc⟩ h
    exact le_trans hprod_le hfx0
  let r : ℝ := A_min / (32 * M₀)
  have hr_pos : 0 < r := div_pos hAmin_pos (by linarith)
  have hr_le : r ≤ 1 / 32 := by
    dsimp only [r]
    calc A_min / (32 * M₀) ≤ 1 / (32 * M₀) := div_le_div_of_nonneg_right hAmin1 (by linarith)
      _ ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let M : ℝ := M₀ + 2 * r
  have hM1 : 1 ≤ M := by linarith
  have hcoordM : ∀ s ∈ T, |s.1| + |s.2| ≤ M := fun s hs => by linarith [hcoord0 s hs]
  have hsub_all : ∀ s ∈ T, box2 s r ⊆ box2 (0, 0) M := fun s hs z hz => by
    simp only [box2, Set.mem_prod, Set.mem_Icc, zero_sub, zero_add] at hz ⊢
    have hsM := hcoord0 s hs
    have hs1 : |s.1| ≤ M₀ := by linarith [abs_nonneg s.2]
    have hs2 : |s.2| ≤ M₀ := by linarith [abs_nonneg s.1]
    have ha1 := abs_le.mp hs1
    have ha2 := abs_le.mp hs2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hgen_strip : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      16 * M * r < |cross2 (psub b a) (psub c a)| := by
    intro a ha b hb c hc hab hac hbc
    have hM_lt : M < 2 * M₀ := by dsimp only [M]; linarith
    have hmul_lt : 16 * M * r < 32 * M₀ * r := by nlinarith [hr_pos]
    have h32 : 32 * M₀ * r = A_min := by dsimp only [r]; field_simp [(by linarith : M₀ ≠ 0)]
    linarith [h32, hAmin_le a ha b hb c hc hab hac hbc]
  exact ⟨M, r, hM1, hr_pos, hcoordM, hgen_strip,
    exists_six_sectors T M r η hn_pos hM1 hr_pos hη_pos hη_lt1 hsub_all⟩

private lemma inCone_disj_left {a b c d p : ℝ × ℝ}
    (hab : 0 < cross2 a b) (hac : 0 < cross2 a c) (hbc : 0 < cross2 b c) (s : ℝ × ℝ) :
    ¬(inCone a b p s ∧ inCone c d p s) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, hu, hv, heq⟩ := inCone_cramer hab h1
  have hc0 : 0 < cross2 c (psub s p) := h2.1
  have heqc : cross2 c (psub s p) = -(u * cross2 a c + v * cross2 b c) := by
    rw [heq]; simp only [cross2]; ring
  linarith only [hc0, heqc, mul_pos hu hac, mul_pos hv hbc]

private lemma inCone_disj_right {a b c d p : ℝ × ℝ}
    (hab : 0 < cross2 a b) (had : cross2 a d < 0) (hbd : cross2 b d < 0) (s : ℝ × ℝ) :
    ¬(inCone a b p s ∧ inCone c d p s) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, hu, hv, heq⟩ := inCone_cramer hab h1
  have hd0 : cross2 d (psub s p) < 0 := by
    simp only [inCone, cross2] at h2 ⊢; ring_nf at h2 ⊢; linarith only [h2.2]
  have heqd : cross2 d (psub s p) = -(u * cross2 a d + v * cross2 b d) := by
    rw [heq]; simp only [cross2]; ring
  linarith only [hd0, heqd, mul_pos hu (neg_pos.mpr had), mul_pos hv (neg_pos.mpr hbd)]

private lemma genpos_alt_card {T : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    (filt : Finset (Finset (Fin 2 → ℝ)))
    (hfilt_eq : filt = ((T.image ofPair).powersetCard 3).filter
      fun U : Finset (Fin 2 → ℝ) => ofPair p ∈ convexHull ℝ (U : Set (Fin 2 → ℝ)))
    (A B C : Finset (ℝ × ℝ)) (hAT : A ⊆ T) (hBT : B ⊆ T) (hCT : C ⊆ T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      ofPair p ∈ convexHull ℝ ({ofPair a, ofPair b, ofPair c} : Set (Fin 2 → ℝ))) :
    ∃ F : Finset (Finset (Fin 2 → ℝ)), F ⊆ filt ∧ F.card = A.card * B.card * C.card ∧
      ∀ U ∈ F, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, U = {ofPair a, ofPair b, ofPair c} := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → Finset (Fin 2 → ℝ) :=
    fun abc => {ofPair abc.1, ofPair abc.2.1, ofPair abc.2.2}
  let F := (A ×ˢ (B ×ˢ C)).image f
  refine ⟨F, ?_, ?_, ?_⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨⟨a, b, c⟩, habc, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at habc
    rcases habc with ⟨ha, hb, hc⟩
    have h12 : ofPair a ≠ ofPair b := fun h =>
      Finset.disjoint_left.mp hAB ha (ofPair_injective h ▸ hb)
    have h13 : ofPair a ≠ ofPair c := fun h =>
      Finset.disjoint_left.mp hAC ha (ofPair_injective h ▸ hc)
    have h23 : ofPair b ≠ ofPair c := fun h =>
      Finset.disjoint_left.mp hBC hb (ofPair_injective h ▸ hc)
    rw [hfilt_eq, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_image_of_mem _ (hAT ha)
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact Finset.mem_image_of_mem _ (hBT hb)
        · rw [Finset.mem_singleton.mp hz3]
          exact Finset.mem_image_of_mem _ (hCT hc)
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    · simpa [f, Finset.coe_insert, Finset.coe_singleton] using hcov a ha b hb c hc
  · rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product, mul_assoc]
    · rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at h1 h2
      have ha' : a' = a := by
        have hm : ofPair a' ∈ f (a, b, c) := heq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with hm1 | hm2
        · exact ofPair_injective hm1
        · rcases Finset.mem_insert.mp hm2 with hm2' | hm3
          · exfalso; exact Finset.disjoint_left.mp hAB h2.1 (ofPair_injective hm2' ▸ h1.2.1)
          · exfalso; exact Finset.disjoint_left.mp hAC h2.1
              (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ h1.2.2)
      have hb' : b' = b := by
        have hm : ofPair b' ∈ f (a, b, c) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hm with hm1 | hm2
        · exfalso; exact Finset.disjoint_left.mp hAB h1.1 (ofPair_injective hm1 ▸ h2.2.1)
        · rcases Finset.mem_insert.mp hm2 with hm2' | hm3
          · exact ofPair_injective hm2'
          · exfalso; exact Finset.disjoint_left.mp hBC h2.2.1
              (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ h1.2.2)
      have hc' : c' = c := by
        have hm : ofPair c' ∈ f (a, b, c) := heq ▸ Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hm with hm1 | hm2
        · exfalso; exact Finset.disjoint_left.mp hAC h1.1 (ofPair_injective hm1 ▸ h2.2.2)
        · rcases Finset.mem_insert.mp hm2 with hm2' | hm3
          · exfalso; exact Finset.disjoint_left.mp hBC h1.2.1 (ofPair_injective hm2' ▸ h2.2.2)
          · exact ofPair_injective (Finset.mem_singleton.mp hm3)
      subst ha' hb' hc'; rfl
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨⟨a, b, c⟩, habc, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at habc
    exact ⟨a, habc.1, b, habc.2.1, c, habc.2.2, rfl⟩

private lemma genpos_opp_card {T : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
    (filt : Finset (Finset (Fin 2 → ℝ)))
    (hfilt_eq : filt = ((T.image ofPair).powersetCard 3).filter
      fun U : Finset (Fin 2 → ℝ) => ofPair p ∈ convexHull ℝ (U : Set (Fin 2 → ℝ)))
    (A B P Q : Finset (ℝ × ℝ)) (hAT : A ⊆ T) (hBT : B ⊆ T) (hPT : P ⊆ T) (hQT : Q ⊆ T)
    (hAB : Disjoint A B) (hAP : Disjoint A P) (hAQ : Disjoint A Q)
    (hBP : Disjoint B P) (hBQ : Disjoint B Q)
    (hcovP : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ P, 0 ≤ cross2 (psub a p) (psub b p) →
      ofPair p ∈ convexHull ℝ ({ofPair a, ofPair b, ofPair c} : Set (Fin 2 → ℝ)))
    (hcovQ : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ Q, cross2 (psub a p) (psub b p) < 0 →
      ofPair p ∈ convexHull ℝ ({ofPair a, ofPair b, ofPair c} : Set (Fin 2 → ℝ))) :
    ∃ F : Finset (Finset (Fin 2 → ℝ)), F ⊆ filt ∧
      A.card * B.card * min P.card Q.card ≤ F.card ∧
      ∀ U ∈ F, (∃ a ∈ A, ofPair a ∈ U) ∧ (∃ b ∈ B, ofPair b ∈ U) := by
  let pick : (ℝ × ℝ) × (ℝ × ℝ) → Finset (ℝ × ℝ) := fun ab =>
    if 0 ≤ cross2 (psub ab.1 p) (psub ab.2 p) then P else Q
  let mk3 : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) → Finset (Fin 2 → ℝ) := fun ab c =>
    {ofPair ab.1, ofPair ab.2, ofPair c}
  let F := (A ×ˢ B).biUnion fun ab => (pick ab).image (mk3 ab)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro U hU
    rcases Finset.mem_biUnion.mp hU with ⟨⟨a, b⟩, hab, hU2⟩
    rcases Finset.mem_image.mp hU2 with ⟨c, hc, rfl⟩
    rw [Finset.mem_product] at hab
    have hcT : c ∈ T := by
      dsimp only [pick] at hc; split_ifs at hc
      · exact hPT hc
      · exact hQT hc
    have hac : a ≠ c := by
      intro h; subst h
      dsimp only [pick] at hc; split_ifs at hc
      · exact Finset.disjoint_left.mp hAP hab.1 hc
      · exact Finset.disjoint_left.mp hAQ hab.1 hc
    have hbc : b ≠ c := by
      intro h; subst h
      dsimp only [pick] at hc; split_ifs at hc
      · exact Finset.disjoint_left.mp hBP hab.2 hc
      · exact Finset.disjoint_left.mp hBQ hab.2 hc
    have hab' : a ≠ b := fun h => Finset.disjoint_left.mp hAB hab.1 (h ▸ hab.2)
    have h12 : ofPair a ≠ ofPair b := fun h => hab' (ofPair_injective h)
    have h13 : ofPair a ≠ ofPair c := fun h => hac (ofPair_injective h)
    have h23 : ofPair b ≠ ofPair c := fun h => hbc (ofPair_injective h)
    rw [hfilt_eq, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_image_of_mem _ (hAT hab.1)
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact Finset.mem_image_of_mem _ (hBT hab.2)
        · rw [Finset.mem_singleton.mp hz3]
          exact Finset.mem_image_of_mem _ hcT
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    · dsimp only [pick] at hc; split_ifs at hc with hsign
      · simpa [mk3, Finset.coe_insert, Finset.coe_singleton] using
          hcovP a hab.1 b hab.2 c hc hsign
      · simpa [mk3, Finset.coe_insert, Finset.coe_singleton] using
          hcovQ a hab.1 b hab.2 c hc (lt_of_not_ge hsign)
  · rw [Finset.card_biUnion]
    · have hterm : ∀ ab ∈ A ×ˢ B, min P.card Q.card ≤ ((pick ab).image (mk3 ab)).card := by
        intro ab hab
        rw [Finset.mem_product] at hab
        rw [Finset.card_image_of_injOn]
        · dsimp only [pick]; split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
        · intro c1 hc1 c2 hc2 heq
          have hmem : ofPair c1 ∈ mk3 ab c2 := heq ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exfalso
            dsimp only [pick] at hc1; split_ifs at hc1
            · exact Finset.disjoint_left.mp hAP hab.1 (ofPair_injective h1 ▸ hc1)
            · exact Finset.disjoint_left.mp hAQ hab.1 (ofPair_injective h1 ▸ hc1)
          · rcases Finset.mem_insert.mp h2 with h2' | h3
            · exfalso
              dsimp only [pick] at hc1; split_ifs at hc1
              · exact Finset.disjoint_left.mp hBP hab.2 (ofPair_injective h2' ▸ hc1)
              · exact Finset.disjoint_left.mp hBQ hab.2 (ofPair_injective h2' ▸ hc1)
            · exact ofPair_injective (Finset.mem_singleton.mp h3)
      calc A.card * B.card * min P.card Q.card
          = ∑ _ ∈ A ×ˢ B, min P.card Q.card := by simp [Finset.card_product]
        _ ≤ ∑ ab ∈ A ×ˢ B, ((pick ab).image (mk3 ab)).card := Finset.sum_le_sum hterm
    · intro ab₁ h1 ab₂ h2 hne
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU1 with ⟨c1, hc1, rfl⟩
      rcases Finset.mem_image.mp hU2 with ⟨c2, hc2, heq⟩
      have ha_eq : ab₁.1 = ab₂.1 := by
        have hm : ofPair ab₁.1 ∈ mk3 ab₂ c2 := heq.symm ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with hm1 | hm2
        · exact ofPair_injective hm1
        · rcases Finset.mem_insert.mp hm2 with hm2' | hm3
          · exfalso; exact Finset.disjoint_left.mp hAB h1.1 (ofPair_injective hm2' ▸ h2.2)
          · exfalso
            dsimp only [pick] at hc2; split_ifs at hc2
            · exact Finset.disjoint_left.mp hAP h1.1
                (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ hc2)
            · exact Finset.disjoint_left.mp hAQ h1.1
                (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ hc2)
      have hb_eq : ab₁.2 = ab₂.2 := by
        have hm : ofPair ab₁.2 ∈ mk3 ab₂ c2 :=
          heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hm with hm1 | hm2
        · exfalso; exact Finset.disjoint_left.mp hAB h2.1 (ofPair_injective hm1 ▸ h1.2)
        · rcases Finset.mem_insert.mp hm2 with hm2' | hm3
          · exact ofPair_injective hm2'
          · exfalso
            dsimp only [pick] at hc2; split_ifs at hc2
            · exact Finset.disjoint_left.mp hBP h1.2
                (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ hc2)
            · exact Finset.disjoint_left.mp hBQ h1.2
                (ofPair_injective (Finset.mem_singleton.mp hm3) ▸ hc2)
      exact hne (Prod.ext ha_eq hb_eq)
  · intro U hU
    rcases Finset.mem_biUnion.mp hU with ⟨⟨a, b⟩, hab, hU2⟩
    rcases Finset.mem_image.mp hU2 with ⟨c, _, rfl⟩
    rw [Finset.mem_product] at hab
    exact ⟨⟨a, hab.1, Finset.mem_insert_self _ _⟩,
      ⟨b, hab.2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩

private lemma genpos_sector_card {T : Finset (ℝ × ℝ)} {M r η : ℝ}
    (hn_pos : 0 < T.card) (hM1 : 1 ≤ M) (hr_pos : 0 < r) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hcoordM : ∀ s ∈ T, |s.1| + |s.2| ≤ M)
    (hgen_strip : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      16 * M * r < |cross2 (psub b a) (psub c a)|)
    (hpos_prod : 0 ≤ (1 / 6 - η) * (T.card : ℝ)) (p u₁ u₂ : ℝ × ℝ)
    (hu1 : u₁.1 ^ 2 + u₁.2 ^ 2 = 1) (hu2 : u₂.1 ^ 2 + u₂.2 ^ 2 = 1)
    (hm : rMass T M r η {z | inCone u₁ u₂ p z} = 1 / 6) :
    Nat.floor ((1 / 6 - η) * (T.card : ℝ)) - 4 ≤
      (T.filter fun s => inCone u₁ u₂ p s).card := by
  let v₁ : ℝ × ℝ := (u₁.2, -u₁.1)
  let v₂ : ℝ × ℝ := (-u₂.2, u₂.1)
  have hv1 : v₁.1 ^ 2 + v₁.2 ^ 2 = 1 := by simp only [v₁]; nlinarith only [hu1]
  have hv2 : v₂.1 ^ 2 + v₂.2 ^ 2 = 1 := by simp only [v₂]; nlinarith only [hu2]
  have hiff : ∀ z, inCone u₁ u₂ p z ↔ dot2 v₁ (psub z p) < 0 ∧ dot2 v₂ (psub z p) < 0 := by
    intro z; simp only [inCone, cross2, dot2, psub, v₁, v₂]
    refine ⟨fun ⟨h1, h2⟩ => ⟨by ring_nf at h1 ⊢; linarith only [h1],
      by ring_nf at h2 ⊢; linarith only [h2]⟩,
      fun ⟨h1, h2⟩ => ⟨by ring_nf at h1 ⊢; linarith only [h1],
      by ring_nf at h2 ⊢; linarith only [h2]⟩⟩
  have hmass' : rMass T M r η {z | dot2 v₁ (psub z p) < 0 ∧ dot2 v₂ (psub z p) < 0} = 1 / 6 := by
    rw [← hm]; congr 1; ext z; exact (hiff z).symm
  have hlb := sector_card_lower_bound hn_pos (lt_of_lt_of_le zero_lt_one hM1) hr_pos
    hη_pos.le hη_lt1 hcoordM hgen_strip v₁ v₂ hv1 hv2 p hmass'
  have hcard_eq : (T.filter fun s => inCone u₁ u₂ p s).card =
      (T.filter fun s => dot2 v₁ (psub s p) < 0 ∧ dot2 v₂ (psub s p) < 0).card := by
    congr 1; ext s; simp only [Finset.mem_filter, hiff]
  have hcast_lb : ((1 / 6 - η) * (T.card : ℝ) - 4) ≤
      ((T.filter fun s => inCone u₁ u₂ p s).card : ℝ) := by
    rw [hcard_eq]; linarith only [hlb]
  have hfloor_le : ((Nat.floor ((1 / 6 - η) * (T.card : ℝ)) : ℝ) - 4) ≤
      ((T.filter fun s => inCone u₁ u₂ p s).card : ℝ) := by
    have hfl := Nat.floor_le hpos_prod
    linarith only [hfl, hcast_lb]
  by_contra hlt; push Not at hlt
  have hcast5 : ((T.filter fun s => inCone u₁ u₂ p s).card : ℝ) + 5 ≤
      (Nat.floor ((1 / 6 - η) * (T.card : ℝ)) : ℝ) := by
    exact_mod_cast (by omega :
      (T.filter fun s => inCone u₁ u₂ p s).card + 5 ≤ Nat.floor ((1 / 6 - η) * (T.card : ℝ)))
  have hlt_r : ((T.filter fun s => inCone u₁ u₂ p s).card : ℝ) + 1 ≤
      (Nat.floor ((1 / 6 - η) * (T.card : ℝ)) : ℝ) - 4 := by
    linarith only [hcast5]
  linarith only [hfloor_le, hlt_r]

private lemma opp_pair_disjoint (A₁ B₁ A₂ B₂ : Finset (ℝ × ℝ))
    (F₁ F₂ : Finset (Finset (Fin 2 → ℝ)))
    (hF1 : ∀ U ∈ F₁, (∃ a ∈ A₁, ofPair a ∈ U) ∧ (∃ b ∈ B₁, ofPair b ∈ U))
    (hF2 : ∀ U ∈ F₂, (∃ a ∈ A₂, ofPair a ∈ U) ∧ (∃ b ∈ B₂, ofPair b ∈ U))
    (hU3 : ∀ U ∈ F₁, U.card = 3)
    (hAB1 : Disjoint A₁ B₁) (hAA : Disjoint A₁ A₂) (hAB12 : Disjoint A₁ B₂)
    (hBA21 : Disjoint B₁ A₂) (hBB : Disjoint B₁ B₂) (hAB2 : Disjoint A₂ B₂) :
    Disjoint F₁ F₂ := by
  refine Finset.disjoint_left.mpr fun U hU1 hU2 => ?_
  obtain ⟨⟨a1, ha1, hma1⟩, ⟨b1, hb1, hmb1⟩⟩ := hF1 U hU1
  obtain ⟨⟨a2, ha2, hma2⟩, ⟨b2, hb2, hmb2⟩⟩ := hF2 U hU2
  have hcard4 : ({ofPair a1, ofPair b1, ofPair a2, ofPair b2} : Finset _).card ≤ U.card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact hma1
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact hmb1
      · rcases Finset.mem_insert.mp hz3 with rfl | hz4
        · exact hma2
        · rw [Finset.mem_singleton.mp hz4]; exact hmb2
  have hcU := hU3 U hU1
  have hab1 : ofPair a1 ≠ ofPair b1 := fun h =>
    Finset.disjoint_left.mp hAB1 ha1 (ofPair_injective h ▸ hb1)
  have haa : ofPair a1 ≠ ofPair a2 := fun h =>
    Finset.disjoint_left.mp hAA ha1 (ofPair_injective h ▸ ha2)
  have hab12 : ofPair a1 ≠ ofPair b2 := fun h =>
    Finset.disjoint_left.mp hAB12 ha1 (ofPair_injective h ▸ hb2)
  have hba21 : ofPair b1 ≠ ofPair a2 := fun h =>
    Finset.disjoint_left.mp hBA21 hb1 (ofPair_injective h ▸ ha2)
  have hbb : ofPair b1 ≠ ofPair b2 := fun h =>
    Finset.disjoint_left.mp hBB hb1 (ofPair_injective h ▸ hb2)
  have hab2 : ofPair a2 ≠ ofPair b2 := fun h =>
    Finset.disjoint_left.mp hAB2 ha2 (ofPair_injective h ▸ hb2)
  rw [Finset.card_insert_of_notMem (by simp [hab1, haa, hab12]),
    Finset.card_insert_of_notMem (by simp [hba21, hbb]), Finset.card_pair hab2] at hcard4
  omega

private lemma genpos_real_poly_bound {ε η : ℝ} {m n : ℕ}
    (hε : 0 < ε) (hε_big : ε < 1 / 27) (hn_pos : 0 < n)
    (hεn : 1000 ≤ ε * (n : ℝ)) (hη_eps : η ≤ ε / 100)
    (hm_bound : (1 / 6 - η) * (n : ℝ) - 5 ≤ (m : ℝ)) :
    (1 / 27 - ε) * (n : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnn_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have h5div : 5 / (n : ℝ) * (n : ℝ) = 5 := div_mul_cancel₀ 5 hnn_n
  have hηn : η * (n : ℝ) ≤ (ε / 100) * (n : ℝ) := mul_le_mul_of_nonneg_right hη_eps hn_nn
  have hexp : (1 / 6 - (ε / 100 + 5 / (n : ℝ))) * (n : ℝ) =
      (1 / 6) * (n : ℝ) - (ε / 100) * (n : ℝ) - 5 := by
    calc (1 / 6 - (ε / 100 + 5 / (n : ℝ))) * (n : ℝ)
        = (1 / 6) * (n : ℝ) - (ε / 100) * (n : ℝ) - (5 / (n : ℝ) * (n : ℝ)) := by ring
      _ = (1 / 6) * (n : ℝ) - (ε / 100) * (n : ℝ) - 5 := by rw [h5div]
  have hm_lb : (1 / 6 - (ε / 100 + 5 / (n : ℝ))) * (n : ℝ) ≤ (m : ℝ) := by
    rw [hexp]; linarith only [hm_bound, hηn]
  have h5n : 5 / (n : ℝ) ≤ ε / 200 := by
    have hdn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_le_div_iff₀ hdn (by norm_num)]
    linarith only [hεn]
  have hsum_eps : ε / 100 + 5 / (n : ℝ) ≤ ε / 50 := by linarith only [h5n, hε.le]
  have hmul_le : (1 / 6 - ε / 50) * (n : ℝ) ≤
      (1 / 6 - (ε / 100 + 5 / (n : ℝ))) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hsum_eps]) hn_nn
  have hq_lb : (1 / 6 - ε / 50) * (n : ℝ) ≤ (m : ℝ) := by linarith only [hmul_le, hm_lb]
  have hc0 : 0 ≤ (1 / 6 - ε / 50) := by linarith only [hε_big]
  have hc_n : 0 ≤ (1 / 6 - ε / 50) * (n : ℝ) := mul_nonneg hc0 hn_nn
  have hpow : ((1 / 6 - ε / 50) * (n : ℝ)) ^ 3 ≤ (m : ℝ) ^ 3 :=
    pow_le_pow_left₀ hc_n hq_lb 3
  have hpoly : 1 / 27 - ε ≤ 8 * (1 / 6 - ε / 50) ^ 3 := by
    have hd : 8 * (1 / 6 - ε / 50) ^ 3 - (1 / 27 - ε) =
        ε * (74 / 75 + ε / 625 - ε ^ 2 / 15625) := by ring
    have he1 : ε ≤ 1 := by linarith only [hε_big]
    have he2 : ε ^ 2 ≤ 1 := by
      rw [sq]; exact le_trans (mul_le_mul he1 he1 hε.le zero_le_one) (by norm_num)
    have hfac : 0 ≤ 74 / 75 + ε / 625 - ε ^ 2 / 15625 := by linarith only [hε.le, he2]
    have hmul : 0 ≤ ε * (74 / 75 + ε / 625 - ε ^ 2 / 15625) := mul_nonneg hε.le hfac
    linarith only [hd, hmul]
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg hn_nn 3
  calc (1 / 27 - ε) * (n : ℝ) ^ 3
      ≤ 8 * (1 / 6 - ε / 50) ^ 3 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hpoly hn3
    _ = 8 * ((1 / 6 - ε / 50) * (n : ℝ)) ^ 3 := by ring
    _ ≤ 8 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpow (by norm_num)

private lemma genpos_constantHolds_two :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ T : Finset (ℝ × ℝ), n₀ ≤ T.card →
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        cross2 (psub b a) (psub c a) ≠ 0) →
      ∃ p : ℝ × ℝ, (1 / 27 - ε) * (T.card : ℝ) ^ 3 ≤
        (FirstSelectionConstant.depth (T.image ofPair) (ofPair p) : ℝ) := by
  intro ε hε
  by_cases hε_big : 1 / 27 ≤ ε
  · refine ⟨0, fun T _ _ => ⟨(0, 0), ?_⟩⟩
    have hn : 0 ≤ (T.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
    have hnonneg :
        (0 : ℝ) ≤ (FirstSelectionConstant.depth (T.image ofPair) (ofPair (0, 0)) : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  · push Not at hε_big
    let η : ℝ := min (1 / 100) (ε / 100)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη_eps : η ≤ ε / 100 := min_le_right _ _
    let n₀ : ℕ := Nat.ceil (1000 / ε) + 200
    refine ⟨n₀, fun T hT hgen => ?_⟩
    set n : ℕ := T.card
    have hn_pos : 0 < n := by omega
    have hεn : 1000 ≤ ε * (n : ℝ) := by
      have h1 : 1000 / ε ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 200) hT)
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      have h3 : ε * (1000 / ε) = 1000 := by field_simp [hε.ne']
      linarith
    obtain ⟨M, r, hM1, hr_pos, hcoordM, hgen_strip,
        p, θ, α₁, α₂, hα1, h12, hα2, hm0, hm1, hm2, hm3, hm4, hm5⟩ :=
      exists_genpos_six_sectors hn_pos hη_pos hη_lt1 hgen
    let w0 := uvec θ
    let w1 := uvec (θ + α₁)
    let w2 := uvec (θ + α₂)
    let w3 := (-w0.1, -w0.2)
    let w4 := (-w1.1, -w1.2)
    let w5 := (-w2.1, -w2.2)
    have hsq0 : w0.1 ^ 2 + w0.2 ^ 2 = 1 := uvec_sq θ
    have hsq1 : w1.1 ^ 2 + w1.2 ^ 2 = 1 := uvec_sq (θ + α₁)
    have hsq2 : w2.1 ^ 2 + w2.2 ^ 2 = 1 := uvec_sq (θ + α₂)
    have hsq3 : w3.1 ^ 2 + w3.2 ^ 2 = 1 := by simp only [w3]; nlinarith [hsq0]
    have hsq4 : w4.1 ^ 2 + w4.2 ^ 2 = 1 := by simp only [w4]; nlinarith [hsq1]
    have hsq5 : w5.1 ^ 2 + w5.2 ^ 2 = 1 := by simp only [w5]; nlinarith [hsq2]
    have hcross01 : 0 < cross2 w0 w1 := by
      dsimp only [w0, w1]; rw [cross2_uvec_uvec]; ring_nf
      exact Real.sin_pos_of_pos_of_lt_pi hα1 (lt_trans h12 hα2)
    have hcross12 : 0 < cross2 w1 w2 := by
      dsimp only [w1, w2]; rw [cross2_uvec_uvec]
      rw [show θ + α₂ - (θ + α₁) = α₂ - α₁ by ring]
      exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) (by linarith)
    have hcross02 : 0 < cross2 w0 w2 := by
      dsimp only [w0, w2]; rw [cross2_uvec_uvec]
      rw [show θ + α₂ - θ = α₂ by ring]
      exact Real.sin_pos_of_pos_of_lt_pi (lt_trans hα1 h12) hα2
    have h5_prod : (5 : ℝ) ≤ (1 / 6 - η) * (n : ℝ) := by
      have hη_le : η ≤ 1 / 100 := min_le_left _ _
      have hfrac : (1 / 10 : ℝ) ≤ 1 / 6 - η := by linarith only [hη_le]
      have hn200 : (200 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_left 200 (Nat.ceil (1000 / ε))) hT
      nlinarith only [hfrac, hn200]
    let m := Nat.floor ((1 / 6 - η) * (n : ℝ)) - 4
    have hm_bound : (1 / 6 - η) * (n : ℝ) - 5 ≤ (m : ℝ) := by
      have h1 : (1 / 6 - η) * (n : ℝ) - 1 < (Nat.floor ((1 / 6 - η) * (n : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hm4' : 4 ≤ Nat.floor ((1 / 6 - η) * (n : ℝ)) :=
        Nat.le_floor (by linarith only [h5_prod])
      dsimp only [m]; rw [Nat.cast_sub hm4']; linarith only [h1]
    let S0 := T.filter fun s => inCone w0 w1 p s
    let S1 := T.filter fun s => inCone w1 w2 p s
    let S2 := T.filter fun s => inCone w2 w3 p s
    let S3 := T.filter fun s => inCone w3 w4 p s
    let S4 := T.filter fun s => inCone w4 w5 p s
    let S5 := T.filter fun s => inCone w5 w0 p s
    have hcard_cone : ∀ u₁ u₂ : ℝ × ℝ, u₁.1 ^ 2 + u₁.2 ^ 2 = 1 → u₂.1 ^ 2 + u₂.2 ^ 2 = 1 →
        rMass T M r η {z | inCone u₁ u₂ p z} = 1 / 6 →
        m ≤ (T.filter fun s => inCone u₁ u₂ p s).card := fun u₁ u₂ hu1 hu2 hm =>
      genpos_sector_card hn_pos hM1 hr_pos hη_pos hη_lt1 hcoordM hgen_strip
        (by linarith only [h5_prod]) p u₁ u₂ hu1 hu2 hm
    have h_m0 : m ≤ S0.card := hcard_cone w0 w1 hsq0 hsq1 (by
      rw [← hm0]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w0, w1, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩⟩)
    have h_m1 : m ≤ S1.card := hcard_cone w1 w2 hsq1 hsq2 (by
      rw [← hm1]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w1, w2, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩⟩)
    have h_m2 : m ≤ S2.card := hcard_cone w2 w3 hsq2 hsq3 (by
      rw [← hm2]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w2, w3, w0, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by linarith only [h2]⟩⟩)
    have h_m3 : m ≤ S3.card := hcard_cone w3 w4 hsq3 hsq4 (by
      rw [← hm3]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w3, w4, w0, w1, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩⟩)
    have h_m4 : m ≤ S4.card := hcard_cone w4 w5 hsq4 hsq5 (by
      rw [← hm4]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w4, w5, w1, w2, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩⟩)
    have h_m5 : m ≤ S5.card := hcard_cone w5 w0 hsq5 hsq0 (by
      rw [← hm5]; congr 1; ext z
      simp only [Set.mem_ofPred_eq, inCone, dot2_unorm_eq_cross2, w5, w2, w0, cross2, psub]
      refine ⟨fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith only [h1], by linarith only [h2]⟩⟩)
    have hdisj_sets : ∀ s : ℝ × ℝ,
        ¬(inCone w0 w1 p s ∧ inCone w1 w2 p s) ∧
        ¬(inCone w0 w1 p s ∧ inCone w2 w3 p s) ∧
        ¬(inCone w0 w1 p s ∧ inCone w3 w4 p s) ∧
        ¬(inCone w0 w1 p s ∧ inCone w4 w5 p s) ∧
        ¬(inCone w0 w1 p s ∧ inCone w5 w0 p s) ∧
        ¬(inCone w1 w2 p s ∧ inCone w2 w3 p s) ∧
        ¬(inCone w1 w2 p s ∧ inCone w3 w4 p s) ∧
        ¬(inCone w1 w2 p s ∧ inCone w4 w5 p s) ∧
        ¬(inCone w1 w2 p s ∧ inCone w5 w0 p s) ∧
        ¬(inCone w2 w3 p s ∧ inCone w3 w4 p s) ∧
        ¬(inCone w2 w3 p s ∧ inCone w4 w5 p s) ∧
        ¬(inCone w2 w3 p s ∧ inCone w5 w0 p s) ∧
        ¬(inCone w3 w4 p s ∧ inCone w4 w5 p s) ∧
        ¬(inCone w3 w4 p s ∧ inCone w5 w0 p s) ∧
        ¬(inCone w4 w5 p s ∧ inCone w5 w0 p s) := by
      intro s
      have hsub1 : ∀ a b, inCone a b p s → 0 < cross2 a (psub s p) ∧ cross2 b (psub s p) < 0 :=
        fun a b h => ⟨h.1, by
          simp only [inCone, cross2] at h ⊢; ring_nf at h ⊢; linarith only [h.2]⟩
      have hn : ∀ a x, cross2 (-a.1, -a.2) x = -cross2 a x := fun a x => by simp [cross2]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨hA, hB⟩; linarith only [(hsub1 _ _ hA).2, (hsub1 _ _ hB).1]
      · exact inCone_disj_left hcross01 hcross02 hcross12 s
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; rw [hn] at hb
        linarith only [ha.1, hb.1]
      · exact inCone_disj_right hcross01
          (by dsimp only [w5, cross2] at hcross02 ⊢; linarith only [hcross02])
          (by dsimp only [w5, cross2] at hcross12 ⊢; linarith only [hcross12]) s
      · rintro ⟨hA, hB⟩; linarith only [(hsub1 _ _ hA).1, (hsub1 _ _ hB).2]
      · rintro ⟨hA, hB⟩; linarith only [(hsub1 _ _ hA).2, (hsub1 _ _ hB).1]
      · exact inCone_disj_left hcross12
          (by dsimp only [w3, cross2] at hcross01 ⊢; linarith only [hcross01])
          (by dsimp only [w3, cross2] at hcross02 ⊢; linarith only [hcross02]) s
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; rw [hn] at hb
        linarith only [ha.1, hb.1]
      · exact inCone_disj_right hcross12
          (by dsimp only [cross2] at hcross01 ⊢; linarith only [hcross01])
          (by dsimp only [cross2] at hcross02 ⊢; linarith only [hcross02]) s
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; rw [hn] at ha hb
        linarith only [ha.2, hb.1]
      · exact inCone_disj_left
          (by dsimp only [w3, cross2] at hcross02 ⊢; linarith only [hcross02])
          (by dsimp only [w4, cross2] at hcross12 ⊢; linarith only [hcross12])
          (by dsimp only [w3, w4, cross2] at hcross01 ⊢; linarith only [hcross01]) s
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; rw [hn] at ha hb
        linarith only [ha.1, hb.1]
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; rw [hn, hn] at ha hb
        linarith only [ha.2, hb.1]
      · exact inCone_disj_left
          (by dsimp only [w3, w4, cross2] at hcross01 ⊢; linarith only [hcross01])
          (by dsimp only [w3, w5, cross2] at hcross02 ⊢; linarith only [hcross02])
          (by dsimp only [w4, w5, cross2] at hcross12 ⊢; linarith only [hcross12]) s
      · rintro ⟨hA, hB⟩
        have ha := hsub1 _ _ hA; have hb := hsub1 _ _ hB; simp only [w5, hn] at ha hb
        linarith only [ha.2, hb.1]
    have hdisj02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj04 : Disjoint S0 S4 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj24 : Disjoint S2 S4 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.2.1
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj15 : Disjoint S1 S5 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj35 : Disjoint S3 S5 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj03 : Disjoint S0 S3 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj14 : Disjoint S1 S4 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj25 : Disjoint S2 S5 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.2.2.1
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj45 : Disjoint S4 S5 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.2.2.2.2.2
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.1
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj50 : Disjoint S5 S0 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.1 ⟨(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp ha).2⟩
    have hdisj34 : Disjoint S3 S4 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun s ha hb =>
      (hdisj_sets s).1 ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
    let filt := ((T.image ofPair).powersetCard 3).filter fun U : Finset (Fin 2 → ℝ) =>
      ofPair p ∈ convexHull ℝ (U : Set (Fin 2 → ℝ))
    have h_alt_card := @genpos_alt_card T p filt rfl
    have h_opp_card := @genpos_opp_card T p filt rfl
    obtain ⟨Fa0, hFa0_sub, hFa0_card, hFa0_elem⟩ := h_alt_card S0 S2 S4
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hdisj02 hdisj04 hdisj24 fun a ha b hb c hc =>
        alt_cone_covers hcross01 hcross12 hcross02
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    have hcross13 : 0 < cross2 w1 w3 := by
      have h13 : cross2 w1 w3 = Real.sin α₁ := by
        calc cross2 w1 w3 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin α₁ := by
              dsimp only [w1, w3, w0]; simp only [cross2, uvec, Real.sin_add, Real.cos_add]; ring
          _ = Real.sin α₁ := by rw [Real.cos_sq_add_sin_sq, one_mul]
      rw [h13]; exact Real.sin_pos_of_pos_of_lt_pi hα1 (lt_trans h12 hα2)
    have hcross23 : 0 < cross2 w2 w3 := by
      dsimp only [cross2] at hcross02 ⊢; linarith only [hcross02]
    have hw3_neg : (-w3.1, -w3.2) = w0 := by dsimp only [w3]; ext <;> simp
    obtain ⟨Fa1, hFa1_sub, hFa1_card, hFa1_elem⟩ := h_alt_card S1 S3 S5
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hdisj13 hdisj15 hdisj35 fun a ha b hb c hc =>
        alt_cone_covers hcross12 hcross23 hcross13
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (by rw [hw3_neg]; exact (Finset.mem_filter.mp hc).2)
    have hdisj_S1_S2 : Disjoint (S1 ∪ S2) S0 :=
      Finset.disjoint_union_left.mpr ⟨hdisj01.symm, hdisj02.symm⟩
    have hdisj_S12_S3 : Disjoint (S1 ∪ S2) S3 :=
      Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have hdisj_S45_S0 : Disjoint (S4 ∪ S5) S0 :=
      Finset.disjoint_union_left.mpr ⟨hdisj04.symm, hdisj50⟩
    have hdisj_S45_S3 : Disjoint (S4 ∪ S5) S3 :=
      Finset.disjoint_union_left.mpr ⟨hdisj34.symm, hdisj35.symm⟩
    obtain ⟨Fo0, hFo0_sub, hFo0_card, hFo0_elem⟩ := h_opp_card S0 S3 (S4 ∪ S5) (S1 ∪ S2)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      hdisj03 hdisj_S45_S0.symm hdisj_S1_S2.symm hdisj_S45_S3.symm hdisj_S12_S3.symm
      (fun a ha b hb c hc hpos => by
        refine opp_cone_covers hcross01 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          ⟨fun _ => ?_, fun hlt => absurd hpos (not_le.mpr hlt)⟩
        have h45 : inCone w4 w5 p c ∨ inCone w5 w0 p c := by
          rcases Finset.mem_union.mp hc with h4 | h5
          · exact Or.inl (Finset.mem_filter.mp h4).2
          · exact Or.inr (Finset.mem_filter.mp h5).2
        exact cone_union_subset
          (by dsimp only [cross2] at hcross12 ⊢; linarith only [hcross12])
          (by dsimp only [cross2] at hcross02 ⊢; linarith only [hcross02])
          (by dsimp only [cross2] at hcross01 ⊢; linarith only [hcross01]) h45)
      (fun a ha b hb c hc hneg => by
        refine opp_cone_covers hcross01 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          ⟨fun hge => absurd hneg (not_lt.mpr hge), fun _ => ?_⟩
        have h12' : inCone w1 w2 p c ∨ inCone w2 w3 p c := by
          rcases Finset.mem_union.mp hc with h1 | h2
          · exact Or.inl (Finset.mem_filter.mp h1).2
          · exact Or.inr (Finset.mem_filter.mp h2).2
        exact cone_union_subset hcross12 hcross23 hcross13 h12')
    have hdisj_S23_S1 : Disjoint (S2 ∪ S3) S1 :=
      Finset.disjoint_union_left.mpr ⟨hdisj12.symm, hdisj13.symm⟩
    have hdisj_S23_S4 : Disjoint (S2 ∪ S3) S4 :=
      Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩
    have hdisj_S50_S1 : Disjoint (S5 ∪ S0) S1 :=
      Finset.disjoint_union_left.mpr ⟨hdisj15.symm, hdisj01⟩
    have hdisj_S50_S4 : Disjoint (S5 ∪ S0) S4 :=
      Finset.disjoint_union_left.mpr ⟨hdisj45.symm, hdisj04⟩
    obtain ⟨Fo1, hFo1_sub, hFo1_card, hFo1_elem⟩ := h_opp_card S1 S4 (S5 ∪ S0) (S2 ∪ S3)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      hdisj14 hdisj_S50_S1.symm hdisj_S23_S1.symm hdisj_S50_S4.symm hdisj_S23_S4.symm
      (fun a ha b hb c hc hpos => by
        refine opp_cone_covers hcross12 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          ⟨fun _ => ?_, fun hlt => absurd hpos (not_le.mpr hlt)⟩
        have h50 : inCone w5 w0 p c ∨ inCone w0 w1 p c := by
          rcases Finset.mem_union.mp hc with h5 | h0
          · exact Or.inl (Finset.mem_filter.mp h5).2
          · exact Or.inr (Finset.mem_filter.mp h0).2
        exact cone_union_subset
          (by dsimp only [cross2] at hcross02 ⊢; linarith only [hcross02]) hcross01
          (by dsimp only [cross2] at hcross12 ⊢; linarith only [hcross12]) h50)
      (fun a ha b hb c hc hneg => by
        refine opp_cone_covers hcross12 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          ⟨fun hge => absurd hneg (not_lt.mpr hge), fun _ => ?_⟩
        have h23' : inCone w2 w3 p c ∨ inCone w3 w4 p c := by
          rcases Finset.mem_union.mp hc with h2 | h3
          · exact Or.inl (Finset.mem_filter.mp h2).2
          · exact Or.inr (Finset.mem_filter.mp h3).2
        have h34 : 0 < cross2 w3 w4 := by
          dsimp only [cross2] at hcross01 ⊢; linarith only [hcross01]
        have h24 : 0 < cross2 w2 w4 := by
          dsimp only [cross2] at hcross12 ⊢; linarith only [hcross12]
        exact cone_union_subset hcross23 h34 h24 h23')
    have hdisj_S34_S2 : Disjoint (S3 ∪ S4) S2 :=
      Finset.disjoint_union_left.mpr ⟨hdisj23.symm, hdisj24.symm⟩
    have hdisj_S34_S5 : Disjoint (S3 ∪ S4) S5 :=
      Finset.disjoint_union_left.mpr ⟨hdisj35, hdisj45⟩
    have hdisj_S01_S2 : Disjoint (S0 ∪ S1) S2 :=
      Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
    have hdisj_S01_S5 : Disjoint (S0 ∪ S1) S5 :=
      Finset.disjoint_union_left.mpr ⟨hdisj50.symm, hdisj15⟩
    obtain ⟨Fo2, hFo2_sub, hFo2_card, hFo2_elem⟩ := h_opp_card S2 S5 (S0 ∪ S1) (S3 ∪ S4)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      hdisj25 hdisj_S01_S2.symm hdisj_S34_S2.symm hdisj_S01_S5.symm hdisj_S34_S5.symm
      (fun a ha b hb c hc hpos => by
        refine opp_cone_covers hcross23 (Finset.mem_filter.mp ha).2
          (by rw [hw3_neg]; exact (Finset.mem_filter.mp hb).2)
          ⟨fun _ => by
            rw [hw3_neg]
            have h01' : inCone w0 w1 p c ∨ inCone w1 w2 p c := by
              rcases Finset.mem_union.mp hc with h0 | h1
              · exact Or.inl (Finset.mem_filter.mp h0).2
              · exact Or.inr (Finset.mem_filter.mp h1).2
            exact cone_union_subset hcross01 hcross12 hcross02 h01',
           fun hlt => absurd hpos (not_le.mpr hlt)⟩)
      (fun a ha b hb c hc hneg => by
        refine opp_cone_covers hcross23 (Finset.mem_filter.mp ha).2
          (by rw [hw3_neg]; exact (Finset.mem_filter.mp hb).2)
          ⟨fun hge => absurd hneg (not_lt.mpr hge), fun _ => ?_⟩
        have h34' : inCone w3 w4 p c ∨ inCone w4 w5 p c := by
          rcases Finset.mem_union.mp hc with h3 | h4
          · exact Or.inl (Finset.mem_filter.mp h3).2
          · exact Or.inr (Finset.mem_filter.mp h4).2
        have h34 : 0 < cross2 w3 w4 := by
          dsimp only [cross2] at hcross01 ⊢; linarith only [hcross01]
        have h45 : 0 < cross2 w4 w5 := by
          dsimp only [cross2] at hcross12 ⊢; linarith only [hcross12]
        have h35 : 0 < cross2 w3 w5 := by
          dsimp only [cross2] at hcross02 ⊢; linarith only [hcross02]
        exact cone_union_subset h34 h45 h35 h34')
    have hdisj_a0_a1 : Disjoint Fa0 Fa1 := Finset.disjoint_left.mpr fun U hU0 hU1 => by
      obtain ⟨a', ha', b', hb', c', hc', heq⟩ := hFa1_elem U hU1
      obtain ⟨a, ha, _, _, _, _, rfl⟩ := hFa0_elem U hU0
      have hm : ofPair a ∈ ({ofPair a', ofPair b', ofPair c'} : Finset _) :=
        heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact Finset.disjoint_left.mp hdisj01 ha (ofPair_injective h1 ▸ ha')
      · rcases Finset.mem_insert.mp h2 with h2' | h3
        · exact Finset.disjoint_left.mp hdisj03 ha (ofPair_injective h2' ▸ hb')
        · exact Finset.disjoint_left.mp hdisj50
            (ofPair_injective (Finset.mem_singleton.mp h3) ▸ hc') ha
    have hdisj_o0_o1 : Disjoint Fo0 Fo1 := opp_pair_disjoint S0 S3 S1 S4 Fo0 Fo1
      hFo0_elem hFo1_elem (fun U hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
        (hFo0_sub hU)).1).2) hdisj03 hdisj01 hdisj04 hdisj13.symm hdisj34 hdisj14
    have hdisj_o0_o2 : Disjoint Fo0 Fo2 := opp_pair_disjoint S0 S3 S2 S5 Fo0 Fo2
      hFo0_elem hFo2_elem (fun U hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
        (hFo0_sub hU)).1).2) hdisj03 hdisj02 hdisj50.symm hdisj23.symm hdisj35 hdisj25
    have hdisj_o1_o2 : Disjoint Fo1 Fo2 := opp_pair_disjoint S1 S4 S2 S5 Fo1 Fo2
      hFo1_elem hFo2_elem (fun U hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
        (hFo1_sub hU)).1).2) hdisj14 hdisj12 hdisj15 hdisj24.symm hdisj45 hdisj25
    have hnot_a0_opp : Disjoint Fa0 (Fo0 ∪ Fo1 ∪ Fo2) :=
      Finset.disjoint_left.mpr fun U hUa hUo => by
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hFa0_elem U hUa
      have hnot_in_odd : ∀ x, x ∈ S1 ∨ x ∈ S3 ∨ x ∈ S5 →
          ofPair x ∉ ({ofPair a, ofPair b, ofPair c} : Finset _) := by
        intro x hx hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · rcases hx with hx1 | hx3 | hx5
          · exact Finset.disjoint_left.mp hdisj01 ha (ofPair_injective h1 ▸ hx1)
          · exact Finset.disjoint_left.mp hdisj03 ha (ofPair_injective h1 ▸ hx3)
          · exact Finset.disjoint_left.mp hdisj50 (ofPair_injective h1 ▸ hx5) ha
        · rcases Finset.mem_insert.mp h2 with h2' | h3
          · rcases hx with hx1 | hx3 | hx5
            · exact Finset.disjoint_left.mp hdisj12 (ofPair_injective h2' ▸ hx1) hb
            · exact Finset.disjoint_left.mp hdisj23 hb (ofPair_injective h2' ▸ hx3)
            · exact Finset.disjoint_left.mp hdisj25 hb (ofPair_injective h2' ▸ hx5)
          · have hcx := Finset.mem_singleton.mp h3
            rcases hx with hx1 | hx3 | hx5
            · exact Finset.disjoint_left.mp hdisj14 (ofPair_injective hcx ▸ hx1) hc
            · exact Finset.disjoint_left.mp hdisj34 (ofPair_injective hcx ▸ hx3) hc
            · exact Finset.disjoint_left.mp hdisj45 hc (ofPair_injective hcx ▸ hx5)
      rw [Finset.mem_union, Finset.mem_union] at hUo
      rcases hUo with (h0 | h1) | h2
      · obtain ⟨_, ⟨x3, hx3, hm⟩⟩ := hFo0_elem _ h0; exact hnot_in_odd x3 (Or.inr (Or.inl hx3)) hm
      · obtain ⟨⟨x1, hx1, hm⟩, _⟩ := hFo1_elem _ h1; exact hnot_in_odd x1 (Or.inl hx1) hm
      · obtain ⟨_, ⟨x5, hx5, hm⟩⟩ := hFo2_elem _ h2; exact hnot_in_odd x5 (Or.inr (Or.inr hx5)) hm
    have hnot_a1_opp : Disjoint Fa1 (Fo0 ∪ Fo1 ∪ Fo2) :=
      Finset.disjoint_left.mpr fun U hUa hUo => by
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hFa1_elem U hUa
      have hnot_in_even : ∀ x, x ∈ S0 ∨ x ∈ S2 ∨ x ∈ S4 →
          ofPair x ∉ ({ofPair a, ofPair b, ofPair c} : Finset _) := by
        intro x hx hm
        rcases Finset.mem_insert.mp hm with h1 | h2
        · rcases hx with hx0 | hx2 | hx4
          · exact Finset.disjoint_left.mp hdisj01 hx0 (ofPair_injective h1 ▸ ha)
          · exact Finset.disjoint_left.mp hdisj12 ha (ofPair_injective h1 ▸ hx2)
          · exact Finset.disjoint_left.mp hdisj14 ha (ofPair_injective h1 ▸ hx4)
        · rcases Finset.mem_insert.mp h2 with h2' | h3
          · rcases hx with hx0 | hx2 | hx4
            · exact Finset.disjoint_left.mp hdisj03 hx0 (ofPair_injective h2' ▸ hb)
            · exact Finset.disjoint_left.mp hdisj23 (ofPair_injective h2' ▸ hx2) hb
            · exact Finset.disjoint_left.mp hdisj34 hb (ofPair_injective h2' ▸ hx4)
          · have hcx := Finset.mem_singleton.mp h3
            rcases hx with hx0 | hx2 | hx4
            · exact Finset.disjoint_left.mp hdisj50 hc (ofPair_injective hcx ▸ hx0)
            · exact Finset.disjoint_left.mp hdisj25 (ofPair_injective hcx ▸ hx2) hc
            · exact Finset.disjoint_left.mp hdisj45 (ofPair_injective hcx ▸ hx4) hc
      rw [Finset.mem_union, Finset.mem_union] at hUo
      rcases hUo with (h0 | h1) | h2
      · obtain ⟨⟨x0, hx0, hm⟩, _⟩ := hFo0_elem _ h0; exact hnot_in_even x0 (Or.inl hx0) hm
      · obtain ⟨_, ⟨x4, hx4, hm⟩⟩ := hFo1_elem _ h1; exact hnot_in_even x4 (Or.inr (Or.inr hx4)) hm
      · obtain ⟨⟨x2, hx2, hm⟩, _⟩ := hFo2_elem _ h2; exact hnot_in_even x2 (Or.inr (Or.inl hx2)) hm
    have hdisj_all_a0 : Disjoint Fa0 (Fa1 ∪ (Fo0 ∪ Fo1 ∪ Fo2)) :=
      Finset.disjoint_union_right.mpr ⟨hdisj_a0_a1, hnot_a0_opp⟩
    have hsub_filt : Fa0 ∪ (Fa1 ∪ (Fo0 ∪ Fo1 ∪ Fo2)) ⊆ filt :=
      Finset.union_subset hFa0_sub (Finset.union_subset hFa1_sub
        (Finset.union_subset (Finset.union_subset hFo0_sub hFo1_sub) hFo2_sub))
    have hfilt_ge : Fa0.card + Fa1.card + Fo0.card + Fo1.card + Fo2.card ≤ filt.card := by
      have h1 := Finset.card_le_card hsub_filt
      rw [Finset.card_union_of_disjoint hdisj_all_a0,
        Finset.card_union_of_disjoint hnot_a1_opp,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_o0_o2, hdisj_o1_o2⟩),
        Finset.card_union_of_disjoint hdisj_o0_o1] at h1
      omega
    have hm3 : 8 * m ^ 3 ≤ filt.card := by
      have hca0 : m ^ 3 ≤ Fa0.card := by
        rw [hFa0_card, show m ^ 3 = m * m * m by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul h_m0 h_m2) h_m4
      have hca1 : m ^ 3 ≤ Fa1.card := by
        rw [hFa1_card, show m ^ 3 = m * m * m by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul h_m1 h_m3) h_m5
      have hco0 : 2 * m ^ 3 ≤ Fo0.card := by
        have hP : 2 * m ≤ (S4 ∪ S5).card := by rw [Finset.card_union_of_disjoint hdisj45]; omega
        have hQ : 2 * m ≤ (S1 ∪ S2).card := by rw [Finset.card_union_of_disjoint hdisj12]; omega
        have hmul : m * m * (2 * m) ≤ S0.card * S3.card * min (S4 ∪ S5).card (S1 ∪ S2).card :=
          Nat.mul_le_mul (Nat.mul_le_mul h_m0 h_m3) (le_min hP hQ)
        rw [show 2 * m ^ 3 = m * m * (2 * m) by ring]
        exact le_trans hmul hFo0_card
      have hco1 : 2 * m ^ 3 ≤ Fo1.card := by
        have hP : 2 * m ≤ (S5 ∪ S0).card := by rw [Finset.card_union_of_disjoint hdisj50]; omega
        have hQ : 2 * m ≤ (S2 ∪ S3).card := by rw [Finset.card_union_of_disjoint hdisj23]; omega
        have hmul : m * m * (2 * m) ≤ S1.card * S4.card * min (S5 ∪ S0).card (S2 ∪ S3).card :=
          Nat.mul_le_mul (Nat.mul_le_mul h_m1 h_m4) (le_min hP hQ)
        rw [show 2 * m ^ 3 = m * m * (2 * m) by ring]
        exact le_trans hmul hFo1_card
      have hco2 : 2 * m ^ 3 ≤ Fo2.card := by
        have hP : 2 * m ≤ (S0 ∪ S1).card := by rw [Finset.card_union_of_disjoint hdisj01]; omega
        have hQ : 2 * m ≤ (S3 ∪ S4).card := by rw [Finset.card_union_of_disjoint hdisj34]; omega
        have hmul : m * m * (2 * m) ≤ S2.card * S5.card * min (S0 ∪ S1).card (S3 ∪ S4).card :=
          Nat.mul_le_mul (Nat.mul_le_mul h_m2 h_m5) (le_min hP hQ)
        rw [show 2 * m ^ 3 = m * m * (2 * m) by ring]
        exact le_trans hmul hFo2_card
      linarith only [hca0, hca1, hco0, hco1, hco2, hfilt_ge]
    refine ⟨p, ?_⟩
    have hm_real : (1 / 27 - ε) * (n : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 :=
      genpos_real_poly_bound hε hε_big hn_pos hεn hη_eps hm_bound
    have h8_cast : (8 * (m : ℝ) ^ 3) ≤ (filt.card : ℝ) := by exact_mod_cast hm3
    have hfilt_eq : filt.card = FirstSelectionConstant.depth (T.image ofPair) (ofPair p) := by
      dsimp only [filt, FirstSelectionConstant.depth]
    have hfilt_real : (filt.card : ℝ) ≤
        (FirstSelectionConstant.depth (T.image ofPair) (ofPair p) : ℝ) := by
      exact_mod_cast hfilt_eq.le
    exact le_trans hm_real (le_trans h8_cast hfilt_real)

private lemma quadratic_finite_zeros (A B C : ℝ) (hC : C ≠ 0) :
    Set.Finite {t : ℝ | A + B * t + C * t ^ 2 = 0} := by
  by_contra hinf
  have hinf' : {t : ℝ | A + B * t + C * t ^ 2 = 0}.Infinite := hinf
  have h1 : {t : ℝ | A + B * t + C * t ^ 2 = 0}.Nonempty := hinf'.nonempty
  rcases h1 with ⟨t₁, ht1⟩
  have hinf2 : ({t : ℝ | A + B * t + C * t ^ 2 = 0} \ {t₁}).Infinite :=
    hinf'.sdiff (Set.finite_singleton t₁)
  rcases hinf2.nonempty with ⟨t₂, ht2, hne12⟩
  have hinf3 : ({t : ℝ | A + B * t + C * t ^ 2 = 0} \ {t₁, t₂}).Infinite :=
    hinf'.sdiff (Set.finite_insert.mpr (Set.finite_singleton t₂))
  rcases hinf3.nonempty with ⟨t₃, ht3, hne123⟩
  have hne13 : t₃ ≠ t₁ := fun h => hne123 (Set.mem_insert_iff.mpr (Or.inl h))
  have hne23 : t₃ ≠ t₂ := fun h => hne123 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
  have hvand : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) * C =
      (t₃ - t₂) * (A + B * t₁ + C * t₁ ^ 2) -
      (t₃ - t₁) * (A + B * t₂ + C * t₂ ^ 2) +
      (t₂ - t₁) * (A + B * t₃ + C * t₃ ^ 2) := by ring
  rw [ht1, ht2, ht3, mul_zero, mul_zero, sub_zero, mul_zero, add_zero] at hvand
  rcases mul_eq_zero.mp hvand with h | rfl
  · rcases mul_eq_zero.mp h with h' | h23
    · rcases mul_eq_zero.mp h' with h12 | h13
      · exact hne12 (sub_eq_zero.mp h12)
      · exact hne13 (sub_eq_zero.mp h13)
    · exact hne23 (sub_eq_zero.mp h23)
  · exact hC rfl

private lemma perturb_genpos {n : ℕ} (x : Fin n → ℝ × ℝ) (k : ℕ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      Function.Injective
        (fun i : Fin n => ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2)) ∧
      ∀ i j m : Fin n, i ≠ j → i ≠ m → j ≠ m →
        cross2
          (psub ((x j).1 + t * (j.1 : ℝ), (x j).2 + t * (j.1 : ℝ) ^ 2)
                ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2))
          (psub ((x m).1 + t * (m.1 : ℝ), (x m).2 + t * (m.1 : ℝ) ^ 2)
                ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2)) ≠ 0 := by
  let badPair : Fin n × Fin n → Set ℝ := fun ij =>
    if ij.1 = ij.2 then ∅
    else {((x ij.2).1 - (x ij.1).1) / ((ij.1.1 : ℝ) - (ij.2.1 : ℝ))}
  let polyCoeff : Fin n × Fin n × Fin n → ℝ × ℝ × ℝ := fun ijm =>
    let i := ijm.1; let j := ijm.2.1; let m := ijm.2.2
    let A := ((x j).1 - (x i).1) * ((x m).2 - (x i).2) -
      ((x j).2 - (x i).2) * ((x m).1 - (x i).1)
    let B := ((x j).1 - (x i).1) * ((m.1 : ℝ) ^ 2 - (i.1 : ℝ) ^ 2) +
      ((j.1 : ℝ) - (i.1 : ℝ)) * ((x m).2 - (x i).2) -
      (((x j).2 - (x i).2) * ((m.1 : ℝ) - (i.1 : ℝ)) +
        ((j.1 : ℝ) ^ 2 - (i.1 : ℝ) ^ 2) * ((x m).1 - (x i).1))
    let C := ((j.1 : ℝ) - (i.1 : ℝ)) * ((m.1 : ℝ) - (i.1 : ℝ)) * ((m.1 : ℝ) - (j.1 : ℝ))
    (A, B, C)
  let badTriple : Fin n × Fin n × Fin n → Set ℝ := fun ijm =>
    if ijm.1 = ijm.2.1 ∨ ijm.1 = ijm.2.2 ∨ ijm.2.1 = ijm.2.2 then ∅
    else let (A, B, C) := polyCoeff ijm
      {t : ℝ | A + B * t + C * t ^ 2 = 0}
  have hfin_P : (⋃ ij : Fin n × Fin n, badPair ij).Finite := by
    refine Set.finite_iUnion fun ij => ?_
    dsimp only [badPair]; split_ifs
    · exact Set.finite_empty
    · exact Set.finite_singleton _
  have hfin_T : (⋃ ijm : Fin n × Fin n × Fin n, badTriple ijm).Finite := by
    refine Set.finite_iUnion fun ijm => ?_
    dsimp only [badTriple]; split_ifs with h
    · exact Set.finite_empty
    · push Not at h
      refine quadratic_finite_zeros _ _ _ ?_
      have hij : (ijm.2.1.1 : ℝ) - (ijm.1.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr fun heq => h.1 (Fin.ext (Nat.cast_injective heq)).symm
      have him : (ijm.2.2.1 : ℝ) - (ijm.1.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr fun heq => h.2.1 (Fin.ext (Nat.cast_injective heq)).symm
      have hjm : (ijm.2.2.1 : ℝ) - (ijm.2.1.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr fun heq => h.2.2 (Fin.ext (Nat.cast_injective heq)).symm
      exact mul_ne_zero (mul_ne_zero hij him) hjm
  have hIoo_inf : (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))).Infinite :=
    Set.Ioo_infinite (by positivity)
  rcases (hIoo_inf.sdiff (hfin_P.union hfin_T)).nonempty with ⟨t, htIoo, hnbad⟩
  refine ⟨t, htIoo, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    have hfst : (x i).1 + t * (i.1 : ℝ) = (x j).1 + t * (j.1 : ℝ) := congrArg Prod.fst heq
    have hdiff : (i.1 : ℝ) - (j.1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr fun h => hij (Fin.ext (Nat.cast_injective h))
    have htval : t = ((x j).1 - (x i).1) / ((i.1 : ℝ) - (j.1 : ℝ)) := by
      field_simp [hdiff]; linarith
    exact hnbad (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨(i, j), by
      dsimp only [badPair]
      by_cases h : (i, j).1 = (i, j).2
      · exact absurd h hij
      · simp [h, htval]⟩))
  · intro i j m hij him hjm heq0
    have hpoly : cross2
        (psub ((x j).1 + t * (j.1 : ℝ), (x j).2 + t * (j.1 : ℝ) ^ 2)
              ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2))
        (psub ((x m).1 + t * (m.1 : ℝ), (x m).2 + t * (m.1 : ℝ) ^ 2)
              ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2)) =
        (polyCoeff (i, j, m)).1 + (polyCoeff (i, j, m)).2.1 * t +
          (polyCoeff (i, j, m)).2.2 * t ^ 2 := by
      simp only [cross2, psub, polyCoeff]; ring
    rw [hpoly] at heq0
    exact hnbad (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨(i, j, m), by
      dsimp only [badTriple]
      split_ifs with h
      · rcases h with h1 | h2 | h3 <;> contradiction
      · exact heq0⟩))

private lemma constantHolds_two : FirstSelectionConstant.ConstantHolds 2 := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := genpos_constantHolds_two ε hε
  refine ⟨max n₀ 4, fun S hS => ?_⟩
  by_cases hε_big : 1 / 27 ≤ ε
  · refine ⟨0, ?_⟩
    have hn : 0 ≤ (S.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
    have hd : (0 : ℝ) ≤ (FirstSelectionConstant.depth S 0 : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hε_big
    set n : ℕ := S.card
    have hn_ge : n₀ ≤ n := le_trans (le_max_left _ _) hS
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hS
    let eS := S.equivFin
    let x : Fin n → ℝ × ℝ := fun i => toPair (eS.symm i).1
    have hx_inj : Function.Injective x := fun i j hij => by
      apply eS.symm.injective
      ext k
      have h0 : (eS.symm i).1 0 = (eS.symm j).1 0 := congrArg Prod.fst hij
      have h1 : (eS.symm i).1 1 = (eS.symm j).1 1 := congrArg Prod.snd hij
      fin_cases k <;> assumption
    let xt : ℝ → Fin n → ℝ × ℝ := fun t i =>
      ((x i).1 + t * (i.1 : ℝ), (x i).2 + t * (i.1 : ℝ) ^ 2)
    have hpert : ∀ k : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
        Function.Injective (xt t) ∧
        ∀ i j m : Fin n, i ≠ j → i ≠ m → j ≠ m →
          cross2 (psub (xt t j) (xt t i)) (psub (xt t m) (xt t i)) ≠ 0 :=
      fun k => perturb_genpos x k
    let tk : ℕ → ℝ := fun k => Classical.choose (hpert k)
    have htk_mem : ∀ k : ℕ, tk k ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) := fun k =>
      (Classical.choose_spec (hpert k)).1
    have htk_inj : ∀ k : ℕ, Function.Injective (xt (tk k)) := fun k =>
      (Classical.choose_spec (hpert k)).2.1
    have htk_gen : ∀ (k : ℕ) (i j m : Fin n), i ≠ j → i ≠ m → j ≠ m →
        cross2 (psub (xt (tk k) j) (xt (tk k) i)) (psub (xt (tk k) m) (xt (tk k) i)) ≠ 0 :=
      fun k => (Classical.choose_spec (hpert k)).2.2
    let Tk : ℕ → Finset (ℝ × ℝ) := fun k => Finset.univ.image (xt (tk k))
    have hTk_card : ∀ k : ℕ, (Tk k).card = n := fun k => by
      dsimp only [Tk]; rw [Finset.card_image_of_injective _ (htk_inj k), Finset.card_univ,
        Fintype.card_fin]
    have hTk_gen : ∀ k : ℕ, ∀ a ∈ Tk k, ∀ b ∈ Tk k, ∀ c ∈ Tk k,
        a ≠ b → a ≠ c → b ≠ c → cross2 (psub b a) (psub c a) ≠ 0 := by
      intro k a ha b hb c hc hab hac hbc
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
      exact htk_gen k i j m (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl))
        (fun h => hbc (h ▸ rfl))
    have hqk_ex : ∀ k : ℕ, ∃ q : ℝ × ℝ, (1 / 27 - ε) * (n : ℝ) ^ 3 ≤
        (FirstSelectionConstant.depth ((Tk k).image ofPair) (ofPair q) : ℝ) := fun k => by
      have h := hn₀ (Tk k) (by rw [hTk_card k]; exact hn_ge) (hTk_gen k)
      rwa [hTk_card k] at h
    let qk : ℕ → ℝ × ℝ := fun k => Classical.choose (hqk_ex k)
    have hqk_depth : ∀ k : ℕ, (1 / 27 - ε) * (n : ℝ) ^ 3 ≤
        (FirstSelectionConstant.depth ((Tk k).image ofPair) (ofPair (qk k)) : ℝ) :=
      fun k => Classical.choose_spec (hqk_ex k)
    let R : ℝ := 1 + (∑ i : Fin n, (|(x i).1| + |(x i).2|)) + (n : ℝ) + (n : ℝ) ^ 2
    have hxt_bound : ∀ k (i : Fin n), |(xt (tk k) i).1| ≤ R ∧ |(xt (tk k) i).2| ≤ R :=
      fun k i => by
        have htk_lt1 : tk k < 1 := lt_of_lt_of_le (htk_mem k).2 (div_le_one_of_le₀
          (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by positivity))
        have htk0 : 0 < tk k := (htk_mem k).1
        have hi_lt : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
        have hi_nn : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
        have hs1 : |(x i).1| ≤ ∑ j : Fin n, (|(x j).1| + |(x j).2|) :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _))
            (Finset.single_le_sum (f := fun j : Fin n => |(x j).1| + |(x j).2|)
              (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
        have hs2 : |(x i).2| ≤ ∑ j : Fin n, (|(x j).1| + |(x j).2|) :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _))
            (Finset.single_le_sum (f := fun j : Fin n => |(x j).1| + |(x j).2|)
              (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
        refine ⟨?_, ?_⟩
        · calc |(x i).1 + tk k * (i.1 : ℝ)| ≤ |(x i).1| + |tk k * (i.1 : ℝ)| := abs_add_le _ _
            _ = |(x i).1| + tk k * (i.1 : ℝ) := by
                rw [abs_mul, abs_of_pos htk0, abs_of_nonneg hi_nn]
            _ ≤ R := by nlinarith
        · calc |(x i).2 + tk k * (i.1 : ℝ) ^ 2| ≤ |(x i).2| + |tk k * (i.1 : ℝ) ^ 2| :=
                abs_add_le _ _
            _ = |(x i).2| + tk k * (i.1 : ℝ) ^ 2 := by
                rw [abs_mul, abs_of_pos htk0, abs_of_nonneg (sq_nonneg (i.1 : ℝ))]
            _ ≤ R := by nlinarith [pow_le_pow_left₀ hi_nn hi_lt 2]
    let Hk : ℕ → Finset (Finset (Fin n)) := fun k =>
      ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun I =>
        ofPair (qk k) ∈ convexHull ℝ ((I.image fun i => ofPair (xt (tk k) i) : Finset _) : Set _)
    have hHk_card : ∀ k : ℕ, (1 / 27 - ε) * (n : ℝ) ^ 3 ≤ ((Hk k).card : ℝ) := by
      intro k
      let mapI : Finset (Fin n) → Finset (Fin 2 → ℝ) :=
        fun I => I.image fun i => ofPair (xt (tk k) i)
      have hinj_k : Function.Injective fun i => ofPair (xt (tk k) i) :=
        ofPair_injective.comp (htk_inj k)
      have hcard_eq : (Hk k).card =
          FirstSelectionConstant.depth ((Tk k).image ofPair) (ofPair (qk k)) := by
        unfold FirstSelectionConstant.depth
        refine Finset.card_bij (fun I _ => mapI I) ?_ ?_ ?_
        · intro I hI
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hI ⊢
          refine ⟨⟨?_, ?_⟩, hI.2⟩
          · intro z hz
            rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · dsimp only [mapI]
            rw [Finset.card_image_of_injective I hinj_k, hI.1.2]
        · intro I1 _ I2 _ heq
          ext i
          have hmem_iff : ∀ I : Finset (Fin n),
              ofPair (xt (tk k) i) ∈ mapI I ↔ i ∈ I := fun I => by
            dsimp only [mapI]; rw [Finset.mem_image]
            exact ⟨fun ⟨j, hj, heq'⟩ => hinj_k heq' ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
          calc i ∈ I1 ↔ ofPair (xt (tk k) i) ∈ mapI I1 := (hmem_iff I1).symm
            _ ↔ ofPair (xt (tk k) i) ∈ mapI I2 := by rw [heq]
            _ ↔ i ∈ I2 := hmem_iff I2
        · intro U hU
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
          let I := Finset.univ.filter fun i : Fin n => ofPair (xt (tk k) i) ∈ U
          have hmap : mapI I = U := by
            ext z
            dsimp only [mapI, I]
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hz
              rcases Finset.mem_image.mp (hU.1.1 hz) with ⟨p, hp, rfl⟩
              rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
              exact ⟨i, hz, rfl⟩
          refine ⟨I, ?_, hmap⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · have hinj_eq := Finset.card_image_of_injective I hinj_k
            change (mapI I).card = I.card at hinj_eq
            rw [← hinj_eq, hmap]; exact hU.1.2
          · change ofPair (qk k) ∈ convexHull ℝ (mapI I : Set _)
            rw [hmap]; exact hU.2
      rw [hcard_eq]
      exact hqk_depth k
    have hqk_in_box : ∀ k : ℕ, qk k ∈ box2 (0, 0) R := by
      intro k
      have hpos_card : 0 < (Hk k).card := by
        have hm := hHk_card k
        have hpos_lhs : 0 < (1 / 27 - ε) * (n : ℝ) ^ 3 :=
          mul_pos (by linarith) (pow_pos (by exact_mod_cast (by omega : 0 < n)) 3)
        by_contra h0
        have heq0 : (Hk k).card = 0 := by omega
        rw [heq0] at hm; norm_num at hm; linarith
      obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos_card
      rw [Finset.mem_filter] at hI
      have hsub : ((I.image fun i => ofPair (xt (tk k) i) : Finset _) : Set (Fin 2 → ℝ)) ⊆
          {z : Fin 2 → ℝ | |z 0| ≤ R ∧ |z 1| ≤ R} := by
        intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, _, rfl⟩
        exact hxt_bound k i
      have hconv_sub : convexHull ℝ ((I.image fun i => ofPair (xt (tk k) i) : Finset _) :
          Set (Fin 2 → ℝ)) ⊆ {z : Fin 2 → ℝ | |z 0| ≤ R ∧ |z 1| ≤ R} := by
        refine convexHull_min hsub ?_
        intro a ha b hb u v hu hv huv
        refine ⟨?_, ?_⟩
        · calc |u * a 0 + v * b 0| ≤ |u * a 0| + |v * b 0| := abs_add_le _ _
            _ = u * |a 0| + v * |b 0| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * R + v * R := add_le_add (mul_le_mul_of_nonneg_left ha.1 hu)
                (mul_le_mul_of_nonneg_left hb.1 hv)
            _ = R := by
                calc u * R + v * R = (u + v) * R := by ring
                  _ = R := by rw [huv, one_mul]
        · calc |u * a 1 + v * b 1| ≤ |u * a 1| + |v * b 1| := abs_add_le _ _
            _ = u * |a 1| + v * |b 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * R + v * R := add_le_add (mul_le_mul_of_nonneg_left ha.2 hu)
                (mul_le_mul_of_nonneg_left hb.2 hv)
            _ = R := by
                calc u * R + v * R = (u + v) * R := by ring
                  _ = R := by rw [huv, one_mul]
      have hqin := hconv_sub hI.2
      simp only [Set.mem_ofPred_eq, ofPair, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
        at hqin
      simp only [box2, Set.mem_prod, Set.mem_Icc, zero_sub, zero_add]
      exact ⟨abs_le.mp hqin.1, abs_le.mp hqin.2⟩
    obtain ⟨H, hH_inf⟩ := Finite.exists_infinite_fiber Hk
    have hH_sub_exist : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ m, Hk (g m) = H := by
      have hH_step : ∀ m : ℕ, ∃ k > m, Hk k = H := by
        intro m
        by_contra hnone; push Not at hnone
        have hsub_rk : (Hk ⁻¹' {H}) ⊆ ↑(Finset.range (m + 1)) := by
          intro k hk
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hk
          by_contra hnr
          rw [Finset.mem_coe, Finset.mem_range] at hnr
          exact hnone k (by omega) hk
        exact (Set.infinite_coe_iff.mp hH_inf) ((Finset.finite_toSet _).subset hsub_rk)
      let g : ℕ → ℕ := Nat.rec (Classical.choose (hH_step 0))
        (fun _ prev => Classical.choose (hH_step prev))
      refine ⟨g, strictMono_nat_of_lt_succ fun m => (Classical.choose_spec (hH_step (g m))).1, ?_⟩
      intro m; cases m with
      | zero => exact (Classical.choose_spec (hH_step 0)).2
      | succ k => exact (Classical.choose_spec (hH_step (g k))).2
    obtain ⟨g, hg_mono, hg_eq⟩ := hH_sub_exist
    have hK_cpt : IsCompact (box2 (0, 0) R) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨qstar, _, φ, hφ_mono, hφ_lim⟩ :=
      hK_cpt.tendsto_subseq (fun m => hqk_in_box (g m))
    have ht_zero : Tendsto (fun m => tk (g (φ m))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
      · intro m; exact (htk_mem _).1.le
      · intro m
        have hle_k : m ≤ g (φ m) := le_trans (hφ_mono.id_le m) (hg_mono.id_le (φ m))
        have hle_r : ((m : ℝ) + 1) ≤ ((g (φ m) : ℝ) + 1) := by
          exact_mod_cast Nat.succ_le_succ hle_k
        exact le_trans (htk_mem _).2.le (one_div_le_one_div_of_le (by positivity) hle_r)
    have hH_mem : ∀ I ∈ H, ofPair qstar ∈
        convexHull ℝ ((I.image fun i => ofPair (x i) : Finset (Fin 2 → ℝ)) :
          Set (Fin 2 → ℝ)) := by
      intro I hI
      have hI_hk0 : I ∈ Hk (g (φ 0)) := by rw [hg_eq]; exact hI
      have hI_card : I.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI_hk0).1).2
      obtain ⟨i0, i1, i2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hI_card
      let idx : Fin 3 → Fin n := fun j => match j.1 with | 0 => i0 | 1 => i1 | _ => i2
      have hmem_m : ∀ m : ℕ, ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ ∑ j, w j = 1 ∧
          ∑ j, w j • ofPair (xt (tk (g (φ m))) (idx j)) = ofPair (qk (g (φ m))) := by
        intro m
        have hI_m : {i0, i1, i2} ∈ Hk (g (φ m)) := by rw [hg_eq]; exact hI
        have hcov := (Finset.mem_filter.mp hI_m).2
        rw [Finset.convexHull_eq] at hcov
        rcases hcov with ⟨w, hw0, hw1, hcm⟩
        let T_m := ({i0, i1, i2} : Finset (Fin n)).image fun i => ofPair (xt (tk (g (φ m))) i)
        let p0 := ofPair (xt (tk (g (φ m))) i0)
        let p1 := ofPair (xt (tk (g (φ m))) i1)
        let p2 := ofPair (xt (tk (g (φ m))) i2)
        have hinj_m : Function.Injective fun i => ofPair (xt (tk (g (φ m))) i) :=
          ofPair_injective.comp (htk_inj _)
        have hp01 : p0 ≠ p1 := fun h => h01 (hinj_m h)
        have hp02 : p0 ≠ p2 := fun h => h02 (hinj_m h)
        have hp12 : p1 ≠ p2 := fun h => h12 (hinj_m h)
        have hTm : T_m = {p0, p1, p2} := by
          dsimp only [T_m, p0, p1, p2]; simp
        have hsum_eq : ∀ f : (Fin 2 → ℝ) → ℝ, ∑ y ∈ T_m, f y = f p0 + f p1 + f p2 := fun f => by
          rw [hTm, Finset.sum_insert (by simp [hp01, hp02]), Finset.sum_pair hp12]; ring
        have hsum_eqV : ∀ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
            ∑ y ∈ T_m, f y = f p0 + f p1 + f p2 := fun f => by
          rw [hTm, Finset.sum_insert (by simp [hp01, hp02]), Finset.sum_pair hp12]; abel
        have hp0m : p0 ∈ T_m := hTm ▸ Finset.mem_insert_self _ _
        have hp1m : p1 ∈ T_m := hTm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hp2m : p2 ∈ T_m :=
          hTm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hw_sum : w p0 + w p1 + w p2 = 1 := by rw [← hsum_eq w]; exact hw1
        have hw0' : 0 ≤ w p0 := hw0 p0 hp0m
        have hw1' : 0 ≤ w p1 := hw0 p1 hp1m
        have hw2' : 0 ≤ w p2 := hw0 p2 hp2m
        let wf : Fin 3 → ℝ := fun j => match j.1 with | 0 => w p0 | 1 => w p1 | _ => w p2
        refine ⟨wf, ?_, ?_, ?_⟩
        · intro j; fin_cases j
          · exact ⟨hw0', by change w p0 ≤ 1; linarith⟩
          · exact ⟨hw1', by change w p1 ≤ 1; linarith⟩
          · exact ⟨hw2', by change w p2 ≤ 1; linarith⟩
        · simpa [Fin.sum_univ_three, wf] using hw_sum
        · have hce := hcm
          rw [Finset.centerMass, hw1, inv_one, one_smul] at hce
          simp only [id_eq] at hce
          rw [hsum_eqV] at hce
          simpa [Fin.sum_univ_three, wf, idx, p0, p1, p2, add_assoc] using hce
      let wm : ℕ → Fin 3 → ℝ := fun m => Classical.choose (hmem_m m)
      have hwm_mem : ∀ m, wm m ∈ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 :=
        fun m j _ => (Classical.choose_spec (hmem_m m)).1 j
      have hwm_sum : ∀ m, ∑ j : Fin 3, wm m j = 1 := fun m =>
        (Classical.choose_spec (hmem_m m)).2.1
      have hwm_pt : ∀ m, ∑ j : Fin 3, wm m j • ofPair (xt (tk (g (φ m))) (idx j)) =
          ofPair (qk (g (φ m))) := fun m => (Classical.choose_spec (hmem_m m)).2.2
      have hW_cpt : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨wstar, hwstar_mem, ψ, hψ_mono, hψ_lim⟩ := hW_cpt.tendsto_subseq hwm_mem
      have hlim_sum : ∑ j : Fin 3, wstar j = 1 := by
        have hcomp : ∀ j : Fin 3, Tendsto (fun r => wm (ψ r) j) atTop (𝓝 (wstar j)) := fun j =>
          (continuous_apply j).continuousAt.tendsto.comp hψ_lim
        have htend : Tendsto (fun r => ∑ j : Fin 3, wm (ψ r) j) atTop
            (𝓝 (∑ j : Fin 3, wstar j)) := by
          simp_rw [Fin.sum_univ_three]
          exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
        have hconst : (fun r => ∑ j : Fin 3, wm (ψ r) j) = fun _ => (1 : ℝ) := funext fun r =>
          hwm_sum (ψ r)
        rw [hconst] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      have hof_cont : Continuous ofPair := continuous_pi fun i => by
        dsimp only [ofPair]; split_ifs
        · exact continuous_fst
        · exact continuous_snd
      have hlim_q : Tendsto (fun r => ofPair (qk (g (φ (ψ r))))) atTop (𝓝 (ofPair qstar)) :=
        (hof_cont.continuousAt.tendsto.comp hφ_lim).comp hψ_mono.tendsto_atTop
      have hlim_lhs : Tendsto
          (fun r => ∑ j : Fin 3, wm (ψ r) j • ofPair (xt (tk (g (φ (ψ r)))) (idx j)))
          atTop (𝓝 (∑ j : Fin 3, wstar j • ofPair (x (idx j)))) := by
        have hterm : ∀ j : Fin 3,
            Tendsto (fun r => wm (ψ r) j • ofPair (xt (tk (g (φ (ψ r)))) (idx j)))
              atTop (𝓝 (wstar j • ofPair (x (idx j)))) := fun j => by
          have hwj : Tendsto (fun r => wm (ψ r) j) atTop (𝓝 (wstar j)) :=
            (continuous_apply j).continuousAt.tendsto.comp hψ_lim
          have htk_sub : Tendsto (fun r => tk (g (φ (ψ r)))) atTop (𝓝 0) :=
            ht_zero.comp hψ_mono.tendsto_atTop
          have hptj : Tendsto (fun r => ofPair (xt (tk (g (φ (ψ r)))) (idx j))) atTop
              (𝓝 (ofPair (x (idx j)))) := by
            have hpair : Tendsto (fun r => xt (tk (g (φ (ψ r)))) (idx j)) atTop
                (𝓝 (x (idx j))) := by
              have hc1 : Continuous fun t : ℝ =>
                  ((x (idx j)).1 + t * ((idx j).1 : ℝ),
                    (x (idx j)).2 + t * ((idx j).1 : ℝ) ^ 2) :=
                (continuous_const.add (continuous_id.mul continuous_const)).prodMk
                  (continuous_const.add (continuous_id.mul continuous_const))
              have h0eq : ((x (idx j)).1 + 0 * ((idx j).1 : ℝ),
                  (x (idx j)).2 + 0 * ((idx j).1 : ℝ) ^ 2) = x (idx j) := by
                ext <;> simp
              simpa [Function.comp_def, xt, h0eq] using hc1.continuousAt.tendsto.comp htk_sub
            exact hof_cont.continuousAt.tendsto.comp hpair
          exact hwj.smul hptj
        simp_rw [Fin.sum_univ_three]
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      have heq_sub :
          (fun r => ∑ j : Fin 3, wm (ψ r) j • ofPair (xt (tk (g (φ (ψ r)))) (idx j))) =
          (fun r => ofPair (qk (g (φ (ψ r))))) := funext fun r => hwm_pt (ψ r)
      rw [heq_sub] at hlim_lhs
      have h_eq_final : ∑ j : Fin 3, wstar j • ofPair (x (idx j)) = ofPair qstar :=
        tendsto_nhds_unique hlim_lhs hlim_q
      refine mem_convexHull_of_exists_fintype wstar (fun j => ofPair (x (idx j)))
        (fun j => (hwstar_mem j (Set.mem_univ _)).1) hlim_sum ?_ h_eq_final
      intro j
      refine Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_)
      fin_cases j <;> simp [idx]
    refine ⟨ofPair qstar, ?_⟩
    let mapS : Finset (Fin n) → Finset (Fin 2 → ℝ) := fun I => I.image fun i => ofPair (x i)
    have hsub_fin : H.image mapS ⊆ (S.powersetCard 3).filter
        (fun T => ofPair qstar ∈ convexHull ℝ (T : Set (Fin 2 → ℝ))) := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨I, hIH, rfl⟩
      have hI_hk0 : I ∈ Hk (g (φ 0)) := by rw [hg_eq]; exact hIH
      have hI_p := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI_hk0).1
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, hH_mem I hIH⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        have hx_eq : ofPair (x i) = (eS.symm i).1 := ofPair_toPair (eS.symm i).1
        rw [hx_eq]; exact (eS.symm i).2
      · dsimp only [mapS]
        have hinj_x : Function.Injective fun i => ofPair (x i) := ofPair_injective.comp hx_inj
        rw [Finset.card_image_of_injective I hinj_x, hI_p.2]
    have hcard_map : H.card = (H.image mapS).card :=
      (Finset.card_image_of_injOn fun I1 _ I2 _ heq => by
      have hinj_x : Function.Injective fun i => ofPair (x i) := ofPair_injective.comp hx_inj
      ext i
      have hmem_iff : ∀ I : Finset (Fin n), ofPair (x i) ∈ mapS I ↔ i ∈ I := fun I => by
        dsimp only [mapS]; rw [Finset.mem_image]
        exact ⟨fun ⟨j, hj, heq'⟩ => hinj_x heq' ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      calc i ∈ I1 ↔ ofPair (x i) ∈ mapS I1 := (hmem_iff I1).symm
        _ ↔ ofPair (x i) ∈ mapS I2 := by rw [heq]
        _ ↔ i ∈ I2 := hmem_iff I2).symm
    have hle_depth : H.card ≤ FirstSelectionConstant.depth S (ofPair qstar) := by
      rw [hcard_map]
      exact Finset.card_le_card hsub_fin
    have hH_card_eq : H.card = (Hk (g 0)).card := by rw [hg_eq]
    have hbound_k0 := hHk_card (g 0)
    have hcast_le : (H.card : ℝ) ≤ (FirstSelectionConstant.depth S (ofPair qstar) : ℝ) := by
      exact_mod_cast hle_depth
    have hcast_eq : (H.card : ℝ) = ((Hk (g 0)).card : ℝ) := by exact_mod_cast hH_card_eq
    linarith

end CSHR0040Proof

theorem BR.solution : Boundless.Problems.Curated.FirstSelectionConstant.LowDim := by
  intro d hd1 hd2
  interval_cases d
  · exact CSHR0040Proof.constantHolds_one
  · exact CSHR0040Proof.constantHolds_two
