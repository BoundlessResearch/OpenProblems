import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Boundless.Problems.Curated.SimplexwiseDistanceCompleteness




open scoped RealInnerProductSpace BigOperators
namespace SDDGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype κ]

noncomputable def comb (a : κ → E) (c : κ → ℝ) : E := ∑ j, c j • a j

theorem comb_inner_eq (a b : κ → E) (h : ∀ i j, ⟪a i, a j⟫ =⟪b i, b j⟫ )
    (c d : κ → ℝ) :
    ⟪comb a c, comb a d⟫ =⟪comb b c, comb b d⟫  := by
  simp only [comb,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

theorem inner_comb_eq (a b : κ → E) (x y : E)
    (h : ∀ j, ⟪x, a j⟫ =⟪y, b j⟫ ) (c : κ → ℝ) :
    ⟪x, comb a c⟫ =⟪y, comb b c⟫  := by
  simp only [comb,inner_sum,real_inner_smul_right,h]

/-- Anchors lie in a common supporting hyperplane. The original point residuals
    all point in the same normal direction; any other realization of the same
    anchor distances can only increase the pairwise distances. -/
theorem one_side_comparison
    (X Y : ι → E) (a b : κ → E) (c : ι → κ → ℝ)
    (l : ι → ℝ) (w : E)
    (ha : ∀ i j, ⟪a i, a j⟫  = ⟪b i, b j⟫ )
    (hn : ∀ p, ‖X p‖^2 = ‖Y p‖^2)
    (hcross : ∀ p j, ⟪X p, a j⟫  = ⟪Y p, b j⟫ )
    (hc : ∀ p, X p = comb a (c p) + l p • w)
    (hl : ∀ p, 0 ≤ l p)
    (hw : ∀ j, ⟪w, a j⟫  = 0) :
    ∀ p q, ‖X p-X q‖^2 ≤ ‖Y p-Y q‖^2 := by
  let U := fun p => comb a (c p)
  let V := fun p => comb b (c p)
  let Z := fun p => Y p - V p
  have hwU : ∀ p, ⟪w, U p⟫ =0 := by
    intro p
    simp [U,comb,inner_sum,real_inner_smul_right,hw]
  have hUV : ∀ p q, ⟪U p, U q⟫ =⟪V p, V q⟫  :=
    fun p q => comb_inner_eq a b ha (c p) (c q)
  have hXU : ∀ p q, ⟪X p, U q⟫ =⟪U p, U q⟫  := by
    intro p q
    rw [hc p]
    change ⟪U p + l p • w, U q⟫ =_
    simp [inner_add_left,real_inner_smul_left,hwU]
  have hYV : ∀ p q, ⟪Y p, V q⟫ =⟪U p, U q⟫  := by
    intro p q
    exact (inner_comb_eq a b (X p) (Y p) (hcross p) (c q)).symm.trans (hXU p q)
  have hZ : ∀ p q, ⟪Z p, Z q⟫ =⟪Y p, Y q⟫ -⟪U p, U q⟫  := by
    intro p q
    dsimp [Z]
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hYV p q,real_inner_comm (Y q) (V p),
      hYV q p,← hUV p q,real_inner_comm (U p) (U q)]
    ring
  have hXX : ∀ p q, ⟪X p, X q⟫ =⟪U p, U q⟫ +l p*l q*‖w‖^2 := by
    intro p q
    rw [hc p,hc q]
    change ⟪U p+l p • w, U q+l q • w⟫ =_
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      hwU q,real_inner_comm w (U p),hwU p,real_inner_self_eq_norm_sq]
    ring
  have hzsq : ∀ p, ‖Z p‖^2=(l p*‖w‖)^2 := by
    intro p
    rw [← real_inner_self_eq_norm_sq,hZ p p,real_inner_self_eq_norm_sq,← hn p,
      ← real_inner_self_eq_norm_sq,hXX p p]
    ring
  have hzNorm : ∀ p, ‖Z p‖=l p*‖w‖ := by
    intro p
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hl p) (norm_nonneg _))).mp (hzsq p)
  intro p q
  have hcs := real_inner_le_norm (Z p) (Z q)
  rw [hzNorm p,hzNorm q,hZ p q] at hcs
  have hxy : ⟪Y p, Y q⟫ ≤⟪X p, X q⟫  := by
    rw [hXX p q]
    nlinarith
  rw [norm_sub_sq_real,norm_sub_sq_real,hn p,hn q]
  linarith

/-- Gram entries of centered vectors are fixed by pairwise distances to the
    common base and the anchor. -/
theorem inner_from_norms {x y u v : E} (hx : ‖x‖^2=‖y‖^2)
    (hu : ‖u‖^2=‖v‖^2) (hxu : ‖x-u‖^2=‖y-v‖^2) :
    ⟪x, u⟫ =⟪y, v⟫  := by
  rw [norm_sub_sq_real,norm_sub_sq_real,hx,hu] at hxu
  linarith

end SDDGeom


open scoped RealInnerProductSpace BigOperators
open Module Submodule
namespace SDDGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def IsSupport (C : ι → E) (p : ι) (w : E) : Prop :=
  w ≠ 0 ∧ ∀ q, 0 ≤ ⟪w,C q-C p⟫

noncomputable def active (C : ι → E) (p : ι) (w : E) : Finset ι := by
  classical
  exact Finset.univ.filter (fun q => ⟪w,C q-C p⟫ = 0)

theorem mem_active (C : ι → E) (p q : ι) (w : E) :
    q ∈ active C p w ↔ ⟪w,C q-C p⟫ = 0 := by
  classical
  simp [active]

noncomputable def faceSpan (C : ι → E) (p : ι) (w : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun q : active C p w => C q.val-C p))

theorem normal_mem_orth (C : ι → E) (p : ι) (w : E) :
    w ∈ (faceSpan C p w)ᗮ := by
  classical
  have hle : faceSpan C p w ≤ (ℝ ∙ w)ᗮ := by
    apply Submodule.span_le.mpr
    rintro x ⟨q,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ((mem_active C p q.val w).mp q.property)
  rw [Submodule.mem_orthogonal']
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hx)

theorem support_exists (C : ι → E) : ∃ p w, IsSupport C p w := by
  obtain ⟨w,hw⟩ := exists_ne (0:E)
  obtain ⟨p,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun q => ⟪w,C q⟫) Finset.univ_nonempty
  refine ⟨p,w,hw,fun q => ?_⟩
  rw [inner_sub_right]
  exact sub_nonneg.mpr (hmin q (Finset.mem_univ _))

theorem maximal_support (C : ι → E) :
    ∃ p w, IsSupport C p w ∧
      ∀ p' w', IsSupport C p' w' → (active C p' w').card ≤ (active C p w).card := by
  classical
  let P : Nat → Prop := fun k => ∃ p w, IsSupport C p w ∧ (active C p w).card = k
  obtain ⟨p,w,hs⟩ := support_exists C
  have hh : P (active C p w).card := ⟨p,w,hs,rfl⟩
  obtain ⟨p',w',hs',he⟩ := Nat.findGreatest_spec (Finset.card_le_univ (active C p w)) hh
  refine ⟨p',w',hs',fun q v h => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (Finset.card_le_univ (active C q v)) (show P (active C q v).card from ⟨q,v,h,rfl⟩)

/-- At a maximal supporting face, either every point lies in that face, or its
    orthogonal complement is one-dimensional. Rotation keeps the old face and
    acquires a new point, contradicting maximality if two normal directions exist. -/
theorem supporting_face (C : ι → E) :
    ∃ p w, IsSupport C p w ∧
      (∀ q, q ∈ active C p w) ∨
      (IsSupport C p w ∧ (faceSpan C p w)ᗮ = ℝ ∙ w) := by
  classical
  obtain ⟨p,w,hs,hmax⟩ := maximal_support C
  refine ⟨p,w,?_⟩
  by_cases hall : ∀ q, q ∈ active C p w
  · exact Or.inl ⟨hs,hall⟩
  · right
    refine ⟨hs,?_⟩
    let K := faceSpan C p w
    have hwK : w ∈ Kᗮ := normal_mem_orth C p w
    have hspan : ℝ ∙ w ≤ Kᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr hwK
    by_contra hne
    have hlt : ℝ ∙ w < Kᗮ := lt_of_le_of_ne hspan (Ne.symm hne)
    obtain ⟨z,hz,hzn⟩ := IsConcreteLE.exists_of_lt hlt
    push Not at hall
    obtain ⟨q,hq⟩ := hall
    have hqpos : 0 < ⟪w,C q-C p⟫ := lt_of_le_of_ne (hs.2 q) (by
      intro he
      exact hq ((mem_active C p q w).mpr he.symm))
    let v := z - ((⟪z,C q-C p⟫+1)/⟪w,C q-C p⟫) • w
    have hvK : v ∈ Kᗮ := Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hwK)
    have hvn : v ∉ ℝ ∙ w := by
      intro hv
      apply hzn
      have he : v+((⟪z,C q-C p⟫+1)/⟪w,C q-C p⟫) • w = z := by simp [v]
      rw [← he]
      exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
    have hvq : ⟪v,C q-C p⟫ < 0 := by
      dsimp [v]
      rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ (ne_of_gt hqpos)]
      linarith
    let B : Finset ι := Finset.univ.filter (fun j => ⟪v,C j-C p⟫ < 0)
    have hB : B.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvq⟩⟩
    let ratio := fun j => ⟪w,C j-C p⟫ / (-⟪v,C j-C p⟫)
    obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image B ratio hB
    let δ := ratio r
    have hneg : ∀ j ∈ B, ⟪v,C j-C p⟫ < 0 := by intro j hj; exact (Finset.mem_filter.mp hj).2
    have hactiveV : ∀ j ∈ active C p w, ⟪v,C j-C p⟫=0 := by
      intro j hj
      apply Submodule.inner_left_of_mem_orthogonal _ hvK
      exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    have hrnot : r ∉ active C p w := by
      intro hj
      have hzero := hactiveV r hj
      linarith [hneg r hr]
    have hrpos : 0 < ⟪w,C r-C p⟫ := lt_of_le_of_ne (hs.2 r) (by
      intro he
      exact hrnot ((mem_active C p r w).mpr he.symm))
    have hδ : 0 < δ := div_pos hrpos (by linarith [hneg r hr])
    let wn := w+δ • v
    have hwn : wn ≠ 0 := by
      intro he
      apply hvn
      have he' : δ • v = -w := eq_neg_of_add_eq_zero_left (by simpa [wn,add_comm] using he)
      have hmul : δ⁻¹ • (δ • v) = v := by simp [smul_smul,inv_mul_cancel₀ (ne_of_gt hδ)]
      rw [← hmul,he']
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self w))
    have hsn : IsSupport C p wn := by
      refine ⟨hwn,fun j => ?_⟩
      change 0 ≤ ⟪w+δ • v,C j-C p⟫
      rw [inner_add_left,real_inner_smul_left]
      by_cases hj : j ∈ B
      · have hb := hmin j hj
        change δ ≤ ⟪w,C j-C p⟫ / -⟪v,C j-C p⟫ at hb
        have hmul := (le_div_iff₀ (by linarith [hneg j hj] : 0 < -⟪v,C j-C p⟫)).mp hb
        linarith
      · have hn : 0 ≤ ⟪v,C j-C p⟫ := by
          by_contra h'
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h'⟩)
        exact add_nonneg (hs.2 j) (mul_nonneg (le_of_lt hδ) hn)
    have hin : active C p w ⊆ active C p wn := by
      intro j hj
      apply (mem_active C p j wn).mpr
      change ⟪w+δ • v,C j-C p⟫=0
      rw [inner_add_left,real_inner_smul_left,(mem_active C p j w).mp hj,hactiveV j hj,mul_zero,add_zero]
    have hrnew : r ∈ active C p wn := by
      apply (mem_active C p r wn).mpr
      change ⟪w+δ • v,C r-C p⟫=0
      rw [inner_add_left,real_inner_smul_left]
      have hm : δ * (-⟪v,C r-C p⟫) = ⟪w,C r-C p⟫ :=
        div_mul_cancel₀ _ (ne_of_gt (by linarith [hneg r hr] : 0 < -⟪v,C r-C p⟫))
      linarith
    have hstrict : active C p w ⊂ active C p wn :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hin,fun he => hrnot (he.symm ▸ hrnew)⟩
    exact (not_lt_of_ge (hmax p wn hsn)) (Finset.card_lt_card hstrict)

end SDDGeom


open scoped RealInnerProductSpace BigOperators
open Module Submodule
namespace SDDGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Anchors on a maximal supporting face of a finite cloud. The cloud need not
    have full affine dimension. Padding anchors is always possible when m>D. -/
theorem good_anchors (C : ι → E) (D : Nat) (hd : finrank ℝ E = D)
    (hm : D < Fintype.card ι) :
    ∃ (A : Fin D → ι) (b : Fin D) (c : ι → Fin D → ℝ) (l : ι → ℝ) (w : E),
      Function.Injective A ∧ (∀ p, 0 ≤ l p) ∧
      (∀ j, ⟪w,C (A j)-C (A b)⟫=0) ∧
      (∀ p, C p-C (A b) = comb (fun j => C (A j)-C (A b)) (c p) + l p • w) := by
  classical
  obtain ⟨p,w,h⟩ := supporting_face C
  have hs : IsSupport C p w := h.elim And.left And.left
  let K := faceSpan C p w
  let T := active C p w
  let v : T → E := fun i => C i.val-C p
  have hK : Submodule.span ℝ (Set.range v) = K := rfl
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℝ v
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hsp' : Submodule.span ℝ (Set.range (v ∘ a)) = K := hsp.trans hK
  have hcard : Fintype.card κ = finrank ℝ K := by rw [← hsp',finrank_span_eq_card hli]
  let B : Finset ι := Finset.univ.image (fun j : κ => (a j).val)
  have hBcard : B.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ (fun x y he => ha (Subtype.ext he)),Finset.card_univ]
  have hB : B ⊆ T := by
    intro j hj
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hj
    exact (a q).property
  have hpnot : p ∉ B := by
    intro hp
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hp
    have he' := hli.ne_zero j
    change C (a j).val-C p ≠ 0 at he'
    rw [he,sub_self] at he'
    exact he' rfl
  have hpT : p ∈ T := (mem_active C p p w).mpr (by simp)
  let B' := insert p B
  have hB'T : B' ⊆ T := Finset.insert_subset hpT hB
  have hB'card : B'.card = finrank ℝ K+1 := by
    rw [Finset.card_insert_of_notMem hpnot,hBcard,hcard]
  have hwK : w ∈ Kᗮ := normal_mem_orth C p w
  have hspan : ℝ ∙ w ≤ Kᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr hwK
  have hrank := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hs.1] at hrank
  have hdim := K.finrank_add_finrank_orthogonal
  rw [hd] at hdim
  have hB'le : B'.card ≤ D := by omega
  have hTcard : D ≤ T.card := by
    rcases h with ⟨_,hall⟩|⟨_,he⟩
    · have hTu : T = Finset.univ := by ext j; simp [T,hall]
      rw [hTu,Finset.card_univ]
      omega
    · change Kᗮ = ℝ ∙ w at he
      rw [he,finrank_span_singleton hs.1] at hdim
      exact (show D=B'.card by omega) ▸ Finset.card_le_card hB'T
  obtain ⟨S,hBS,hST,hScard⟩ := Finset.exists_subsuperset_card_eq hB'T hB'le hTcard
  let e := S.equivFinOfCardEq hScard
  let A : Fin D → ι := fun j => (e.symm j).val
  have hpS : p ∈ S := hBS (Finset.mem_insert_self _ _)
  let b := e ⟨p,hpS⟩
  have hb : A b=p := by simp [A,b]
  let a' : Fin D → E := fun j => C (A j)-C p
  have hAK : Submodule.span ℝ (Set.range a') = K := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨A j,hST (e.symm j).property⟩,rfl⟩
    · rw [← hsp']
      apply Submodule.span_mono
      rintro x ⟨j,rfl⟩
      have hAj : (a j).val ∈ S := hBS (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      exact ⟨e ⟨(a j).val,hAj⟩,by simp [a',A,v,Function.comp_def]⟩
  have hdecomp : ∀ q : ι, ∃ (c : Fin D → ℝ) (z : ℝ), 0 ≤ z ∧
      C q-C p = comb a' c + z • w := by
    intro q
    let u := K.starProjection (C q-C p)
    have hu : u ∈ K := K.starProjection_apply_mem _
    have hr : C q-C p-u ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
    have huu : u ∈ Submodule.span ℝ (Set.range a') := hAK ▸ hu
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huu
    have hc' : comb a' c = u := hc
    rcases h with ⟨_,hall⟩|⟨_,he⟩
    · have hmem : C q-C p ∈ K := Submodule.subset_span ⟨⟨q,hall q⟩,rfl⟩
      have hproj : u=C q-C p := by
        exact K.eq_starProjection_of_mem_orthogonal hmem (by rw [sub_self]; exact Submodule.zero_mem _)
      exact ⟨c,0,le_rfl,by rw [hc',hproj,zero_smul,add_zero]⟩
    · change Kᗮ = ℝ ∙ w at he
      rw [he] at hr
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hr
      have hU : ⟪w,u⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hu hwK
      have hpos := hs.2 q
      rw [inner_sub_right] at hpos
      have hinner := congrArg (fun x : E => ⟪w,x⟫) hz
      simp only [real_inner_smul_right,inner_sub_right,hU,sub_zero,real_inner_self_eq_norm_sq] at hinner
      have hposw : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hs.1)
      have hzpos : 0 ≤ z := by
        by_contra hn
        have hh := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hposw
        linarith
      refine ⟨c,z,hzpos,?_⟩
      rw [hc',hz]
      abel
  choose c l hcpos hc using hdecomp
  refine ⟨A,b,c,l,w,fun x y he => e.symm.injective (Subtype.ext he),hcpos,?_,?_⟩
  · intro j
    rw [hb]
    exact (mem_active C p (A j) w).mp (hST (e.symm j).property)
  · intro q
    simpa [hb,a'] using hc q

end SDDGeom


open scoped BigOperators RealInnerProductSpace
open Boundless.Problems.Curated.SimplexwiseDistanceCompleteness

namespace SDDGeom

noncomputable def sqdist {n : Nat} (x y : Fin n → ℝ) : ℝ := (dist2 x y)^2

theorem dist2_nonneg {n : Nat} (x y : Fin n → ℝ) : 0≤dist2 x y :=
  Real.sqrt_nonneg _

theorem sqdist_comm {n : Nat} (x y : Fin n → ℝ) : sqdist x y = sqdist y x := by
  unfold sqdist dist2
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def enumSet {m h : Nat} (S : Finset (Fin m)) (hc : S.card=h) : Fin h → Fin m :=
  fun a => (S.equivFinOfCardEq hc).symm a |>.val

theorem enumSet_correct {m h : Nat} (S : Finset (Fin m)) (hc : S.card=h) :
    Enumerates S (enumSet S hc) := by
  constructor
  · intro a b he
    exact (S.equivFinOfCardEq hc).symm.injective (Subtype.ext he)
  · intro i
    constructor
    · intro hi
      exact ⟨S.equivFinOfCardEq hc ⟨i,hi⟩,by simp [enumSet]⟩
    · rintro ⟨a,rfl⟩
      exact ((S.equivFinOfCardEq hc).symm a).property

/-- The rooted equality preserves all distances from vertices to anchors,
    including those where the vertex itself is an anchor. -/
theorem rdd_cross {m n h : Nat} {C₁ C₂ : Fin m → Fin n → ℝ} {A B : Fin h → Fin m}
    (H : RDDEq C₁ C₂ A B) :
    ∃ (ξ : Equiv.Perm (Fin h)) (τ : Equiv.Perm (Fin m)),
      (∀ a, τ (A a)=B (ξ a)) ∧
      ∀ p a, dist2 (C₁ p) (C₁ (A a)) = dist2 (C₂ (τ p)) (C₂ (τ (A a))) := by
  obtain ⟨ξ,τ,hξ,hτ,hmap,hin,hout⟩ := H
  let e := Equiv.ofBijective ξ hξ
  let f := Equiv.ofBijective τ hτ
  refine ⟨e,f,hmap,fun p a => ?_⟩
  by_cases he : ∃ b, p=A b
  · obtain ⟨b,rfl⟩ := he
    change dist2 (C₁ (A b)) (C₁ (A a))=dist2 (C₂ (τ (A b))) (C₂ (τ (A a)))
    rw [hmap b,hmap a]
    exact hin b a
  · have hh : ∀ b, p≠A b := fun b he' => he ⟨b,he'⟩
    change _ = dist2 (C₂ (τ p)) (C₂ (τ (A a)))
    rw [hmap a]
    exact hout p hh a

noncomputable def anchorCost {m n : Nat} (C : Fin m → Fin n → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ i ∈ S, ∑ j : Fin m, sqdist (C j) (C i)

theorem anchorCost_enum {m n h : Nat} (C : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (A : Fin h → Fin m) (he : Enumerates S A) :
    anchorCost C S = ∑ a : Fin h, ∑ j : Fin m, sqdist (C j) (C (A a)) := by
  symm
  unfold anchorCost
  apply Finset.sum_bij (fun a _ => A a)
  · intro a _
    exact (he.2 _).mpr ⟨a,rfl⟩
  · intro a ha b hb heq
    exact he.1 heq
  · intro i hi
    obtain ⟨a,ha⟩ := (he.2 _).mp hi
    exact ⟨a,Finset.mem_univ _,ha⟩
  · intro _ _
    rfl

theorem rdd_cost {m n h : Nat} {C₁ C₂ : Fin m → Fin n → ℝ}
    {S T : Finset (Fin m)} {A B : Fin h → Fin m}
    (hA : Enumerates S A) (hB : Enumerates T B) (h : RDDEq C₁ C₂ A B) :
    anchorCost C₁ S = anchorCost C₂ T := by
  obtain ⟨ξ,τ,hmap,hcross⟩ := rdd_cross h
  rw [anchorCost_enum C₁ S A hA,anchorCost_enum C₂ T B hB]
  apply Fintype.sum_equiv ξ
  intro a
  apply Fintype.sum_equiv τ
  intro p
  unfold sqdist
  rw [← hmap a, hcross p a]

/-- Equal SDD implies equality of the total anchor cost over all h-subsets. -/
theorem sdd_cost_sum {m n h : Nat} {C₁ C₂ : Fin m → Fin n → ℝ} (hsdd : SDDEq h C₁ C₂) :
    (∑ S ∈ Finset.univ.powersetCard h, anchorCost C₁ S) =
      ∑ S ∈ Finset.univ.powersetCard h, anchorCost C₂ S := by
  classical
  let Sub := {S : Finset (Fin m) // S.card=h}
  letI : Fintype Sub := Fintype.ofFinite Sub
  obtain ⟨Φ,hΦ,hr⟩ := hsdd
  let e : Sub ≃ Sub := Equiv.ofBijective Φ hΦ
  have hsum (C : Fin m → Fin n → ℝ) :
      (∑ S : Sub, anchorCost C S.val) = ∑ S ∈ Finset.univ.powersetCard h, anchorCost C S := by
    apply Finset.sum_bij (fun (S : Sub) _ => S.val)
    · intro S _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,S.property⟩
    · intro S _ T _ heq
      exact Subtype.ext heq
    · intro S hS
      exact ⟨⟨S,(Finset.mem_powersetCard.mp hS).2⟩,Finset.mem_univ _,rfl⟩
    · intro _ _
      rfl
  rw [← hsum C₁,← hsum C₂]
  apply Fintype.sum_equiv e
  intro S
  let A := enumSet S.val S.property
  let B := enumSet (Φ S).val (Φ S).property
  have hA := enumSet_correct S.val S.property
  have hB := enumSet_correct (Φ S).val (Φ S).property
  exact rdd_cost hA hB (hr S A B hA hB)

theorem double_count_anchor {m n h : Nat} (C : Fin m → Fin n → ℝ) (hh : 1≤h) :
    (∑ S ∈ Finset.univ.powersetCard h, anchorCost C S) =
      (Nat.choose (m-1) (h-1) : ℝ) * (∑ i : Fin m, ∑ j : Fin m, sqdist (C j) (C i)) := by
  classical
  let f := fun i : Fin m => ∑ j : Fin m, sqdist (C j) (C i)
  let F := (Finset.univ : Finset (Fin m)).powersetCard h
  change (∑ S ∈ F, ∑ i ∈ S, f i) = _
  have hf (S : Finset (Fin m)) : ∑ i ∈ S, f i =
      ∑ i : Fin m, if i ∈ S then f i else 0 := by
    have he : Finset.univ.filter (fun i => i∈S) = S := by ext i; simp
    rw [← Finset.sum_filter, he]
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  have hcount (i : Fin m) : (F.filter (fun S => i∈S)).card = Nat.choose (m-1) (h-1) := by
    have he : F.filter (fun S => i∈S) = F.filter (fun S => ({i}:Finset (Fin m)) ⊆ S) := by ext S; simp
    rw [he]
    have h' := Finset.card_filter_powersetCard_subset ({i}:Finset (Fin m))
      (Finset.univ : Finset (Fin m)) h (Finset.subset_univ _) (by simpa using hh)
    simpa [F] using h'
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const,hcount,nsmul_eq_mul]

theorem sdd_total_sq {m n h : Nat} {C₁ C₂ : Fin m → Fin n → ℝ}
    (hs : SDDEq h C₁ C₂) (hh : 1≤h) (hm : h≤m) :
    (∑ i : Fin m, ∑ j : Fin m, sqdist (C₁ j) (C₁ i)) =
      ∑ i : Fin m, ∑ j : Fin m, sqdist (C₂ j) (C₂ i) := by
  have ht := sdd_cost_sum hs
  rw [double_count_anchor C₁ hh,double_count_anchor C₂ hh] at ht
  have hp : 0 < ((m-1).choose (h-1) : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show h-1≤m-1 by omega))
  exact mul_left_cancel₀ (ne_of_gt hp) ht

end SDDGeom


open scoped BigOperators RealInnerProductSpace
open Boundless.Problems.Curated.SimplexwiseDistanceCompleteness
namespace SDDGeom

noncomputable def pt {n : Nat} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

theorem dist2_pt {n : Nat} (x y : Fin n → ℝ) : dist2 x y = ‖pt x - pt y‖ := by
  unfold dist2 pt
  rw [← WithLp.toLp_sub]
  have hs : ‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ (Fin n))‖^2 = ∑ i, (x i-y i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]

theorem sqdist_pt {n : Nat} (x y : Fin n → ℝ) : sqdist x y = ‖pt x - pt y‖^2 := by
  rw [sqdist,dist2_pt]

/-- Isometric implies equal rooted distributions on all matching subsets. -/
theorem isometric_sdd {m n h : Nat} {C₁ C₂ : Fin m → Fin n → ℝ}
    (hi : Isometric C₁ C₂) : SDDEq h C₁ C₂ := by
  classical
  obtain ⟨σ,hσ⟩ := hi
  let Sub := {S : Finset (Fin m) // S.card=h}
  let Φ : Sub → Sub := fun S => ⟨S.val.map σ.toEmbedding,by simp [S.property]⟩
  have hiΦ : Function.Injective Φ := by
    intro S T he
    apply Subtype.ext
    exact Finset.map_injective σ.toEmbedding (congrArg Subtype.val he)
  letI : Finite Sub := inferInstance
  have hsΦ : Function.Surjective Φ := Finite.injective_iff_surjective.mp hiΦ
  refine ⟨Φ,⟨hiΦ,hsΦ⟩,?_⟩
  intro S A B hA hB
  have hx : ∀ a : Fin h, ∃ b : Fin h, B b = σ (A a) := by
    intro a
    apply (hB.2 _).mp
    exact Finset.mem_map.mpr ⟨A a,(hA.2 _).mpr ⟨a,rfl⟩,rfl⟩
  choose ξ hξ using hx
  have hξi : Function.Injective ξ := by
    intro a b he
    apply hA.1
    apply σ.injective
    rw [← hξ a,← hξ b,he]
  refine ⟨ξ,σ,⟨hξi,Finite.injective_iff_surjective.mp hξi⟩,σ.bijective,fun a => (hξ a).symm,?_ ,?_⟩
  · intro a b
    rw [hξ a,hξ b]
    exact hσ _ _
  · intro p _ a
    rw [hξ a]
    exact hσ _ _

/-- Completeness of order equal to ambient dimension, including lower-affine-rank
    clouds, proved in the exact catalogue definitions. -/
theorem sdd_ambient_complete {m n : Nat} (hn : 2≤n) (hm : n<m)
    (C₁ C₂ : Fin m → Fin n → ℝ) (hs : SDDEq n C₁ C₂) : Isometric C₁ C₂ := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have htotal := sdd_total_sq hs (by omega) (by omega)
  obtain ⟨A,b,c,l,w,hAi,hl,hw,hc⟩ :=
    good_anchors (fun p => pt (C₁ p)) n (by simp [finrank_euclideanSpace]) (by simpa using hm)
  let S : Finset (Fin m) := Finset.univ.image A
  have hSc : S.card=n := by simp [S,Finset.card_image_of_injective _ hAi]
  have hA : Enumerates S A := by
    refine ⟨hAi,fun i => ?_⟩
    simp [S]
  obtain ⟨Φ,_,hr⟩ := hs
  let T := Φ ⟨S,hSc⟩
  let B := enumSet T.val T.property
  obtain ⟨ξ,τ,hτ,hcross⟩ :=
    rdd_cross (hr ⟨S,hSc⟩ A B hA (enumSet_correct T.val T.property))
  let X := fun p => pt (C₁ p)-pt (C₁ (A b))
  let Y := fun p => pt (C₂ (τ p))-pt (C₂ (τ (A b)))
  have hnrm : ∀ p, ‖X p‖^2 = ‖Y p‖^2 := by
    intro p
    have he := hcross p b
    rw [dist2_pt,dist2_pt] at he
    exact congrArg (fun t : ℝ => t^2) he
  have hdiff : ∀ p j, ‖X p-X (A j)‖^2 = ‖Y p-Y (A j)‖^2 := by
    intro p j
    have he := hcross p j
    rw [dist2_pt,dist2_pt] at he
    dsimp [X,Y]
    have hsub₁ : pt (C₁ p)-pt (C₁ (A b))-(pt (C₁ (A j))-pt (C₁ (A b))) =
        pt (C₁ p)-pt (C₁ (A j)) := by abel
    have hsub₂ : pt (C₂ (τ p))-pt (C₂ (τ (A b)))-(pt (C₂ (τ (A j)))-pt (C₂ (τ (A b)))) =
        pt (C₂ (τ p))-pt (C₂ (τ (A j))) := by abel
    rw [hsub₁,hsub₂,he]
  have hinner : ∀ p j, ⟪X p,X (A j)⟫=⟪Y p,Y (A j)⟫ :=
    fun p j => inner_from_norms (hnrm p) (hnrm (A j)) (hdiff p j)
  have hcomp := one_side_comparison X Y (fun j => X (A j)) (fun j => Y (A j)) c l w
      (fun i j => hinner (A i) j) hnrm hinner hc hl hw
  have hsquare : ∀ p q, sqdist (C₁ p) (C₁ q) ≤ sqdist (C₂ (τ p)) (C₂ (τ q)) := by
    intro p q
    rw [sqdist_pt,sqdist_pt]
    have h := hcomp p q
    dsimp [X,Y] at h
    have he₁ : pt (C₁ p)-pt (C₁ (A b))-(pt (C₁ q)-pt (C₁ (A b))) =
        pt (C₁ p)-pt (C₁ q) := by abel
    have he₂ : pt (C₂ (τ p))-pt (C₂ (τ (A b)))-(pt (C₂ (τ q))-pt (C₂ (τ (A b)))) =
        pt (C₂ (τ p))-pt (C₂ (τ q)) := by abel
    rwa [he₁,he₂] at h
  have hsum : (∑ i : Fin m, ∑ j : Fin m, sqdist (C₁ j) (C₁ i)) =
      ∑ i : Fin m, ∑ j : Fin m, sqdist (C₂ (τ j)) (C₂ (τ i)) := by
    rw [htotal]
    symm
    rw [show (∑ i : Fin m, ∑ j : Fin m, sqdist (C₂ (τ j)) (C₂ (τ i))) =
      ∑ i : Fin m, ∑ j : Fin m, sqdist (C₂ j) (C₂ (τ i)) by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp τ (fun j => sqdist (C₂ j) (C₂ (τ i)))]
    exact Equiv.sum_comp τ (fun i => ∑ j : Fin m, sqdist (C₂ j) (C₂ i))
  have hr : ∀ i : Fin m, (∑ j : Fin m, sqdist (C₁ j) (C₁ i)) ≤
      ∑ j : Fin m, sqdist (C₂ (τ j)) (C₂ (τ i)) :=
    fun i => Finset.sum_le_sum (fun j _ => hsquare j i)
  have heq := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => hr i)).mp hsum
  refine ⟨τ,fun p q => ?_⟩
  have hh := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
      (fun j _ => hsquare j q)).mp (heq q (Finset.mem_univ _)) p (Finset.mem_univ _)
  exact (sq_eq_sq₀ (dist2_nonneg _ _) (dist2_nonneg _ _)).mp hh

theorem solves_original : Boundless.Problems.Curated.SimplexwiseDistanceCompleteness.Goal := by
  intro n hn
  refine ⟨n,hn,le_rfl,?_⟩
  intro m hm C₁ C₂ _ _
  exact ⟨sdd_ambient_complete hn hm C₁ C₂,isometric_sdd⟩

end SDDGeom

theorem BR.solution : Boundless.Problems.Curated.SimplexwiseDistanceCompleteness.Goal :=
  SDDGeom.solves_original
