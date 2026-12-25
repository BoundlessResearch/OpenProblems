import Boundless.Problems.Zip.PolynomialHirsch
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Boundless.Problems.Zip.PolynomialHirsch

namespace Wave13Opt0009

lemma dotProduct_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ dotProduct x x := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (x j))

lemma dotProduct_self_eq_zero {d : ℕ} {x : Fin d → ℝ} : dotProduct x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold dotProduct at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))).mp h
    ext j
    exact mul_self_eq_zero.mp (h0 j (Finset.mem_univ j))
  · rintro rfl
    simp [dotProduct]

lemma dotProduct_self_pos {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < dotProduct x x :=
  lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

lemma dotProduct_eq_zero_of_span {d : ℕ} {S : Set (Fin d → ℝ)} {z : Fin d → ℝ}
    (hz : ∀ v ∈ S, dotProduct v z = 0) {w : Fin d → ℝ} (hw : w ∈ Submodule.span ℝ S) :
    dotProduct w z = 0 := by
  induction hw using Submodule.span_induction with
  | mem v hv => exact hz v hv
  | zero => simp [dotProduct]
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]

lemma mulVec_eq_dotProduct {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin f) :
    (A.mulVec x) i = dotProduct (A i) x := rfl

lemma eq_of_rowRank_eq_dim {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {S : Set (Fin f)} {u v : Fin d → ℝ} (hr : rowRank A S = d)
    (hu : ∀ i ∈ S, (A.mulVec u) i = b i) (hv : ∀ i ∈ S, (A.mulVec v) i = b i) : u = v := by
  have htop : Submodule.span ℝ (A '' S) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hr)
  have horth : ∀ w ∈ A '' S, dotProduct w (u - v) = 0 := by
    rintro _ ⟨i, hi, rfl⟩
    rw [dotProduct_sub]
    change (A.mulVec u) i - (A.mulVec v) i = 0
    rw [hu i hi, hv i hi, sub_self]
  have hmem : u - v ∈ Submodule.span ℝ (A '' S) := by rw [htop]; trivial
  have hzz : dotProduct (u - v) (u - v) = 0 := dotProduct_eq_zero_of_span horth hmem
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzz)

lemma exists_nonzero_orth_of_finrank_lt {d : ℕ} (U : Submodule ℝ (Fin d → ℝ))
    (hU : Module.finrank ℝ U < d) :
    ∃ z : Fin d → ℝ, z ≠ 0 ∧ ∀ w ∈ U, dotProduct w z = 0 := by
  let bU := Module.finBasis ℝ U
  let r := Module.finrank ℝ U
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun z j => dotProduct (bU j).1 z
      map_add' := fun x y => by ext j; exact dotProduct_add _ _ _
      map_smul' := fun c x => by ext j; simp [dotProduct_smul] }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrk
  have hrle : Module.finrank ℝ (LinearMap.range L) ≤ r := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨z, hz_ne, fun w hw => ?_⟩
  have hspan : (⟨w, hw⟩ : U) ∈ Submodule.span ℝ (Set.range bU) := by
    rw [bU.span_eq]; trivial
  have hsub : ∀ v : U, v ∈ Submodule.span ℝ (Set.range bU) → dotProduct v.1 z = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩
      have hj := congrFun (LinearMap.mem_ker.mp hz_mem) j
      exact hj
    | zero => simp [dotProduct]
    | add x y _ _ hx hy =>
      change dotProduct (x.1 + y.1) z = 0
      rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx =>
      change dotProduct (c • x.1) z = 0
      rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]
  exact hsub ⟨w, hw⟩ hspan

lemma rowRank_le_dim {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (S : Set (Fin f)) :
    rowRank A S ≤ d := by
  unfold rowRank
  simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Submodule.span ℝ (A '' S))

lemma rowRank_mono {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) {S T : Set (Fin f)} (h : S ⊆ T) :
    rowRank A S ≤ rowRank A T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

lemma rowRank_lt_of_not_mem_span {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ)
    {S T : Set (Fin f)} (hST : S ⊆ T) {i : Fin f} (hi : i ∈ T)
    (hnot : A i ∉ Submodule.span ℝ (A '' S)) :
    rowRank A S < rowRank A T := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · exact Submodule.span_mono (Set.image_mono hST)
  · intro heq
    exact hnot (heq ▸ Submodule.subset_span ⟨i, hi, rfl⟩)

lemma rowRank_le_finset_card {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (S : Finset (Fin f)) :
    rowRank A (S : Set (Fin f)) ≤ S.card := by
  classical
  have h1 : A '' (S : Set (Fin f)) = ((S.image A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
    Finset.coe_image.symm
  unfold rowRank
  rw [h1]
  exact (finrank_span_le_card ((S.image A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))).trans
    (by simpa using Finset.card_image_le (f := A) (s := S))

lemma adjacent_symm {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {u v : Fin d → ℝ} (h : Adjacent A b u v) : Adjacent A b v u := by
  rcases h with ⟨hu, hv, hne, hr⟩
  refine ⟨hv, hu, hne.symm, ?_⟩
  rwa [Set.inter_comm]

lemma reachIn_refl {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    (k : ℕ) (u : Fin d → ℝ) : ReachIn A b k u u := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl ih

lemma reachIn_mono {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {k₁ k₂ : ℕ} {u v : Fin d → ℝ} (hle : k₁ ≤ k₂) (h : ReachIn A b k₁ u v) :
    ReachIn A b k₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma reachIn_trans {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {k₁ k₂ : ℕ} {u w v : Fin d → ℝ}
    (h1 : ReachIn A b k₁ u w) (h2 : ReachIn A b k₂ w v) :
    ReachIn A b (k₁ + k₂) u v := by
  induction k₂ generalizing v with
  | zero =>
    rw [add_zero]
    exact h2 ▸ h1
  | succ k₂ ih =>
    rcases h2 with h2 | ⟨x, hx, hadj⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨x, ih hx, hadj⟩

lemma reachIn_step_left {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {k : ℕ} {u w v : Fin d → ℝ}
    (hadj : Adjacent A b u w) (h : ReachIn A b k w v) :
    ReachIn A b (k + 1) u v := by
  have h1 : ReachIn A b 1 u w := Or.inr ⟨u, rfl, hadj⟩
  have h2 := reachIn_trans h1 h
  rwa [add_comm] at h2

lemma reachIn_symm {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {k : ℕ} {u v : Fin d → ℝ} (h : ReachIn A b k u v) :
    ReachIn A b k v u := by
  induction k generalizing v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact Or.inl (ih h)
    · exact reachIn_step_left (adjacent_symm hadj) (ih hw)

lemma reachIn_isVertex {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {k : ℕ} {u v : Fin d → ℝ} (hu : IsVertex A b u) (h : ReachIn A b k u v) :
    IsVertex A b v := by
  induction k generalizing v with
  | zero => exact h ▸ hu
  | succ k ih =>
    rcases h with h | ⟨_, _, hadj⟩
    · exact ih h
    · exact hadj.2.1

lemma reachIn_collapse {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {u : Fin d → ℝ} {K : ℕ} (hcol : ∀ w, ReachIn A b (K + 1) u w → ReachIn A b K u w) :
    ∀ t w, ReachIn A b t u w → ReachIn A b K u w := by
  intro t
  induction t with
  | zero =>
    intro w hw
    exact reachIn_mono (Nat.zero_le K) hw
  | succ t ih =>
    intro w hw
    rcases hw with hw | ⟨x, hx, hadj⟩
    · exact ih w hw
    · exact hcol w (Or.inr ⟨x, ih x hx, hadj⟩)

noncomputable def tightFinset {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ)
    (x : Fin d → ℝ) : Finset (Fin f) := by
  classical
  exact Finset.univ.filter (fun i => (A.mulVec x) i = b i)

lemma mem_tightFinset {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {x : Fin d → ℝ} {i : Fin f} : i ∈ tightFinset A b x ↔ i ∈ tight A b x := by
  classical
  unfold tightFinset
  simp [tight]

lemma simplex_step {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ) (hd : 1 ≤ d)
    {w v : Fin d → ℝ} (hw : IsVertex A b w) (hv : IsVertex A b v) (hne : w ≠ v) :
    ∃ w' : Fin d → ℝ, Adjacent A b w w' ∧
      ∑ i ∈ tightFinset A b v, (b i - (A.mulVec w') i) <
        ∑ i ∈ tightFinset A b v, (b i - (A.mulVec w) i) := by
  classical
  let Tv : Finset (Fin f) := tightFinset A b v
  let c : Fin d → ℝ := - ∑ i ∈ Tv, A i
  have hobj_sub : ∀ x y : Fin d → ℝ,
      (∑ i ∈ Tv, (b i - (A.mulVec x) i)) - (∑ i ∈ Tv, (b i - (A.mulVec y) i)) =
        dotProduct c (x - y) := by
    intro x y
    have h1 : ∀ i : Fin f, (b i - (A.mulVec x) i) - (b i - (A.mulVec y) i) =
        - dotProduct (A i) (x - y) := by
      intro i
      rw [dotProduct_sub]
      change (b i - (A.mulVec x) i) - (b i - (A.mulVec y) i) =
        - ((A.mulVec x) i - (A.mulVec y) i)
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [h1, Finset.sum_neg_distrib]
    simp only [c, neg_dotProduct]
    congr 1
    exact (sum_dotProduct Tv (fun i : Fin f => (A i : Fin d → ℝ)) (x - y)).symm
  have hfobj_v : ∑ i ∈ Tv, (b i - (A.mulVec v) i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hti : (A.mulVec v) i = b i := mem_tightFinset.mp hi
    linarith
  have hfobj_w_pos : 0 < ∑ i ∈ Tv, (b i - (A.mulVec w) i) := by
    have hnn : 0 ≤ ∑ i ∈ Tv, (b i - (A.mulVec w) i) :=
      Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hw.1 i))
    refine lt_of_le_of_ne hnn (fun hzero => hne ?_)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Tv) => sub_nonneg.mpr (hw.1 i))).mp hzero.symm
    refine eq_of_rowRank_eq_dim hv.2 (fun i hi => ?_) (fun i hi => hi)
    have hbi := h0 i (mem_tightFinset.mpr hi)
    linarith
  let D : Set (Fin d → ℝ) :=
    {y | (∀ i ∈ tight A b w, dotProduct (A i) y ≤ 0) ∧ dotProduct c y < 0}
  have hy0_mem : v - w ∈ D := by
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [dotProduct_sub]
      change (A.mulVec v) i - (A.mulVec w) i ≤ 0
      have hwi : (A.mulVec w) i = b i := hi
      linarith [hv.1 i]
    · have := hobj_sub v w
      linarith
  let Z : (Fin d → ℝ) → Set (Fin f) := fun y => {i ∈ tight A b w | dotProduct (A i) y = 0}
  have hZ_lt : ∀ y ∈ D, rowRank A (Z y) < d := by
    intro y hy
    have hle := rowRank_le_dim A (Z y)
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have htop : Submodule.span ℝ (A '' Z y) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
    have hy0 : dotProduct y y = 0 := by
      refine dotProduct_eq_zero_of_span (S := A '' Z y) ?_ (by rw [htop]; trivial)
      rintro _ ⟨i, hi, rfl⟩
      exact hi.2
    have hyz : y = 0 := dotProduct_self_eq_zero.mp hy0
    have hyc : dotProduct c y < 0 := hy.2
    rw [hyz, dotProduct_zero] at hyc
    exact lt_irrefl 0 hyc
  let Rset : Finset ℕ := (Finset.range d).filter (fun r => ∃ y ∈ D, rowRank A (Z y) = r)
  have hR_ne : Rset.Nonempty :=
    ⟨rowRank A (Z (v - w)), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hZ_lt (v - w) hy0_mem), v - w, hy0_mem, rfl⟩⟩
  let rmax := Rset.max' hR_ne
  have hrmax_mem : rmax ∈ Rset := Finset.max'_mem Rset hR_ne
  obtain ⟨y, hyD, hry⟩ := (Finset.mem_filter.mp hrmax_mem).2
  have hrmax_eq : rmax = d - 1 := by
    have hlt : rmax < d := Finset.mem_range.mp (Finset.mem_filter.mp hrmax_mem).1
    by_contra hne_r
    have hlt1 : rmax + 1 < d := by omega
    let U : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (insert c (A '' Z y))
    have hU_lt : Module.finrank ℝ U < d := by
      have hU_eq : U = Submodule.span ℝ {c} ⊔ Submodule.span ℝ (A '' Z y) := by
        simp only [U, Set.insert_eq, Submodule.span_union]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ {c}) (Submodule.span ℝ (A '' Z y))
      have hc1 : Module.finrank ℝ (Submodule.span ℝ {c}) ≤ 1 := by
        simpa using finrank_span_le_card ({c} : Set (Fin d → ℝ))
      have hZ1 : Module.finrank ℝ (Submodule.span ℝ (A '' Z y)) = rmax := hry
      rw [hU_eq]
      omega
    obtain ⟨z0, hz0_ne, hz0_orth⟩ := exists_nonzero_orth_of_finrank_lt U hU_lt
    have hex_nz : ∃ i ∈ tight A b w, dotProduct (A i) z0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have htop : Submodule.span ℝ (A '' tight A b w) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hw.2)
      have hz00 : dotProduct z0 z0 = 0 := by
        refine dotProduct_eq_zero_of_span (S := A '' tight A b w) ?_ (by rw [htop]; trivial)
        rintro _ ⟨i, hi, rfl⟩
        exact hall i hi
      exact hz0_ne (dotProduct_self_eq_zero.mp hz00)
    obtain ⟨i0, hi0_t, hi0_nz⟩ := hex_nz
    have hex_pos : ∃ z : Fin d → ℝ, (∀ u ∈ U, dotProduct u z = 0) ∧
        ∃ i ∈ tight A b w, 0 < dotProduct (A i) z := by
      rcases lt_or_gt_of_ne hi0_nz with hneg | hpos
      · refine ⟨-z0, fun u hu => ?_, i0, hi0_t, ?_⟩
        · rw [dotProduct_neg, hz0_orth u hu, neg_zero]
        · rw [dotProduct_neg]; linarith
      · exact ⟨z0, hz0_orth, i0, hi0_t, hpos⟩
    obtain ⟨z, hz_orth, i1, hi1_t, hi1_pos⟩ := hex_pos
    have hcz : dotProduct c z = 0 := hz_orth c (Submodule.subset_span (Set.mem_insert c _))
    have hZz : ∀ i ∈ Z y, dotProduct (A i) z = 0 := fun i hi =>
      hz_orth (A i) (Submodule.subset_span (Set.mem_insert_of_mem c ⟨i, hi, rfl⟩))
    let Ipos : Finset (Fin f) :=
      Finset.univ.filter (fun i => i ∈ tight A b w ∧ 0 < dotProduct (A i) z)
    have hIpos_ne : Ipos.Nonempty :=
      ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_t, hi1_pos⟩⟩
    obtain ⟨istar, histar_mem, histar_min⟩ :=
      Finset.exists_min_image Ipos (fun i => - dotProduct (A i) y / dotProduct (A i) z) hIpos_ne
    have histar_t : istar ∈ tight A b w := (Finset.mem_filter.mp histar_mem).2.1
    have histar_pos : 0 < dotProduct (A istar) z := (Finset.mem_filter.mp histar_mem).2.2
    have histar_y_neg : dotProduct (A istar) y < 0 := by
      refine lt_of_le_of_ne (hyD.1 istar histar_t) (fun heq => ?_)
      have h0 := hZz istar ⟨histar_t, heq⟩
      linarith
    let tstar : ℝ := - dotProduct (A istar) y / dotProduct (A istar) z
    have htstar_pos : 0 < tstar := div_pos (neg_pos.mpr histar_y_neg) histar_pos
    let y' : Fin d → ℝ := y + tstar • z
    have hy'_D : y' ∈ D := by
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases hiz : 0 < dotProduct (A i) z
        · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hiz⟩
          have hle := histar_min i hi_mem
          have hmul := (le_div_iff₀ hiz).mp hle
          linarith
        · push Not at hiz
          have hmul : tstar * dotProduct (A i) z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hiz
          linarith [hyD.1 i hi]
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcz, mul_zero, add_zero]
        exact hyD.2
    have hZsub : Z y ⊆ Z y' := by
      intro i hi
      refine ⟨hi.1, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hi.2, hZz i hi, mul_zero, add_zero]
    have histar_Zy' : istar ∈ Z y' := by
      refine ⟨histar_t, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      dsimp only [tstar]
      field_simp [ne_of_gt histar_pos]
      ring
    have histar_nspan : A istar ∉ Submodule.span ℝ (A '' Z y) := by
      intro hmem
      have h0 : dotProduct (A istar) z = 0 := by
        refine dotProduct_eq_zero_of_span ?_ hmem
        rintro _ ⟨i, hi, rfl⟩
        exact hZz i hi
      linarith
    have hgt : rmax < rowRank A (Z y') := by
      rw [← hry]
      exact rowRank_lt_of_not_mem_span A hZsub histar_Zy' histar_nspan
    have hmem_R : rowRank A (Z y') ∈ Rset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hZ_lt y' hy'_D), y', hy'_D, rfl⟩
    have hle_max : rowRank A (Z y') ≤ rmax := Finset.le_max' Rset _ hmem_R
    omega
  have hry_dm1 : rowRank A (Z y) = d - 1 := hry.trans hrmax_eq
  have hy_ne : y ≠ 0 := by
    intro h0
    have hyc : dotProduct c y < 0 := hyD.2
    rw [h0, dotProduct_zero] at hyc
    exact lt_irrefl 0 hyc
  have hex_j : ∃ j : Fin f, 0 < dotProduct (A j) y := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i ∈ Tv, dotProduct (A i) y ≤ 0 :=
      Finset.sum_nonpos (fun i _ => hall i)
    have hc_eq : dotProduct c y = - ∑ i ∈ Tv, dotProduct (A i) y := by
      simp only [c, neg_dotProduct]
      congr 1
      exact sum_dotProduct Tv (fun i : Fin f => (A i : Fin d → ℝ)) y
    linarith [hyD.2]
  let Jpos : Finset (Fin f) := Finset.univ.filter (fun j => 0 < dotProduct (A j) y)
  have hJpos_ne : Jpos.Nonempty := by
    obtain ⟨j, hj⟩ := hex_j
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ :=
    Finset.exists_min_image Jpos (fun j => (b j - (A.mulVec w) j) / dotProduct (A j) y) hJpos_ne
  have hjstar_pos : 0 < dotProduct (A jstar) y := (Finset.mem_filter.mp hjstar_mem).2
  have hjstar_ntight : jstar ∉ tight A b w := fun ht =>
    not_le_of_gt hjstar_pos (hyD.1 jstar ht)
  have hjstar_slack : 0 < b jstar - (A.mulVec w) jstar := by
    have hle := hw.1 jstar
    have hne_eq : (A.mulVec w) jstar ≠ b jstar := hjstar_ntight
    linarith [lt_of_le_of_ne hle hne_eq]
  let lam : ℝ := (b jstar - (A.mulVec w) jstar) / dotProduct (A jstar) y
  have hlam_pos : 0 < lam := div_pos hjstar_slack hjstar_pos
  let w' : Fin d → ℝ := w + lam • y
  have hmul_w' : ∀ j : Fin f, (A.mulVec w') j = (A.mulVec w) j + lam * dotProduct (A j) y := by
    intro j
    change dotProduct (A j) (w + lam • y) = dotProduct (A j) w + lam * dotProduct (A j) y
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hw'_feas : Feasible A b w' := by
    intro j
    rw [hmul_w' j]
    by_cases hj : 0 < dotProduct (A j) y
    · have hj_mem : j ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hle := hjstar_min j hj_mem
      have hmul := (le_div_iff₀ hj).mp hle
      linarith
    · push Not at hj
      have hmul : lam * dotProduct (A j) y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam_pos) hj
      linarith [hw.1 j]
  have hZ_inter : Z y ⊆ tight A b w ∩ tight A b w' := by
    intro i hi
    refine ⟨hi.1, ?_⟩
    change (A.mulVec w') i = b i
    rw [hmul_w' i, hi.2, mul_zero, add_zero]
    exact hi.1
  have hjstar_tw' : jstar ∈ tight A b w' := by
    change (A.mulVec w') jstar = b jstar
    rw [hmul_w' jstar]
    dsimp only [lam]
    field_simp [ne_of_gt hjstar_pos]
    ring
  have hjstar_nspan : A jstar ∉ Submodule.span ℝ (A '' Z y) := by
    intro hmem
    have h0 : dotProduct (A jstar) y = 0 := by
      refine dotProduct_eq_zero_of_span ?_ hmem
      rintro _ ⟨i, hi, rfl⟩
      exact hi.2
    linarith
  have hw'_rank : rowRank A (tight A b w') = d := by
    have hgt : rowRank A (Z y) < rowRank A (tight A b w') :=
      rowRank_lt_of_not_mem_span A (hZ_inter.trans Set.inter_subset_right) hjstar_tw' hjstar_nspan
    have hle := rowRank_le_dim A (tight A b w')
    omega
  have hw'_vert : IsVertex A b w' := ⟨hw'_feas, hw'_rank⟩
  have hw'_ne : w ≠ w' := by
    intro heq
    have h0 : lam • y = 0 := by
      have : w + lam • y = w := heq.symm
      simpa using congrArg (fun x => x - w) this
    rcases smul_eq_zero.mp h0 with hl0 | hy0
    · linarith
    · exact hy_ne hy0
  have hinter_rank : rowRank A (tight A b w ∩ tight A b w') = d - 1 := by
    have hge : d - 1 ≤ rowRank A (tight A b w ∩ tight A b w') := by
      rw [← hry_dm1]
      exact rowRank_mono A hZ_inter
    have hlt : rowRank A (tight A b w ∩ tight A b w') < d := by
      refine lt_of_le_of_ne (rowRank_le_dim A _) (fun heq => hw'_ne ?_)
      exact eq_of_rowRank_eq_dim heq (fun i hi => hi.1) (fun i hi => hi.2)
    omega
  refine ⟨w', ⟨hw, hw'_vert, hw'_ne, hinter_rank⟩, ?_⟩
  have hdiff := hobj_sub w' w
  have hw'sub : w' - w = lam • y := by simp [w']
  rw [hw'sub, dotProduct_smul, smul_eq_mul] at hdiff
  have hneg : lam * dotProduct c y < 0 := mul_neg_of_pos_of_neg hlam_pos hyD.2
  linarith

lemma vertices_finite {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ) :
    Set.Finite {x : Fin d → ℝ | IsVertex A b x} := by
  refine Set.Finite.of_finite_image (f := fun x => tight A b x) (Set.toFinite _) ?_
  intro u hu v hv heq
  change tight A b u = tight A b v at heq
  exact eq_of_rowRank_eq_dim hu.2 (fun i hi => hi) (fun i hi => by rw [heq] at hi; exact hi)

lemma simplex_connected {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ) (hd : 1 ≤ d)
    {u v : Fin d → ℝ} (hu : IsVertex A b u) (hv : IsVertex A b v) :
    ∃ k, ReachIn A b k u v := by
  classical
  let V : Finset (Fin d → ℝ) := (vertices_finite A b).toFinset
  let Tv : Finset (Fin f) := tightFinset A b v
  let fobj : (Fin d → ℝ) → ℝ := fun x => ∑ i ∈ Tv, (b i - (A.mulVec x) i)
  have hmain : ∀ m : ℕ, ∀ w : Fin d → ℝ, IsVertex A b w →
      (V.filter (fun x => fobj x < fobj w)).card ≤ m → ∃ k, ReachIn A b k w v := by
    intro m
    induction m with
    | zero =>
      intro w hw hcard
      by_cases hwv : w = v
      · exact ⟨0, hwv⟩
      · obtain ⟨w', hadj, hlt⟩ := simplex_step A b hd hw hv hwv
        have hw'_mem : w' ∈ V.filter (fun x => fobj x < fobj w) :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hadj.2.1, hlt⟩
        have hpos : 0 < (V.filter (fun x => fobj x < fobj w)).card :=
          Finset.card_pos.mpr ⟨w', hw'_mem⟩
        omega
    | succ m ih =>
      intro w hw hcard
      by_cases hwv : w = v
      · exact ⟨0, hwv⟩
      · obtain ⟨w', hadj, hlt⟩ := simplex_step A b hd hw hv hwv
        have hss : V.filter (fun x => fobj x < fobj w') ⊂
            V.filter (fun x => fobj x < fobj w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, lt_trans hx.2 hlt⟩
          · have hw'_mem : w' ∈ V.filter (fun x => fobj x < fobj w) :=
              Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hadj.2.1, hlt⟩
            rw [← heq, Finset.mem_filter] at hw'_mem
            exact lt_irrefl _ hw'_mem.2
        have hlt_card := Finset.card_lt_card hss
        obtain ⟨k, hk⟩ := ih w' hadj.2.1 (by omega)
        exact ⟨k + 1, reachIn_step_left hadj hk⟩
  exact hmain V.card u hu (Finset.card_le_card (Finset.filter_subset _ _))

lemma diameter_of_le_dim {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ)
    (hfd : f ≤ d) : DiameterAtMost A b 0 := by
  classical
  intro u v hu hv
  have hv_all : tight A b v = Set.univ := by
    have hle : d ≤ (tight A b v).toFinset.card := by
      have h1 := rowRank_le_finset_card A (tight A b v).toFinset
      rw [Set.coe_toFinset] at h1
      have hr := hv.2
      omega
    have hcard : (tight A b v).toFinset.card = Fintype.card (Fin f) := by
      have h2 := Finset.card_le_univ (tight A b v).toFinset
      rw [Fintype.card_fin] at h2 ⊢
      omega
    have huniv := Finset.eq_univ_of_card _ hcard
    ext i
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ i)
  exact eq_of_rowRank_eq_dim hu.2 (fun i hi => hi) (fun i _ => by
    have hi : i ∈ tight A b v := by rw [hv_all]; exact Set.mem_univ i
    exact hi)

lemma diameter_dim_one {f : ℕ} (A : Matrix (Fin f) (Fin 1) ℝ) (b : Fin f → ℝ) :
    DiameterAtMost A b 1 := by
  intro u v hu hv
  by_cases huv : u = v
  · exact Or.inl huv
  · refine Or.inr ⟨u, rfl, hu, hv, huv, ?_⟩
    have hlt : rowRank A (tight A b u ∩ tight A b v) < 1 := by
      refine lt_of_le_of_ne (rowRank_le_dim A _) (fun heq => huv ?_)
      exact eq_of_rowRank_eq_dim heq (fun i hi => hi.1) (fun i hi => hi.2)
    omega

lemma drop_zero_row {f' d D : ℕ} (A : Matrix (Fin (f' + 1)) (Fin d) ℝ) (b : Fin (f' + 1) → ℝ)
    (i₀ : Fin (f' + 1)) (hzero : A i₀ = 0)
    (ih : ∀ (A' : Matrix (Fin f') (Fin d) ℝ) (b' : Fin f' → ℝ), DiameterAtMost A' b' D) :
    DiameterAtMost A b D := by
  intro u v hu hv
  have hbi0 : 0 ≤ b i₀ := by
    have h := hu.1 i₀
    change dotProduct (A i₀) u ≤ b i₀ at h
    rw [hzero, zero_dotProduct] at h
    exact h
  let σ : Fin f' → Fin (f' + 1) := i₀.succAbove
  let A' : Matrix (Fin f') (Fin d) ℝ := fun k => A (σ k)
  let b' : Fin f' → ℝ := fun k => b (σ k)
  have hspan_eq : ∀ S : Set (Fin (f' + 1)),
      Submodule.span ℝ (A '' S) = Submodule.span ℝ (A' '' (σ ⁻¹' S)) := by
    intro S
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      by_cases hii : i = i₀
      · rw [hii, hzero]; exact Submodule.zero_mem _
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hii
        exact Submodule.subset_span ⟨k, hi, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨σ k, hk, rfl⟩
  have hrank_eq : ∀ S : Set (Fin (f' + 1)), rowRank A S = rowRank A' (σ ⁻¹' S) := fun S => by
    unfold rowRank; rw [hspan_eq S]
  have hfeas : ∀ x : Fin d → ℝ, Feasible A b x ↔ Feasible A' b' x := by
    intro x
    constructor
    · intro hx k; exact hx (σ k)
    · intro hx i
      by_cases hii : i = i₀
      · rw [hii]
        change dotProduct (A i₀) x ≤ b i₀
        rw [hzero, zero_dotProduct]
        exact hbi0
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hii
        exact hx k
  have htight : ∀ x : Fin d → ℝ, σ ⁻¹' (tight A b x) = tight A' b' x := fun x => rfl
  have hvert : ∀ x : Fin d → ℝ, IsVertex A b x ↔ IsVertex A' b' x := fun x => by
    unfold IsVertex
    rw [hfeas x, hrank_eq, htight]
  have hadj : ∀ x y : Fin d → ℝ, Adjacent A' b' x y → Adjacent A b x y := by
    intro x y ⟨hx, hy, hxy, hr⟩
    refine ⟨(hvert x).mpr hx, (hvert y).mpr hy, hxy, ?_⟩
    rw [hrank_eq, Set.preimage_inter, htight, htight]
    exact hr
  have hreach : ∀ k x y, ReachIn A' b' k x y → ReachIn A b k x y := by
    intro k
    induction k with
    | zero => intro x y h; exact h
    | succ k ihk =>
      intro x y h
      rcases h with h | ⟨w, hw, ha⟩
      · exact Or.inl (ihk x y h)
      · exact Or.inr ⟨w, ihk x w hw, hadj w y ha⟩
  exact hreach D u v (ih A' b' u v ((hvert u).mp hu) ((hvert v).mp hv))

lemma facet_reduction {f' d' D : ℕ}
    (A : Matrix (Fin (f' + 1)) (Fin (d' + 1)) ℝ) (b : Fin (f' + 1) → ℝ)
    (i₀ : Fin (f' + 1)) (hanz : A i₀ ≠ 0)
    (ih : ∀ (A' : Matrix (Fin f') (Fin d') ℝ) (b' : Fin f' → ℝ), DiameterAtMost A' b' D)
    {u v : Fin (d' + 1) → ℝ} (hu : IsVertex A b u) (hv : IsVertex A b v)
    (hiu : i₀ ∈ tight A b u) (hiv : i₀ ∈ tight A b v) :
    ReachIn A b D u v := by
  let a : Fin (d' + 1) → ℝ := A i₀
  let L0 : (Fin (d' + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => dotProduct a z
      map_add' := fun x y => dotProduct_add a x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let H0 : Submodule ℝ (Fin (d' + 1) → ℝ) := LinearMap.ker L0
  have haa_pos : 0 < dotProduct a a := dotProduct_self_pos hanz
  have hL0_surj : LinearMap.range L0 = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / dotProduct a a) • a, ?_⟩
    change dotProduct a ((r / dotProduct a a) • a) = r
    rw [dotProduct_smul, smul_eq_mul]
    field_simp [ne_of_gt haa_pos]
  have hH0_rank : Module.finrank ℝ H0 = d' := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L0
    rw [hL0_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank ℝ H0 = d' + 1 at hrk
    omega
  let e : (Fin d' → ℝ) ≃ₗ[ℝ] H0 := (Module.finBasisOfFinrankEq ℝ H0 hH0_rank).equivFun.symm
  let ι : (Fin d' → ℝ) →ₗ[ℝ] (Fin (d' + 1) → ℝ) := H0.subtype.comp e.toLinearMap
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hι_orth : ∀ y : Fin d' → ℝ, dotProduct a (ι y) = 0 := fun y =>
    LinearMap.mem_ker.mp (e y).2
  let T : (Fin (d' + 1) → ℝ) →ₗ[ℝ] (Fin d' → ℝ) :=
    { toFun := fun w j => dotProduct w (ι (Pi.single j 1))
      map_add' := fun x y => by ext j; exact add_dotProduct x y _
      map_smul' := fun c x => by ext j; simp [smul_dotProduct] }
  have hT_dot : ∀ (w : Fin (d' + 1) → ℝ) (y : Fin d' → ℝ),
      dotProduct (T w) y = dotProduct w (ι y) := by
    intro w y
    have hy : y = ∑ j : Fin d', y j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum, dotProduct_sum]
    change ∑ j : Fin d', dotProduct w (ι (Pi.single j 1)) * y j =
      ∑ j : Fin d', dotProduct w (ι (y j • Pi.single j 1))
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hT_a : T a = 0 := by
    ext j; exact hι_orth (Pi.single j 1)
  have hT_range : Module.finrank ℝ (LinearMap.range T) = d' := by
    refine le_antisymm
      (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy_ne, hy_orth⟩ := exists_nonzero_orth_of_finrank_lt (LinearMap.range T) hlt
    have h0 : dotProduct (ι y) (ι y) = 0 := by
      rw [← hT_dot (ι y) y]
      exact hy_orth (T (ι y)) ⟨ι y, rfl⟩
    have hι0 : ι y = 0 := dotProduct_self_eq_zero.mp h0
    exact hy_ne (hι_inj (by rw [hι0, map_zero]))
  have hkerT_rank : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hT_range, Module.finrank_fin_fun] at hrk
    omega
  have hkerT_eq : LinearMap.ker T = Submodule.span ℝ {a} := by
    have hle : Submodule.span ℝ {a} ≤ LinearMap.ker T := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact LinearMap.mem_ker.mpr hT_a
    have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ {a}) := by
      by_contra h0
      have hbot : Submodule.span ℝ {a} = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have ham : a ∈ (⊥ : Submodule ℝ (Fin (d' + 1) → ℝ)) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton a)
      exact hanz ((Submodule.mem_bot ℝ).mp ham)
    have hle_fin : Module.finrank ℝ (Submodule.span ℝ {a}) ≤ Module.finrank ℝ (LinearMap.ker T) :=
      Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  let σ : Fin f' → Fin (f' + 1) := i₀.succAbove
  let A' : Matrix (Fin f') (Fin d') ℝ := fun k => T (A (σ k))
  let b' : Fin f' → ℝ := fun k => b (σ k) - (A.mulVec u) (σ k)
  let φ : (Fin d' → ℝ) → (Fin (d' + 1) → ℝ) := fun y => u + ι y
  have hφ_inj : Function.Injective φ := fun y1 y2 h =>
    hι_inj (add_left_cancel h)
  have hφ_i0 : ∀ y : Fin d' → ℝ, (A.mulVec (φ y)) i₀ = b i₀ := by
    intro y
    change dotProduct a (u + ι y) = b i₀
    rw [dotProduct_add, hι_orth y, add_zero]
    exact hiu
  have hφ_mul : ∀ (y : Fin d' → ℝ) (k : Fin f'),
      (A'.mulVec y) k - b' k = (A.mulVec (φ y)) (σ k) - b (σ k) := by
    intro y k
    change dotProduct (T (A (σ k))) y - (b (σ k) - dotProduct (A (σ k)) u) =
      dotProduct (A (σ k)) (u + ι y) - b (σ k)
    rw [hT_dot, dotProduct_add]
    ring
  have hfeas_iff : ∀ y : Fin d' → ℝ, Feasible A' b' y ↔ Feasible A b (φ y) := by
    intro y
    constructor
    · intro hy i
      by_cases hii : i = i₀
      · rw [hii, hφ_i0 y]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hii
        have hk := hy k
        linarith [hφ_mul y k]
    · intro hy k
      have hk := hy (σ k)
      linarith [hφ_mul y k]
  have htight_eq : ∀ y : Fin d' → ℝ,
      tight A b (φ y) = insert i₀ (σ '' tight A' b' y) := by
    intro y
    ext i
    constructor
    · intro hi
      by_cases hii : i = i₀
      · exact Set.mem_insert_iff.mpr (Or.inl hii)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hii
        refine Set.mem_insert_of_mem i₀ ⟨k, ?_, rfl⟩
        change (A'.mulVec y) k = b' k
        have h1 : (A.mulVec (φ y)) (σ k) = b (σ k) := hi
        linarith [hφ_mul y k]
    · intro hi
      rcases Set.mem_insert_iff.mp hi with rfl | ⟨k, hk, rfl⟩
      · exact hφ_i0 y
      · change (A.mulVec (φ y)) (σ k) = b (σ k)
        have h1 : (A'.mulVec y) k = b' k := hk
        linarith [hφ_mul y k]
  have hrank_add : ∀ S' : Set (Fin f'),
      rowRank A (insert i₀ (σ '' S')) = rowRank A' S' + 1 := by
    intro S'
    let W : Submodule ℝ (Fin (d' + 1) → ℝ) := Submodule.span ℝ (A '' insert i₀ (σ '' S'))
    have haW : a ∈ W := Submodule.subset_span ⟨i₀, Set.mem_insert i₀ _, rfl⟩
    have hker_le : LinearMap.ker T ≤ W := by
      rw [hkerT_eq, Submodule.span_singleton_le_iff_mem]
      exact haW
    have hmap : W.map T = Submodule.span ℝ (A' '' S') := by
      rw [Submodule.map_span]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rcases Set.mem_insert_iff.mp hi with rfl | ⟨k, hk, rfl⟩
        · rw [hT_a]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨k, hk, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.subset_span
          ⟨A (σ k), ⟨σ k, Set.mem_insert_of_mem i₀ ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (T.domRestrict W)
    have hrng : LinearMap.range (T.domRestrict W) = W.map T := by
      ext x; simp [Submodule.mem_map]
    have hker_iso : Module.finrank ℝ (LinearMap.ker (T.domRestrict W)) = 1 := by
      let fiso : LinearMap.ker (T.domRestrict W) →ₗ[ℝ] LinearMap.ker T :=
        { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.mp x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hbij : Function.Bijective fiso := by
        refine ⟨fun x y h => ?_, fun y => ?_⟩
        · exact Subtype.ext (Subtype.ext (congrArg (fun p : LinearMap.ker T => p.1) h))
        · refine ⟨⟨⟨y.1, hker_le y.2⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2)⟩, rfl⟩
      rw [(LinearEquiv.ofBijective fiso hbij).finrank_eq, hkerT_rank]
    unfold rowRank
    change Module.finrank ℝ W = Module.finrank ℝ (Submodule.span ℝ (A' '' S')) + 1
    rw [← hrk, hrng, hmap, hker_iso]
  have hvert_iff : ∀ y : Fin d' → ℝ, IsVertex A' b' y ↔ IsVertex A b (φ y) := by
    intro y
    unfold IsVertex
    rw [hfeas_iff y, htight_eq y, hrank_add, Nat.add_right_cancel_iff]
  have hadj_imp : ∀ y1 y2 : Fin d' → ℝ, Adjacent A' b' y1 y2 → Adjacent A b (φ y1) (φ y2) := by
    intro y1 y2 ⟨h1, h2, hne, hr⟩
    refine ⟨(hvert_iff y1).mp h1, (hvert_iff y2).mp h2, fun h => hne (hφ_inj h), ?_⟩
    have hinter : tight A b (φ y1) ∩ tight A b (φ y2) =
        insert i₀ (σ '' (tight A' b' y1 ∩ tight A' b' y2)) := by
      rw [htight_eq y1, htight_eq y2]
      ext i
      constructor
      · rintro ⟨hi1, hi2⟩
        rcases Set.mem_insert_iff.mp hi1 with hi0 | ⟨k1, hk1, rfl⟩
        · rw [hi0]; exact Set.mem_insert i₀ _
        · rcases Set.mem_insert_iff.mp hi2 with hEq | ⟨k2, hk2, hEq⟩
          · exact False.elim (Fin.succAbove_ne i₀ k1 hEq)
          · have hkk : k2 = k1 := Fin.succAbove_right_injective hEq
            exact Set.mem_insert_of_mem i₀ ⟨k1, ⟨hk1, hkk ▸ hk2⟩, rfl⟩
      · intro hi
        rcases Set.mem_insert_iff.mp hi with hi0 | ⟨k, ⟨hk1, hk2⟩, rfl⟩
        · rw [hi0]; exact ⟨Set.mem_insert i₀ _, Set.mem_insert i₀ _⟩
        · exact ⟨Set.mem_insert_of_mem i₀ ⟨k, hk1, rfl⟩, Set.mem_insert_of_mem i₀ ⟨k, hk2, rfl⟩⟩
    rw [hinter, hrank_add]
    have hd'_pos : 1 ≤ d' := by
      by_contra h0
      have hd0 : d' = 0 := by omega
      subst hd0
      exact hne (Subsingleton.elim y1 y2)
    omega
  have hreach_imp : ∀ k y1 y2, ReachIn A' b' k y1 y2 → ReachIn A b k (φ y1) (φ y2) := by
    intro k
    induction k with
    | zero => intro y1 y2 h; exact h ▸ rfl
    | succ k ihk =>
      intro y1 y2 h
      rcases h with h | ⟨w, hw, ha⟩
      · exact Or.inl (ihk y1 y2 h)
      · exact Or.inr ⟨φ w, ihk y1 w hw, hadj_imp w y2 ha⟩
  have hφ0 : φ 0 = u := by simp [φ]
  have hv_memH0 : v - u ∈ H0 := by
    change dotProduct a (v - u) = 0
    rw [dotProduct_sub]
    change (A.mulVec v) i₀ - (A.mulVec u) i₀ = 0
    rw [hiv, hiu, sub_self]
  let yv : Fin d' → ℝ := e.symm ⟨v - u, hv_memH0⟩
  have hφv : φ yv = v := by
    change u + (e (e.symm ⟨v - u, hv_memH0⟩)).1 = v
    rw [e.apply_symm_apply]
    simp
  have h0_vert : IsVertex A' b' 0 := (hvert_iff 0).mpr (hφ0.symm ▸ hu)
  have hv_vert : IsVertex A' b' yv := (hvert_iff yv).mpr (hφv.symm ▸ hv)
  have hres := hreach_imp D 0 yv (ih A' b' 0 yv h0_vert hv_vert)
  rwa [hφ0, hφv] at hres

noncomputable def activeRows {f d : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ)
    (u : Fin d → ℝ) (r : ℕ) : Finset (Fin f) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ w : Fin d → ℝ, IsVertex A b w ∧ ReachIn A b r u w ∧ i ∈ tight A b w)

lemma mem_activeRows {f d : ℕ} {A : Matrix (Fin f) (Fin d) ℝ} {b : Fin f → ℝ}
    {u : Fin d → ℝ} {r : ℕ} {i : Fin f} :
    i ∈ activeRows A b u r ↔
      ∃ w : Fin d → ℝ, IsVertex A b w ∧ ReachIn A b r u w ∧ i ∈ tight A b w := by
  classical
  unfold activeRows
  simp

lemma kalai_kleitman_ball {f d D : ℕ} (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ)
    (u : Fin d → ℝ) (hu : IsVertex A b u) (r : ℕ)
    (hQ : ∀ (A' : Matrix (Fin (activeRows A b u r).card) (Fin d) ℝ)
      (b' : Fin (activeRows A b u r).card → ℝ), DiameterAtMost A' b' D)
    {w : Fin d → ℝ} (hw : IsVertex A b w) (hreach : ReachIn A b r u w) :
    ReachIn A b D u w := by
  classical
  by_cases hrD : r ≤ D
  · exact reachIn_mono hrD hreach
  · let S : Finset (Fin f) := activeRows A b u r
    let e : Fin S.card ≃ S := S.equivFin.symm
    let A' : Matrix (Fin S.card) (Fin d) ℝ := fun k => A (e k).1
    let b' : Fin S.card → ℝ := fun k => b (e k).1
    have hrank_sub : ∀ T : Set (Fin S.card),
        rowRank A' T = rowRank A ((fun k : Fin S.card => (e k).1) '' T) := by
      intro T
      have hsp : A' '' T = A '' ((fun k : Fin S.card => (e k).1) '' T) :=
        Set.image_comp A (fun k : Fin S.card => (e k).1) T
      unfold rowRank
      rw [hsp]
    have htight_sub : ∀ x : Fin d → ℝ,
        (fun k : Fin S.card => (e k).1) '' (tight A' b' x) = tight A b x ∩ (S : Set (Fin f)) := by
      intro x
      ext i
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨hk, (e k).2⟩
      · rintro ⟨hi, hiS⟩
        refine ⟨e.symm ⟨i, hiS⟩, ?_, ?_⟩
        · change (A.mulVec x) (e (e.symm ⟨i, hiS⟩)).1 = b (e (e.symm ⟨i, hiS⟩)).1
          rw [e.apply_symm_apply]
          exact hi
        · change (e (e.symm ⟨i, hiS⟩)).1 = i
          rw [e.apply_symm_apply]
    have hball_vert : ∀ x : Fin d → ℝ, IsVertex A b x → ReachIn A b r u x →
        IsVertex A' b' x := by
      intro x hx hrx
      refine ⟨fun k => hx.1 (e k).1, ?_⟩
      rw [hrank_sub, htight_sub]
      have hsub : tight A b x ⊆ (S : Set (Fin f)) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hrx, hi⟩
      rw [Set.inter_eq_left.mpr hsub]
      exact hx.2
    have hstep : ∀ k : ℕ, k + 1 ≤ r → ∀ y x : Fin d → ℝ,
        ReachIn A b k u y → Adjacent A' b' y x → Adjacent A b y x := by
      intro k hk y x hry ⟨hyQ, hxQ, hne, hrQ⟩
      have hyP : IsVertex A b y := reachIn_isVertex hu hry
      let TQ : Set (Fin f) := tight A b y ∩ tight A b x ∩ (S : Set (Fin f))
      have hTQ_eq : (fun j : Fin S.card => (e j).1) '' (tight A' b' y ∩ tight A' b' x) = TQ := by
        ext i
        constructor
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨⟨hj1, hj2⟩, (e j).2⟩
        · rintro ⟨⟨hi1, hi2⟩, hiS⟩
          refine ⟨e.symm ⟨i, hiS⟩, ⟨?_, ?_⟩, ?_⟩
          · change (A.mulVec y) (e (e.symm ⟨i, hiS⟩)).1 = b (e (e.symm ⟨i, hiS⟩)).1
            rw [e.apply_symm_apply]; exact hi1
          · change (A.mulVec x) (e (e.symm ⟨i, hiS⟩)).1 = b (e (e.symm ⟨i, hiS⟩)).1
            rw [e.apply_symm_apply]; exact hi2
          · change (e (e.symm ⟨i, hiS⟩)).1 = i
            rw [e.apply_symm_apply]
      have hTQ_rank : rowRank A TQ = d - 1 := by
        rw [← hTQ_eq, ← hrank_sub]; exact hrQ
      by_cases hxP : Feasible A b x
      · have hx_rank : rowRank A (tight A b x) = d := by
          have hge : d ≤ rowRank A (tight A b x) := by
            have hxQ2 : rowRank A (tight A b x ∩ (S : Set (Fin f))) = d := by
              rw [← htight_sub, ← hrank_sub]
              exact hxQ.2
            exact hxQ2.symm.le.trans (rowRank_mono A Set.inter_subset_left)
          exact le_antisymm (rowRank_le_dim A _) hge
        have hinter_rank : rowRank A (tight A b y ∩ tight A b x) = d - 1 := by
          have hge : d - 1 ≤ rowRank A (tight A b y ∩ tight A b x) := by
            rw [← hTQ_rank]
            exact rowRank_mono A Set.inter_subset_left
          have hlt : rowRank A (tight A b y ∩ tight A b x) < d := by
            refine lt_of_le_of_ne (rowRank_le_dim A _) (fun heq => hne ?_)
            exact eq_of_rowRank_eq_dim heq (fun i hi => hi.1) (fun i hi => hi.2)
          omega
        exact ⟨hyP, ⟨hxP, hx_rank⟩, hne, hinter_rank⟩
      · exfalso
        unfold Feasible at hxP
        push Not at hxP
        let Jpos : Finset (Fin f) := Finset.univ.filter (fun j => b j < (A.mulVec x) j)
        have hJpos_ne : Jpos.Nonempty := by
          obtain ⟨j, hj⟩ := hxP
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let dir : Fin d → ℝ := x - y
        have hdir_pos : ∀ j ∈ Jpos, 0 < dotProduct (A j) dir := by
          intro j hj
          have hbx : b j < (A.mulVec x) j := (Finset.mem_filter.mp hj).2
          have hby : (A.mulVec y) j ≤ b j := hyP.1 j
          rw [dotProduct_sub]
          change (A.mulVec x) j - (A.mulVec y) j > 0
          linarith
        have hj_notS : ∀ j ∈ Jpos, j ∉ S := by
          intro j hj hjS
          have hbx : b j < (A.mulVec x) j := (Finset.mem_filter.mp hj).2
          have hle := hxQ.1 (e.symm ⟨j, hjS⟩)
          change (A.mulVec x) (e (e.symm ⟨j, hjS⟩)).1 ≤ b (e (e.symm ⟨j, hjS⟩)).1 at hle
          rw [e.apply_symm_apply] at hle
          linarith
        obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := Finset.exists_min_image Jpos
          (fun j => (b j - (A.mulVec y) j) / dotProduct (A j) dir) hJpos_ne
        have hjstar_notS : jstar ∉ S := hj_notS jstar hjstar_mem
        have hjstar_ntight : jstar ∉ tight A b y := fun ht =>
          hjstar_notS (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, y, hyP, reachIn_mono (by omega) hry, ht⟩)
        have hjstar_dpos : 0 < dotProduct (A jstar) dir := hdir_pos jstar hjstar_mem
        have hjstar_slack : 0 < b jstar - (A.mulVec y) jstar := by
          have hle := hyP.1 jstar
          have hne_eq : (A.mulVec y) jstar ≠ b jstar := hjstar_ntight
          linarith [lt_of_le_of_ne hle hne_eq]
        let lam : ℝ := (b jstar - (A.mulVec y) jstar) / dotProduct (A jstar) dir
        have hlam_pos : 0 < lam := div_pos hjstar_slack hjstar_dpos
        have hlam_lt1 : lam < 1 := by
          rw [div_lt_one hjstar_dpos]
          have hbx : b jstar < (A.mulVec x) jstar := (Finset.mem_filter.mp hjstar_mem).2
          rw [dotProduct_sub]
          change b jstar - (A.mulVec y) jstar < (A.mulVec x) jstar - (A.mulVec y) jstar
          linarith
        let z : Fin d → ℝ := y + lam • dir
        have hmul_z : ∀ j : Fin f,
            (A.mulVec z) j = (A.mulVec y) j + lam * dotProduct (A j) dir := by
          intro j
          change dotProduct (A j) (y + lam • dir) =
            dotProduct (A j) y + lam * dotProduct (A j) dir
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hz_feas : Feasible A b z := by
          intro j
          rw [hmul_z j]
          by_cases hj : b j < (A.mulVec x) j
          · have hj_mem : j ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            have hle := hjstar_min j hj_mem
            have hmul := (le_div_iff₀ (hdir_pos j hj_mem)).mp hle
            linarith
          · push Not at hj
            have hby : (A.mulVec y) j ≤ b j := hyP.1 j
            have hdot : dotProduct (A j) dir = (A.mulVec x) j - (A.mulVec y) j := by
              rw [dotProduct_sub]; rfl
            rw [hdot]
            nlinarith
        have hTQ_z : TQ ⊆ tight A b y ∩ tight A b z := by
          intro i hi
          refine ⟨hi.1.1, ?_⟩
          change (A.mulVec z) i = b i
          rw [hmul_z i, dotProduct_sub]
          have h1 : (A.mulVec y) i = b i := hi.1.1
          have h2 : (A.mulVec x) i = b i := hi.1.2
          change (A.mulVec y) i + lam * ((A.mulVec x) i - (A.mulVec y) i) = b i
          rw [h1, h2]; ring
        have hjstar_tz : jstar ∈ tight A b z := by
          change (A.mulVec z) jstar = b jstar
          rw [hmul_z jstar]
          dsimp only [lam]
          field_simp [ne_of_gt hjstar_dpos]
          ring
        have hjstar_nspan : A jstar ∉ Submodule.span ℝ (A '' TQ) := by
          intro hmem
          have h0 : dotProduct (A jstar) dir = 0 := by
            refine dotProduct_eq_zero_of_span (S := A '' TQ) ?_ hmem
            rintro _ ⟨i, hi, rfl⟩
            rw [dotProduct_sub]
            change (A.mulVec x) i - (A.mulVec y) i = 0
            rw [hi.1.1, hi.1.2, sub_self]
          linarith
        have hz_rank : rowRank A (tight A b z) = d := by
          have hgt : rowRank A TQ < rowRank A (tight A b z) :=
            rowRank_lt_of_not_mem_span A (hTQ_z.trans Set.inter_subset_right) hjstar_tz hjstar_nspan
          have hle := rowRank_le_dim A (tight A b z)
          omega
        have hz_vert : IsVertex A b z := ⟨hz_feas, hz_rank⟩
        have hz_ne : y ≠ z := by
          intro heq
          have h0 : lam • dir = 0 := by
            have : y + lam • dir = y := heq.symm
            simpa using congrArg (fun p => p - y) this
          rcases smul_eq_zero.mp h0 with hl0 | hd0
          · linarith
          · exact hne (sub_eq_zero.mp hd0).symm
        have hz_inter : rowRank A (tight A b y ∩ tight A b z) = d - 1 := by
          have hge : d - 1 ≤ rowRank A (tight A b y ∩ tight A b z) := by
            rw [← hTQ_rank]; exact rowRank_mono A hTQ_z
          have hlt : rowRank A (tight A b y ∩ tight A b z) < d := by
            refine lt_of_le_of_ne (rowRank_le_dim A _) (fun heq => hz_ne ?_)
            exact eq_of_rowRank_eq_dim heq (fun i hi => hi.1) (fun i hi => hi.2)
          omega
        have hz_adj : Adjacent A b y z := ⟨hyP, hz_vert, hz_ne, hz_inter⟩
        have hz_reach : ReachIn A b r u z :=
          reachIn_mono hk (Or.inr ⟨y, hry, hz_adj⟩)
        exact hjstar_notS (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, z, hz_vert, hz_reach, hjstar_tz⟩)
    have hlift : ∀ k : ℕ, k ≤ r → ∀ x : Fin d → ℝ,
        ReachIn A' b' k u x → ReachIn A b k u x := by
      intro k
      induction k with
      | zero => intro _ x h; exact h
      | succ k ihk =>
        intro hk x hx
        rcases hx with hx | ⟨y, hy, ha⟩
        · exact Or.inl (ihk (by omega) x hx)
        · have hry := ihk (by omega) y hy
          exact Or.inr ⟨y, hry, hstep k hk y x hry ha⟩
    have hQreach := hQ A' b' u w (hball_vert u hu (reachIn_refl r u)) (hball_vert w hw hreach)
    exact hlift D (by omega) w hQreach

def kkBound (d f : ℕ) : ℕ :=
  if f ≤ d then 0 else f * Nat.choose (d + Nat.log 2 f) d - 2

lemma kkBound_mono_f (d : ℕ) {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) : kkBound d f₁ ≤ kkBound d f₂ := by
  unfold kkBound
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · refine Nat.sub_le_sub_right ?_ 2
    refine Nat.mul_le_mul hle ?_
    exact Nat.choose_le_choose d (Nat.add_le_add_left (Nat.log_mono_right hle) d)

lemma kkBound_dim_one (f : ℕ) (hf : 1 < f) : 1 ≤ kkBound 1 f := by
  unfold kkBound
  have hnf : ¬ f ≤ 1 := by omega
  simp only [hnf, ite_false]
  have hlog : 1 ≤ Nat.log 2 f := by
    have h2 : 2 ^ 1 ≤ f := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h2
  have hch : 2 ≤ Nat.choose (1 + Nat.log 2 f) 1 := by
    rw [Nat.choose_one_right]; omega
  have hmul : 4 ≤ f * Nat.choose (1 + Nat.log 2 f) 1 := by
    calc 4 = 2 * 2 := by norm_num
      _ ≤ f * Nat.choose (1 + Nat.log 2 f) 1 := Nat.mul_le_mul (by omega) hch
  omega

lemma kkBound_rec {d f : ℕ} (hd : 2 ≤ d) (hfd : d < f) :
    2 * kkBound d (f / 2) + kkBound (d - 1) (f - 1) + 2 ≤ kkBound d f := by
  have hf3 : 3 ≤ f := by omega
  have hnf : ¬ f ≤ d := by omega
  have hnf1 : ¬ f - 1 ≤ d - 1 := by omega
  set k := Nat.log 2 f with hk_def
  have hk1 : 1 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hlog_half : Nat.log 2 (f / 2) = k - 1 := by
    rw [hk_def, Nat.log_div_base]
  have hlog_pred : Nat.log 2 (f - 1) ≤ k := Nat.log_mono_right (by omega)
  have hpascal : Nat.choose (d + k) d =
      Nat.choose (d + (k - 1)) d + Nat.choose (d - 1 + k) (d - 1) := by
    have h1 : d + k = (d + (k - 1)) + 1 := by omega
    have h2 : d = (d - 1) + 1 := by omega
    have h3 : d + (k - 1) = d - 1 + k := by omega
    conv_lhs => rw [h1, h2]
    rw [Nat.choose_succ_succ, show (d - 1).succ = d by omega,
      show d - 1 + 1 + (k - 1) = d + (k - 1) by omega, ← h3, add_comm]
  have hterm1 : (f - 1) * Nat.choose (d - 1 + Nat.log 2 (f - 1)) (d - 1) ≤
      (f - 1) * Nat.choose (d - 1 + k) (d - 1) :=
    Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.add_le_add_left hlog_pred _))
  have hch_d : 1 ≤ Nat.choose (d + (k - 1)) d := by
    have := Nat.choose_le_choose d (show d ≤ d + (k - 1) by omega)
    rw [Nat.choose_self] at this
    exact this
  have hch_dm1 : 1 ≤ Nat.choose (d - 1 + Nat.log 2 (f - 1)) (d - 1) := by
    have := Nat.choose_le_choose (d - 1)
      (show d - 1 ≤ d - 1 + Nat.log 2 (f - 1) by omega)
    rw [Nat.choose_self] at this
    exact this
  have hprod_dm1 : 2 ≤ (f - 1) * Nat.choose (d - 1 + Nat.log 2 (f - 1)) (d - 1) := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ (f - 1) * Nat.choose (d - 1 + Nat.log 2 (f - 1)) (d - 1) :=
        Nat.mul_le_mul (by omega) hch_dm1
  unfold kkBound
  simp only [hnf, hnf1, ite_false]
  rw [← hk_def]
  by_cases hh : f / 2 ≤ d
  · simp only [hh, ite_true]
    have hbig : f * Nat.choose (d + k) d =
        f * Nat.choose (d + (k - 1)) d + f * Nat.choose (d - 1 + k) (d - 1) := by
      rw [hpascal, Nat.mul_add]
    have hfd_ge : 3 ≤ f * Nat.choose (d + (k - 1)) d := by
      calc 3 = 3 * 1 := by norm_num
        _ ≤ f * Nat.choose (d + (k - 1)) d := Nat.mul_le_mul hf3 hch_d
    have hmono2 : (f - 1) * Nat.choose (d - 1 + k) (d - 1) ≤
        f * Nat.choose (d - 1 + k) (d - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [hh, ite_false, hlog_half]
    have h2mul : 2 * ((f / 2) * Nat.choose (d + (k - 1)) d) ≤
        f * Nat.choose (d + (k - 1)) d := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hprod_half : 2 ≤ (f / 2) * Nat.choose (d + (k - 1)) d := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ (f / 2) * Nat.choose (d + (k - 1)) d := Nat.mul_le_mul (by omega) hch_d
    have hbig : f * Nat.choose (d + k) d =
        f * Nat.choose (d + (k - 1)) d + f * Nat.choose (d - 1 + k) (d - 1) := by
      rw [hpascal, Nat.mul_add]
    have hmono2 : (f - 1) * Nat.choose (d - 1 + k) (d - 1) ≤
        f * Nat.choose (d - 1 + k) (d - 1) := Nat.mul_le_mul_right _ (by omega)
    omega

lemma kalai_kleitman_main :
    ∀ d : ℕ, 1 ≤ d → ∀ f : ℕ, ∀ (A : Matrix (Fin f) (Fin d) ℝ) (b : Fin f → ℝ),
      DiameterAtMost A b (kkBound d f) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d' ihd =>
    intro hd f
    induction f using Nat.strong_induction_on with
    | ind f ihf =>
      intro A b
      by_cases hfd : f ≤ d' + 1
      · intro u v hu hv
        exact reachIn_mono (Nat.zero_le _) (diameter_of_le_dim A b hfd u v hu hv)
      · push Not at hfd
        by_cases hd1 : d' = 0
        · subst hd1
          intro u v hu hv
          exact reachIn_mono (kkBound_dim_one f hfd) (diameter_dim_one A b u v hu hv)
        · have hd'1 : 1 ≤ d' := by omega
          have hd2 : 2 ≤ d' + 1 := by omega
          have hf_pos : 1 ≤ f := by omega
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          by_cases hzero : ∃ i₀ : Fin (f' + 1), A i₀ = 0
          · obtain ⟨i₀, hi₀⟩ := hzero
            intro u v hu hv
            have h1 := drop_zero_row A b i₀ hi₀ (fun A' b' => ihf f' (by omega) A' b') u v hu hv
            exact reachIn_mono (kkBound_mono_f (d' + 1) (by omega)) h1
          · push Not at hzero
            intro u v hu hv
            set K := kkBound (d' + 1) ((f' + 1) / 2) with hK_def
            set Su := activeRows A b u (K + 1) with hSu_def
            set Sv := activeRows A b v (K + 1) with hSv_def
            have hhalf_lt : (f' + 1) / 2 < f' + 1 := by omega
            by_cases hSu : Su.card ≤ (f' + 1) / 2
            · have hcol : ∀ w, ReachIn A b (K + 1) u w → ReachIn A b K u w := by
                intro w hw
                have hwv : IsVertex A b w := reachIn_isVertex hu hw
                have hball := kalai_kleitman_ball A b u hu (K + 1)
                  (fun A' b' => ihf Su.card (by omega) A' b') hwv hw
                exact reachIn_mono (kkBound_mono_f (d' + 1) hSu) hball
              obtain ⟨R, hR⟩ := simplex_connected A b hd hu hv
              have hKu := reachIn_collapse hcol R v hR
              exact reachIn_mono (kkBound_mono_f (d' + 1) (by omega)) hKu
            · by_cases hSv : Sv.card ≤ (f' + 1) / 2
              · have hcol : ∀ w, ReachIn A b (K + 1) v w → ReachIn A b K v w := by
                  intro w hw
                  have hwv : IsVertex A b w := reachIn_isVertex hv hw
                  have hball := kalai_kleitman_ball A b v hv (K + 1)
                    (fun A' b' => ihf Sv.card (by omega) A' b') hwv hw
                  exact reachIn_mono (kkBound_mono_f (d' + 1) hSv) hball
                obtain ⟨R, hR⟩ := simplex_connected A b hd hv hu
                have hKv := reachIn_collapse hcol R u hR
                exact reachIn_mono (kkBound_mono_f (d' + 1) (by omega)) (reachIn_symm hKv)
              · push Not at hSu hSv
                have hinter_ne : (Su ∩ Sv).Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  have hcard_u := Finset.card_union_add_card_inter Su Sv
                  rw [hempty, Finset.card_empty, add_zero] at hcard_u
                  have hle := Finset.card_le_univ (Su ∪ Sv)
                  rw [Fintype.card_fin] at hle
                  omega
                obtain ⟨i₀, hi₀⟩ := hinter_ne
                rw [Finset.mem_inter] at hi₀
                have hu_ex : ∃ wu, IsVertex A b wu ∧ ReachIn A b (K + 1) u wu ∧
                    i₀ ∈ tight A b wu := mem_activeRows.mp hi₀.1
                have hv_ex : ∃ wv, IsVertex A b wv ∧ ReachIn A b (K + 1) v wv ∧
                    i₀ ∈ tight A b wv := mem_activeRows.mp hi₀.2
                obtain ⟨wu, hwu, hru, hiu⟩ := hu_ex
                obtain ⟨wv, hwv, hrv, hiv⟩ := hv_ex
                have hmid := facet_reduction A b i₀ (hzero i₀) (ihd hd'1 f') hwu hwv hiu hiv
                have hpath : ReachIn A b ((K + 1) + kkBound d' f' + (K + 1)) u v :=
                  reachIn_trans (reachIn_trans hru hmid) (reachIn_symm hrv)
                have hrec := kkBound_rec hd2 hfd
                have hle_b : (K + 1) + kkBound d' f' + (K + 1) ≤ kkBound (d' + 1) (f' + 1) := by
                  simpa [hK_def] using (by omega :
                    (K + 1) + kkBound d' f' + (K + 1) ≤
                      2 * K + kkBound d' f' + 2).trans hrec
                exact reachIn_mono hle_b hpath

lemma choose_add_le_two_mul_pow {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Nat.choose (d + k) k ≤ 2 * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.choose_one_right, pow_one]
      omega
    · have hk1 : 1 ≤ k := by omega
      have hrec := Nat.add_one_mul_choose_eq (d + k) k
      have hstep : d + k + 1 ≤ (k + 1) * d := by
        have hdk : k + 1 ≤ k * d := by
          calc k + 1 ≤ k + k := by omega
            _ = k * 2 := by omega
            _ ≤ k * d := Nat.mul_le_mul_left k hd
        nlinarith
      have hmul : (k + 1) * Nat.choose (d + (k + 1)) (k + 1) ≤
          (k + 1) * (d * Nat.choose (d + k) k) := by
        calc (k + 1) * Nat.choose (d + (k + 1)) (k + 1)
            = (d + k + 1) * Nat.choose (d + k) k := by
                simpa [Nat.add_assoc, mul_comm] using hrec.symm
          _ ≤ (k + 1) * d * Nat.choose (d + k) k := Nat.mul_le_mul_right _ hstep
          _ = (k + 1) * (d * Nat.choose (d + k) k) := by ring
      have hch_le : Nat.choose (d + (k + 1)) (k + 1) ≤ d * Nat.choose (d + k) k :=
        Nat.le_of_mul_le_mul_left hmul (by omega)
      calc Nat.choose (d + (k + 1)) (k + 1)
          ≤ d * Nat.choose (d + k) k := hch_le
        _ ≤ d * (2 * d ^ k) := Nat.mul_le_mul_left d ih
        _ = 2 * d ^ (k + 1) := by rw [pow_succ]; ring

lemma kkBound_le_pow (d f : ℕ) (hd : 1 ≤ d) : kkBound d f ≤ f ^ (Nat.clog 2 d + 2) := by
  unfold kkBound
  split_ifs with hfd
  · exact Nat.zero_le _
  · push Not at hfd
    by_cases hd1 : d = 1
    · subst hd1
      have hclog : Nat.clog 2 1 = 0 := by simp
      rw [hclog, zero_add, pow_two, Nat.choose_one_right]
      have hlog_lt : Nat.log 2 f < f := Nat.log_lt_self 2 (by omega)
      have hmul : f * (1 + Nat.log 2 f) ≤ f * f := Nat.mul_le_mul_left f (by omega)
      omega
    · have hd2 : 2 ≤ d := by omega
      have hf2 : 2 ≤ f := by omega
      set k := Nat.log 2 f
      set c := Nat.clog 2 d
      have hch_sym : Nat.choose (d + k) d = Nat.choose (d + k) k := by
        rw [← Nat.choose_symm (show k ≤ d + k by omega), Nat.add_sub_cancel]
      have h1 : Nat.choose (d + k) d ≤ 2 * d ^ k := by
        rw [hch_sym]; exact choose_add_le_two_mul_pow hd2 k
      have hd_le : d ≤ 2 ^ c := Nat.le_pow_clog (by omega) d
      have h2k_le : 2 ^ k ≤ f := Nat.pow_log_le_self 2 (by omega)
      have hpow : d ^ k ≤ f ^ c := by
        calc d ^ k ≤ (2 ^ c) ^ k := Nat.pow_le_pow_left hd_le k
          _ = (2 ^ k) ^ c := pow_right_comm 2 c k
          _ ≤ f ^ c := Nat.pow_le_pow_left h2k_le c
      have hprod : f * Nat.choose (d + k) d ≤ f ^ (c + 2) := by
        calc f * Nat.choose (d + k) d
            ≤ f * (2 * d ^ k) := Nat.mul_le_mul_left f h1
          _ ≤ f * (2 * f ^ c) := Nat.mul_le_mul_left f (Nat.mul_le_mul_left 2 hpow)
          _ ≤ f * (f * f ^ c) := Nat.mul_le_mul_left f (Nat.mul_le_mul_right _ hf2)
          _ = f ^ (c + 2) := by rw [pow_succ, pow_succ]; ring
      omega

end Wave13Opt0009

theorem BR.solution : Boundless.Problems.Zip.PolynomialHirsch.Upper := by
  intro d f A b hd _ u v hu hv
  exact Wave13Opt0009.reachIn_mono (Wave13Opt0009.kkBound_le_pow d f hd)
    (Wave13Opt0009.kalai_kleitman_main d hd f A b u v hu hv)
