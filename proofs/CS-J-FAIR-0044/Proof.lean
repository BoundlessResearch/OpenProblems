import Boundless.Problems.Fair.FairConformalBeyondCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Boundless.Problems.Fair.FairConformalBeyondCoverage

open Finset

section Proofs

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma marg_nonneg (P : Population X Y) (a : Bool) (x : X) : 0 ≤ marg P a x :=
  Finset.sum_nonneg fun y _ => P.p_nonneg a x y

private lemma p_le_marg (P : Population X Y) (a : Bool) (x : X) (y : Y) :
    P.p a x y ≤ marg P a x :=
  Finset.single_le_sum (fun y' _ => P.p_nonneg a x y') (Finset.mem_univ y)

private lemma size_nonneg (P : Population X Y) {q : X → Bool → Y → ℝ}
    (hq : q ∈ Aware X Y) (a : Bool) : 0 ≤ size P q a := by
  unfold size
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (marg_nonneg P a x) (Finset.sum_nonneg fun y _ => (hq x a y).1)

private lemma wsize_nonneg (P : Population X Y) {q : X → Bool → Y → ℝ}
    (hq : q ∈ Aware X Y) : 0 ≤ wsize P q := by
  unfold wsize
  exact Finset.sum_nonneg fun a _ => mul_nonneg (P.π_nonneg a) (size_nonneg P hq a)

/-- Conditional probability p_a(y | x), defined as 0 when p_a(x) = 0. -/
private noncomputable def ratio (P : Population X Y) (a : Bool) (xy : X × Y) : ℝ :=
  if marg P a xy.1 = 0 then 0 else P.p a xy.1 xy.2 / marg P a xy.1

private lemma ratio_pos_of_p_pos (P : Population X Y) (a : Bool) {xy : X × Y}
    (hp : 0 < P.p a xy.1 xy.2) : 0 < ratio P a xy := by
  have hm : 0 < marg P a xy.1 := lt_of_lt_of_le hp (p_le_marg P a xy.1 xy.2)
  unfold ratio
  rw [ite_eq_right (ne_of_gt hm)]
  exact div_pos hp hm

private lemma ratio_mul_marg (P : Population X Y) (a : Bool) (x : X) (y : Y) :
    ratio P a (x, y) * marg P a x = P.p a x y := by
  unfold ratio
  by_cases hm : marg P a x = 0
  · rw [ite_eq_left hm, zero_mul]
    have hle : P.p a x y ≤ 0 := hm ▸ p_le_marg P a x y
    exact (le_antisymm hle (P.p_nonneg a x y)).symm
  · rw [ite_eq_right hm]
    exact div_mul_cancel₀ _ hm

/-- Any finite set can be listed without duplicates in non-increasing order of a real-valued key. -/
private lemma exists_sorted_list {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧ L.Pairwise (fun u v => f v ≤ f u) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s f hs
      have hss : s.erase m ⊂ s := Finset.erase_ssubset hm_mem
      obtain ⟨L', hnd', hmem', hpw'⟩ := ih (s.erase m) hss
      refine ⟨m :: L', ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hmL => ?_, hnd'⟩
        exact (Finset.notMem_erase m s) ((hmem' m).mp hmL)
      · intro x
        simp only [List.mem_cons, hmem', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxs⟩)
          · exact hm_mem
          · exact hxs
        · intro hxs
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨hxm, hxs⟩
      · rw [List.pairwise_cons]
        exact ⟨fun v hv => hm_max v (Finset.mem_of_mem_erase ((hmem' v).mp hv)), hpw'⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨[], List.nodup_nil, fun _ => by simp, List.Pairwise.nil⟩

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (f : α → ℝ) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Greedy Neyman–Pearson prefix construction on a descending list of positive-probability pairs:
for any `0 < t ≤ ∑_{xy ∈ L} p_a(xy)`, produces a level-set indicator `g : X × Y → [0, 1]`
supported on `L` with exact coverage `t`, threshold `lam > 0`, and at most one fractional atom. -/
private lemma greedy_prefix_exists [DecidableEq X] [DecidableEq Y]
    (P : Population X Y) (a : Bool) :
    ∀ (L : List (X × Y)), L.Nodup →
      (∀ xy ∈ L, 0 < P.p a xy.1 xy.2) →
      L.Pairwise (fun u v => ratio P a v ≤ ratio P a u) →
      ∀ (t : ℝ), 0 < t → t ≤ (L.map (fun xy => P.p a xy.1 xy.2)).sum →
      ∃ (g : X × Y → ℝ) (lam : ℝ),
        (∃ v ∈ L, lam = ratio P a v) ∧
        (∀ xy, 0 ≤ g xy ∧ g xy ≤ 1) ∧
        (∀ xy, xy ∉ L → g xy = 0) ∧
        (L.map (fun xy => P.p a xy.1 xy.2 * g xy)).sum = t ∧
        (∀ xy ∈ L, lam < ratio P a xy → g xy = 1) ∧
        (∀ xy ∈ L, ratio P a xy < lam → g xy = 0) ∧
        {xy : X × Y | 0 < g xy ∧ g xy < 1}.ncard ≤ 1 := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ t ht hle
    simp at hle
    linarith
  | cons u tl ih =>
    intro hnd hpos hpw t ht hle
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.sum_cons] at hle
    have hu_pos : 0 < P.p a u.1 u.2 := hpos u (by simp)
    by_cases htw : t ≤ P.p a u.1 u.2
    · refine ⟨fun xy => if xy = u then t / P.p a u.1 u.2 else 0, ratio P a u,
        ⟨u, by simp, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro xy
        by_cases h : xy = u
        · subst h
          simp only [ite_true]
          exact ⟨div_nonneg (le_of_lt ht) (le_of_lt hu_pos), (div_le_one hu_pos).mpr htw⟩
        · simp [h]
      · intro xy hnot
        have hne : xy ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
        simp [hne]
      · simp only [List.map_cons, List.sum_cons, ite_true]
        have htl_zero : (tl.map (fun xy => P.p a xy.1 xy.2 *
            (if xy = u then t / P.p a u.1 u.2 else 0))).sum = 0 := by
          apply List.sum_eq_zero
          intro r hr
          rw [List.mem_map] at hr
          obtain ⟨xy, hxy_tl, rfl⟩ := hr
          have hne : xy ≠ u := fun h => hnd.1 (h ▸ hxy_tl)
          simp [hne]
        rw [htl_zero, add_zero, mul_div_cancel₀ _ (ne_of_gt hu_pos)]
      · intro xy hxy hlt
        rcases List.mem_cons.mp hxy with rfl | hxy_tl
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt.mpr (hpw.1 xy hxy_tl))
      · intro xy hxy hlt
        have hne : xy ≠ u := by
          rintro rfl
          exact lt_irrefl _ hlt
        simp [hne]
      · have hsub : {xy : X × Y |
            0 < (if xy = u then t / P.p a u.1 u.2 else 0) ∧
            (if xy = u then t / P.p a u.1 u.2 else 0) < 1} ⊆ {u} := by
          intro xy hxy
          by_contra hne
          have hne' : xy ≠ u := hne
          simp [hne'] at hxy
        exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton u)) (by simp)
    · push Not at htw
      have ht' : 0 < t - P.p a u.1 u.2 := sub_pos.mpr htw
      have hle' : t - P.p a u.1 u.2 ≤ (tl.map (fun xy => P.p a xy.1 xy.2)).sum := by linarith
      obtain ⟨g', lam, ⟨v, hv_tl, rfl⟩, hg'_bnd, hg'_supp, hg'_sum, hg'_hi, hg'_lo, hg'_card⟩ :=
        ih hnd.2 (fun xy hxy => hpos xy (List.mem_cons_of_mem u hxy)) hpw.2 (t - P.p a u.1 u.2)
          ht' hle'
      refine ⟨fun xy => if xy = u then 1 else g' xy, ratio P a v,
        ⟨v, List.mem_cons_of_mem u hv_tl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro xy
        by_cases h : xy = u
        · simp [h]
        · simp only [ite_eq_right h]; exact hg'_bnd xy
      · intro xy hnot
        have hne : xy ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot' : xy ∉ tl := fun h => hnot (List.mem_cons_of_mem u h)
        simp only [ite_eq_right hne]
        exact hg'_supp xy hnot'
      · simp only [List.map_cons, List.sum_cons, ite_true, mul_one]
        have htl_eq : tl.map (fun xy => P.p a xy.1 xy.2 * (if xy = u then 1 else g' xy)) =
            tl.map (fun xy => P.p a xy.1 xy.2 * g' xy) := by
          apply List.map_congr_left
          intro xy hxy
          have hne : xy ≠ u := fun h => hnd.1 (h ▸ hxy)
          simp [hne]
        rw [htl_eq, hg'_sum]
        ring
      · intro xy hxy hlt
        by_cases h : xy = u
        · simp [h]
        · simp only [ite_eq_right h]
          rcases List.mem_cons.mp hxy with rfl | hxy_tl
          · exact absurd rfl h
          · exact hg'_hi xy hxy_tl hlt
      · intro xy hxy hlt
        have hne : xy ≠ u := by
          rintro rfl
          exact absurd hlt (not_lt.mpr (hpw.1 v hv_tl))
        simp only [ite_eq_right hne]
        rcases List.mem_cons.mp hxy with rfl | hxy_tl
        · exact absurd rfl hne
        · exact hg'_lo xy hxy_tl hlt
      · have hset_eq : {xy : X × Y | 0 < (if xy = u then (1 : ℝ) else g' xy) ∧
            (if xy = u then (1 : ℝ) else g' xy) < 1} =
            {xy : X × Y | 0 < g' xy ∧ g' xy < 1} := by
          ext xy
          by_cases h : xy = u
          · subst h
            have hgu : g' xy = 0 := hg'_supp xy hnd.1
            simp [hgu]
          · simp [h]
        rw [hset_eq]
        exact hg'_card

/-- Division-free Neyman–Pearson optimality: any level-set predictor with `lam > 0` and exact
coverage `1 - α` achieves the minimum `size` among all group-aware predictors with `cov ≥ 1 - α`. -/
private lemma level_set_size_le (P : Population X Y) (a : Bool) (α lam : ℝ) (hlam : 0 < lam)
    {q q' : X → Bool → Y → ℝ} (hq' : q' ∈ Aware X Y)
    (hcov : cov P q a = 1 - α) (hcov' : 1 - α ≤ cov P q' a)
    (hhi : ∀ x y, lam * marg P a x < P.p a x y → q x a y = 1)
    (hlo : ∀ x y, P.p a x y < lam * marg P a x → q x a y = 0) :
    size P q a ≤ size P q' a := by
  have hterm : ∀ x y, 0 ≤ (lam * marg P a x - P.p a x y) * (q' x a y - q x a y) := by
    intro x y
    rcases lt_trichotomy (lam * marg P a x) (P.p a x y) with hlt | heq | hgt
    · rw [hhi x y hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hq' x a y).2])
    · rw [heq, sub_self, zero_mul]
    · rw [hlo x y hgt]
      exact mul_nonneg (by linarith) (by linarith [(hq' x a y).1])
  have hsum_nonneg :
      0 ≤ ∑ x, ∑ y, (lam * marg P a x - P.p a x y) * (q' x a y - q x a y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hterm x y
  have hident :
      lam * (size P q' a - size P q a) =
      (∑ x, ∑ y, (lam * marg P a x - P.p a x y) * (q' x a y - q x a y)) +
      (cov P q' a - cov P q a) := by
    unfold size cov
    have hsplit : ∀ x,
        ∑ y, (lam * marg P a x - P.p a x y) * (q' x a y - q x a y) =
        lam * (marg P a x * ∑ y, q' x a y) - lam * (marg P a x * ∑ y, q x a y) -
        (∑ y, P.p a x y * q' x a y) + (∑ y, P.p a x y * q x a y) := by
      intro x
      have hexp : ∀ y,
          (lam * marg P a x - P.p a x y) * (q' x a y - q x a y) =
          (lam * marg P a x) * q' x a y - (lam * marg P a x) * q x a y -
          P.p a x y * q' x a y + P.p a x y * q x a y := fun y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hprod : 0 ≤ lam * (size P q' a - size P q a) := by linarith
  have hdiff : 0 ≤ size P q' a - size P q a := nonneg_of_mul_nonneg_right hprod hlam
  linarith

/-- Per-group construction of an optimal level-set predictor with exact coverage `1 - α` and at
most one fractional atom. -/
private lemma exists_group_optimal (P : Population X Y) (a : Bool) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ (g : X → Y → ℝ) (lam : ℝ),
      (∀ x y, 0 ≤ g x y ∧ g x y ≤ 1) ∧
      (∑ x, ∑ y, P.p a x y * g x y = 1 - α) ∧
      (∀ x y, lam * marg P a x < P.p a x y → g x y = 1) ∧
      (∀ x y, P.p a x y < lam * marg P a x → g x y = 0) ∧
      {xy : X × Y | 0 < g xy.1 xy.2 ∧ g xy.1 xy.2 < 1}.ncard ≤ 1 ∧
      (∀ q' ∈ Aware X Y, 1 - α ≤ cov P q' a →
        ∑ x, marg P a x * ∑ y, g x y ≤ size P q' a) := by
  classical
  by_cases hα_eq : α = 1
  · subst hα_eq
    refine ⟨fun _ _ => 0, 2, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro x y hlt
      have h1 : P.p a x y ≤ marg P a x := p_le_marg P a x y
      have h2 : 0 ≤ marg P a x := marg_nonneg P a x
      linarith
    · intro _ _ _; rfl
    · simp
    · intro q' hq' _
      have h0 : ∑ x : X, marg P a x * ∑ _y : Y, (0 : ℝ) = 0 := by simp
      rw [h0]
      exact size_nonneg P hq' a
  · have ht_pos : 0 < 1 - α := by linarith [lt_of_le_of_ne hα1 hα_eq]
    let S : Finset (X × Y) := Finset.univ.filter (fun xy : X × Y => 0 < P.p a xy.1 xy.2)
    obtain ⟨L, hnd, hmem, hpw⟩ := exists_sorted_list S (ratio P a)
    have hL_pos : ∀ xy ∈ L, 0 < P.p a xy.1 xy.2 := fun xy hxy =>
      (Finset.mem_filter.mp ((hmem xy).mp hxy)).2
    have hL_toFinset : L.toFinset = S := by
      ext xy
      simp [hmem]
    have hL_sum : (L.map (fun xy => P.p a xy.1 xy.2)).sum = 1 := by
      rw [list_map_sum_eq_finset_sum L hnd, hL_toFinset]
      have hsub : ∑ xy ∈ S, P.p a xy.1 xy.2 = ∑ xy : X × Y, P.p a xy.1 xy.2 := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro xy _ hnot
        have hle : P.p a xy.1 xy.2 ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ xy, hgt⟩)
        exact le_antisymm hle (P.p_nonneg a xy.1 xy.2)
      rw [hsub, Fintype.sum_prod_type]
      exact P.p_sum a
    have ht_le : 1 - α ≤ (L.map (fun xy => P.p a xy.1 xy.2)).sum := by linarith
    obtain ⟨g0, lam, ⟨v, hv_L, rfl⟩, hg0_bnd, hg0_supp, hg0_sum, hg0_hi, hg0_lo, hg0_card⟩ :=
      greedy_prefix_exists P a L hnd hL_pos hpw (1 - α) ht_pos ht_le
    have hlam_pos : 0 < ratio P a v := ratio_pos_of_p_pos P a (hL_pos v hv_L)
    let g : X → Y → ℝ := fun x y => g0 (x, y)
    have hcov_g : ∑ x, ∑ y, P.p a x y * g x y = 1 - α := by
      change ∑ x, ∑ y, P.p a x y * g0 (x, y) = 1 - α
      rw [← Fintype.sum_prod_type (f := fun xy : X × Y => P.p a xy.1 xy.2 * g0 xy)]
      have hsub : ∑ xy ∈ S, P.p a xy.1 xy.2 * g0 xy = ∑ xy : X × Y, P.p a xy.1 xy.2 * g0 xy := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro xy _ hnot
        have hnotL : xy ∉ L := fun h => hnot ((hmem xy).mp h)
        rw [hg0_supp xy hnotL, mul_zero]
      rw [← hsub, ← hL_toFinset, ← list_map_sum_eq_finset_sum L hnd]
      exact hg0_sum
    have hhi_g : ∀ x y, ratio P a v * marg P a x < P.p a x y → g x y = 1 := by
      intro x y hlt
      have hm_nonneg : 0 ≤ marg P a x := marg_nonneg P a x
      have hp_pos : 0 < P.p a x y := lt_of_le_of_lt (mul_nonneg (le_of_lt hlam_pos) hm_nonneg) hlt
      have hxy_L : (x, y) ∈ L := (hmem (x, y)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_pos⟩)
      have hm_pos : 0 < marg P a x := lt_of_lt_of_le hp_pos (p_le_marg P a x y)
      have hrat : ratio P a v < ratio P a (x, y) := by
        by_contra hle
        push Not at hle
        have hmul : ratio P a (x, y) * marg P a x ≤ ratio P a v * marg P a x :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hm_pos)
        rw [ratio_mul_marg] at hmul
        linarith
      exact hg0_hi (x, y) hxy_L hrat
    have hlo_g : ∀ x y, P.p a x y < ratio P a v * marg P a x → g x y = 0 := by
      intro x y hlt
      by_cases hxy_L : (x, y) ∈ L
      · have hp_pos : 0 < P.p a x y := hL_pos (x, y) hxy_L
        have hm_pos : 0 < marg P a x := lt_of_lt_of_le hp_pos (p_le_marg P a x y)
        have hrat : ratio P a (x, y) < ratio P a v := by
          by_contra hle
          push Not at hle
          have hmul : ratio P a v * marg P a x ≤ ratio P a (x, y) * marg P a x :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hm_pos)
          rw [ratio_mul_marg] at hmul
          linarith
        exact hg0_lo (x, y) hxy_L hrat
      · exact hg0_supp (x, y) hxy_L
    refine ⟨g, ratio P a v, fun x y => hg0_bnd (x, y), hcov_g, hhi_g, hlo_g, hg0_card, ?_⟩
    intro q' hq' hcov'
    let q : X → Bool → Y → ℝ := fun x _ y => g x y
    exact level_set_size_le P a α (ratio P a v) hlam_pos (q := q) hq' hcov_g hcov' hhi_g hlo_g

/-- Complete proof of `Goal` (Thm 2.1): equalised-coverage optimum equals `∑ a, π_a V_a(α)` and is
attained by the combined group-wise Neyman–Pearson level set with at most one fractional atom per
group. -/
theorem goal_true : Goal := by
  intro X Y _ _ P α hα0 hα1
  obtain ⟨g0, lam0, hg0_bnd, hg0_cov, hg0_hi, hg0_lo, hg0_card, hg0_opt⟩ :=
    exists_group_optimal P false α hα0 hα1
  obtain ⟨g1, lam1, hg1_bnd, hg1_cov, hg1_hi, hg1_lo, hg1_card, hg1_opt⟩ :=
    exists_group_optimal P true α hα0 hα1
  let q : X → Bool → Y → ℝ := fun x a y => if a then g1 x y else g0 x y
  have hq_aware : q ∈ Aware X Y := by
    intro x a y
    cases a
    · exact hg0_bnd x y
    · exact hg1_bnd x y
  have hq_cov : ∀ a, cov P q a = 1 - α := by
    intro a
    cases a
    · exact hg0_cov
    · exact hg1_cov
  have hq_opt : ∀ a q', q' ∈ Aware X Y → 1 - α ≤ cov P q' a → size P q a ≤ size P q' a := by
    intro a q' hq' hcov'
    cases a
    · exact hg0_opt q' hq' hcov'
    · exact hg1_opt q' hq' hcov'
  have hV_eq : ∀ a, V P α a = size P q a := by
    intro a
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨q', ⟨hq', _⟩, rfl⟩
        exact size_nonneg P hq' a
      · exact ⟨q, ⟨hq_aware, le_of_eq (hq_cov a).symm⟩, rfl⟩
    · apply le_csInf
      · exact ⟨size P q a, q, ⟨hq_aware, le_of_eq (hq_cov a).symm⟩, rfl⟩
      · rintro _ ⟨q', ⟨hq', hcov'⟩, rfl⟩
        exact hq_opt a q' hq' hcov'
  have heq_val : equalisedValue P α = wsize P q := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨q', ⟨hq', _⟩, rfl⟩
        exact wsize_nonneg P hq'
      · exact ⟨q, ⟨hq_aware, hq_cov⟩, rfl⟩
    · apply le_csInf
      · exact ⟨wsize P q, q, ⟨hq_aware, hq_cov⟩, rfl⟩
      · rintro _ ⟨q', ⟨hq', hcov'⟩, rfl⟩
        unfold wsize
        exact Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hq_opt a q' hq' (le_of_eq (hcov' a).symm)) (P.π_nonneg a)
  have hwsize_eq : wsize P q = ∑ a, P.π a * V P α a := by
    unfold wsize
    exact Finset.sum_congr rfl fun a _ => by rw [hV_eq a]
  have hq_level : IsLevelSet P q := by
    intro a
    cases a
    · exact ⟨lam0, hg0_hi, hg0_lo, hg0_card⟩
    · exact ⟨lam1, hg1_hi, hg1_lo, hg1_card⟩
  refine ⟨heq_val.trans hwsize_eq, q, hq_aware, hq_cov, heq_val.symm, hq_level⟩

end Proofs

end Boundless.Problems.Fair.FairConformalBeyondCoverage

theorem BR.solution : Boundless.Problems.Fair.FairConformalBeyondCoverage.Goal :=
  Boundless.Problems.Fair.FairConformalBeyondCoverage.goal_true
