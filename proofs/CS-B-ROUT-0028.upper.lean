import Boundless.Problems.Curated.PathTSPIntegralityRatio
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

namespace PathTSPUpper

open Finset

section Polymatroid

private def IsPolymatroid {E : Type*} [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  f ∅ = 0 ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧
    (∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B)

private def polyP {E : Type*} (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S}

private lemma polyP_convex {E : Type*} (f : Finset E → ℝ) : Convex ℝ (polyP f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e => ?_, fun S => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e))
  · calc
      ∑ e ∈ S, (a • x + b • y) e
          = a * (∑ e ∈ S, x e) + b * (∑ e ∈ S, y e) := by
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]
      _ ≤ a * f S + b * f S := add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
            (mul_le_mul_of_nonneg_left (hy.2 S) hb)
      _ = f S := by rw [← add_mul, hab, one_mul]

private lemma polyP_isClosed {E : Type*} (f : Finset E → ℝ) : IsClosed (polyP f) := by
  have h1 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have h2 : IsClosed {x : E → ℝ | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun S =>
      isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

private lemma polyP_isCompact {E : Type*} (f : Finset E → ℝ) : IsCompact (polyP f) := by
  have hbox : IsCompact (Set.univ.pi fun e : E => Set.Icc (0 : ℝ) (f {e})) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (polyP_isClosed f) fun x hx e _ => ?_
  refine ⟨hx.1 e, ?_⟩
  have := hx.2 {e}
  simpa using this

private def pref {E : Type*} [DecidableEq E] {N : ℕ} (π : Fin N ≃ E) (k : ℕ) : Finset E :=
  (univ.filter fun j : Fin N => j.1 < k).image π

private lemma pref_zero {E : Type*} [DecidableEq E] {N : ℕ} (π : Fin N ≃ E) :
    pref π 0 = ∅ := by
  simp [pref]

private lemma pref_full {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ} (π : Fin N ≃ E) :
    pref π N = univ := by
  ext e
  simp only [pref, mem_image, mem_filter, mem_univ, true_and, iff_true]
  exact ⟨π.symm e, (π.symm e).2, π.apply_symm_apply e⟩

private lemma pref_succ {E : Type*} [DecidableEq E] {N : ℕ} (π : Fin N ≃ E) (i : Fin N) :
    pref π (i.1 + 1) = insert (π i) (pref π i.1) := by
  ext e
  simp only [pref, mem_image, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · exact Or.inl (congrArg π (Fin.ext heq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private lemma not_mem_pref_self {E : Type*} [DecidableEq E] {N : ℕ} (π : Fin N ≃ E) (i : Fin N) :
    π i ∉ pref π i.1 := by
  simp only [pref, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
  intro j hj heq
  have hji : j = i := π.injective heq
  subst hji
  exact lt_irrefl _ hj

private noncomputable def greedyVec {E : Type*} [DecidableEq E] {N : ℕ}
    (f : Finset E → ℝ) (c : E → ℝ) (π : Fin N ≃ E) : E → ℝ :=
  fun e =>
    if 0 < c e then f (pref π ((π.symm e).1 + 1)) - f (pref π (π.symm e).1) else 0

private lemma greedyVec_mem_polyP {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    {f : Finset E → ℝ} (hf : IsPolymatroid f) (c : E → ℝ) (π : Fin N ≃ E) :
    greedyVec f c π ∈ polyP f := by
  rcases hf with ⟨hf0, hfmono, hfsub⟩
  refine ⟨fun e => ?_, fun A => ?_⟩
  · unfold greedyVec
    split_ifs
    · have hsub : pref π (π.symm e).1 ⊆ pref π ((π.symm e).1 + 1) := by
        rw [pref_succ]; exact subset_insert _ _
      linarith [hfmono _ _ hsub]
    · exact le_rfl
  · have hsum :
        ∑ e ∈ A, greedyVec f c π e =
          ∑ i : Fin N, if π i ∈ A then greedyVec f c π (π i) else 0 := by
      rw [← sum_filter]
      refine sum_bij (fun e _ => π.symm e) ?_ ?_ ?_ ?_
      · intro e he; simp [he]
      · intro e1 _ e2 _ h; exact π.symm.injective h
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨π i, hi, π.symm_apply_apply i⟩
      · intro e _; simp
    rw [hsum]
    have hstep : ∀ i : Fin N,
        (if π i ∈ A then greedyVec f c π (π i) else 0) ≤
          f (A ∩ pref π (i.1 + 1)) - f (A ∩ pref π i.1) := by
      intro i
      have hinc : A ∩ pref π i.1 ⊆ A ∩ pref π (i.1 + 1) := by
        refine inter_subset_inter_left ?_
        rw [pref_succ]; exact subset_insert _ _
      by_cases hA : π i ∈ A
      · simp only [hA, ite_true]
        unfold greedyVec
        simp only [Equiv.symm_apply_apply]
        split_ifs
        · have hun : (A ∩ pref π (i.1 + 1)) ∪ pref π i.1 = pref π (i.1 + 1) := by
            rw [pref_succ]
            ext x
            simp only [mem_union, mem_inter, mem_insert]
            constructor
            · rintro (⟨_, h | h⟩ | h)
              · exact Or.inl h
              · exact Or.inr h
              · exact Or.inr h
            · rintro (rfl | h)
              · exact Or.inl ⟨hA, Or.inl rfl⟩
              · exact Or.inr h
          have hint : (A ∩ pref π (i.1 + 1)) ∩ pref π i.1 = A ∩ pref π i.1 := by
            rw [pref_succ]
            ext x
            simp only [mem_inter, mem_insert]
            tauto
          have hsm := hfsub (A ∩ pref π (i.1 + 1)) (pref π i.1)
          rw [hun, hint] at hsm
          linarith
        · linarith [hfmono _ _ hinc]
      · simp only [hA, ite_false]
        linarith [hfmono _ _ hinc]
    have htele : ∀ k : ℕ, k ≤ N →
        ∑ i ∈ univ.filter (fun j : Fin N => j.1 < k),
          (f (A ∩ pref π (i.1 + 1)) - f (A ∩ pref π i.1)) =
          f (A ∩ pref π k) - f (A ∩ pref π 0) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < N := hk
        have hflt : univ.filter (fun j : Fin N => j.1 < k + 1) =
            insert ⟨k, hk'⟩ (univ.filter (fun j : Fin N => j.1 < k)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k, hk'⟩ : Fin N) ∉ univ.filter (fun j : Fin N => j.1 < k) := by
          simp
        rw [hflt, sum_insert hnot, ih (Nat.le_of_lt hk')]
        ring
    calc
      ∑ i : Fin N, (if π i ∈ A then greedyVec f c π (π i) else 0)
          ≤ ∑ i : Fin N, (f (A ∩ pref π (i.1 + 1)) - f (A ∩ pref π i.1)) :=
            sum_le_sum fun i _ => hstep i
      _ = ∑ i ∈ univ.filter (fun j : Fin N => j.1 < N),
            (f (A ∩ pref π (i.1 + 1)) - f (A ∩ pref π i.1)) := by
            congr 1; ext i; simp
      _ = f (A ∩ pref π N) - f (A ∩ pref π 0) := htele N le_rfl
      _ = f A := by rw [pref_full, pref_zero, inter_univ, inter_empty, hf0, sub_zero]

private lemma greedyVec_pref_sum {E : Type*} [DecidableEq E] {N : ℕ}
    (f : Finset E → ℝ) (hf0 : f ∅ = 0)
    (c : E → ℝ) (π : Fin N ≃ E) (hanti : ∀ i j : Fin N, i ≤ j → c (π j) ≤ c (π i))
    (k : Fin N) (hk : 0 < c (π k)) :
    ∑ e ∈ pref π (k.1 + 1), greedyVec f c π e = f (pref π (k.1 + 1)) := by
  have h1 : ∑ e ∈ pref π (k.1 + 1), greedyVec f c π e =
      ∑ j ∈ univ.filter (fun j : Fin N => j.1 < k.1 + 1), greedyVec f c π (π j) := by
    unfold pref
    rw [sum_image (fun _ _ _ _ h => π.injective h)]
  rw [h1]
  have h2 : ∀ j ∈ univ.filter (fun j : Fin N => j.1 < k.1 + 1),
      greedyVec f c π (π j) = f (pref π (j.1 + 1)) - f (pref π j.1) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have hle : j ≤ k := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
    have hpos : 0 < c (π j) := lt_of_lt_of_le hk (hanti j k hle)
    simp [greedyVec, hpos]
  rw [sum_congr rfl h2]
  have htele : ∀ m : ℕ, m ≤ N →
      ∑ j ∈ univ.filter (fun j : Fin N => j.1 < m),
        (f (pref π (j.1 + 1)) - f (pref π j.1)) = f (pref π m) - f (pref π 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < N := hm
      have hflt : univ.filter (fun j : Fin N => j.1 < m + 1) =
          insert ⟨m, hm'⟩ (univ.filter (fun j : Fin N => j.1 < m)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m, hm'⟩ : Fin N) ∉ univ.filter (fun j : Fin N => j.1 < m) := by simp
      rw [hflt, sum_insert hnot, ih (Nat.le_of_lt hm')]
      ring
  rw [htele (k.1 + 1) k.2, pref_zero, hf0, sub_zero]

private lemma greedyVec_optimal {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}
    {f : Finset E → ℝ} (hf : IsPolymatroid f)
    (c : E → ℝ) (π : Fin N ≃ E) (hanti : ∀ i j : Fin N, i ≤ j → c (π j) ≤ c (π i))
    {x : E → ℝ} (hx : x ∈ polyP f) :
    ∑ e : E, c e * x e ≤ ∑ e : E, c e * greedyVec f c π e := by
  let posC : Fin N → ℝ := fun i => max (c (π i)) 0
  let d : Fin N → ℝ := fun k =>
    if h : k.1 + 1 < N then posC k - posC ⟨k.1 + 1, h⟩ else posC k
  have hd_nonneg : ∀ k : Fin N, 0 ≤ d k := by
    intro k
    dsimp only [d]
    split_ifs with h
    · have hle : c (π ⟨k.1 + 1, h⟩) ≤ c (π k) := hanti k ⟨k.1 + 1, h⟩ (Nat.le_succ _)
      have : posC ⟨k.1 + 1, h⟩ ≤ posC k := max_le_max_right 0 hle
      linarith
    · exact le_max_right _ _
  have hposC_eq : ∀ i : Fin N, posC i = ∑ k : Fin N, if i ≤ k then d k else 0 := by
    intro i
    have htele : ∀ r : ℕ, ∀ hr : i.1 + r ≤ N,
        (∑ k ∈ univ.filter (fun k : Fin N => i.1 ≤ k.1 ∧ k.1 < i.1 + r), d k) =
          if h : i.1 + r < N then posC i - posC ⟨i.1 + r, h⟩ else posC i := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hlt : i.1 + 0 < N := by simp
        have hemp : univ.filter (fun k : Fin N => i.1 ≤ k.1 ∧ k.1 < i.1 + 0) = ∅ := by
          ext k; simp
        rw [hemp, sum_empty]
        simp only [hlt, dite_true]
        have : (⟨i.1 + 0, hlt⟩ : Fin N) = i := Fin.ext (Nat.add_zero _)
        rw [this, sub_self]
      | succ r ih =>
        intro hr
        have hlt : i.1 + r < N := by omega
        have hflt : univ.filter (fun k : Fin N => i.1 ≤ k.1 ∧ k.1 < i.1 + (r + 1)) =
            insert ⟨i.1 + r, hlt⟩
              (univ.filter (fun k : Fin N => i.1 ≤ k.1 ∧ k.1 < i.1 + r)) := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨i.1 + r, hlt⟩ : Fin N) ∉
            univ.filter (fun k : Fin N => i.1 ≤ k.1 ∧ k.1 < i.1 + r) := by
          simp
        rw [hflt, sum_insert hnot, ih (Nat.le_of_lt hlt)]
        simp only [hlt, dite_true]
        dsimp only [d]
        by_cases hnext : i.1 + r + 1 < N
        · have hnext' : i.1 + (r + 1) < N := by omega
          simp only [hnext, hnext', dite_true]
          have heq : (⟨i.1 + r + 1, hnext⟩ : Fin N) = ⟨i.1 + (r + 1), hnext'⟩ :=
            Fin.ext (Nat.add_assoc i.1 r 1)
          rw [heq]; ring
        · have hnext' : ¬ i.1 + (r + 1) < N := by omega
          simp only [hnext, hnext', dite_false]
          ring
    have hN := htele (N - i.1) (by omega)
    have heqN : i.1 + (N - i.1) = N := by omega
    rw [heqN] at hN
    simp only [lt_irrefl N, dite_false] at hN
    rw [← hN, ← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, Fin.le_def]
    omega
  have hsum_posC : ∀ y : E → ℝ,
      ∑ i : Fin N, posC i * y (π i) = ∑ k : Fin N, d k * ∑ e ∈ pref π (k.1 + 1), y e := by
    intro y
    calc
      ∑ i : Fin N, posC i * y (π i)
          = ∑ i : Fin N, (∑ k : Fin N, if i ≤ k then d k else 0) * y (π i) := by
            congr 1; ext i; rw [hposC_eq i]
      _ = ∑ i : Fin N, ∑ k : Fin N, if i ≤ k then d k * y (π i) else 0 := by
            congr 1; ext i; rw [sum_mul]; congr 1; ext k; split_ifs <;> ring
      _ = ∑ k : Fin N, ∑ i : Fin N, if i ≤ k then d k * y (π i) else 0 := sum_comm
      _ = ∑ k : Fin N, d k * ∑ i ∈ univ.filter (fun i : Fin N => i.1 < k.1 + 1), y (π i) := by
            congr 1; ext k
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun i _ => ?_
            have hiff : i ≤ k ↔ i.1 < k.1 + 1 := Nat.lt_succ_iff.symm
            simp only [hiff]
      _ = ∑ k : Fin N, d k * ∑ e ∈ pref π (k.1 + 1), y e := by
            congr 1; ext k; congr 1
            unfold pref
            rw [sum_image (fun _ _ _ _ h => π.injective h)]
  have hrew : ∀ y : E → ℝ, ∑ e : E, c e * y e = ∑ i : Fin N, c (π i) * y (π i) := fun y =>
    (Equiv.sum_comp π (fun e => c e * y e)).symm
  rw [hrew x, hrew (greedyVec f c π)]
  have hx_le : ∑ i : Fin N, c (π i) * x (π i) ≤ ∑ i : Fin N, posC i * x (π i) := by
    refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hx.1 (π i))
  have hg_eq : ∑ i : Fin N, c (π i) * greedyVec f c π (π i) =
      ∑ i : Fin N, posC i * greedyVec f c π (π i) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hpos : 0 < c (π i)
    · have : posC i = c (π i) := max_eq_left (le_of_lt hpos)
      rw [this]
    · simp [greedyVec, hpos]
  rw [hg_eq]
  refine hx_le.trans ?_
  rw [hsum_posC x, hsum_posC (greedyVec f c π)]
  refine sum_le_sum fun k _ => ?_
  by_cases hpos : 0 < c (π k)
  · rw [greedyVec_pref_sum f hf.1 c π hanti k hpos]
    exact mul_le_mul_of_nonneg_left (hx.2 (pref π (k.1 + 1))) (hd_nonneg k)
  · have hpk : posC k = 0 := max_eq_right (not_lt.mp hpos)
    have hdk : d k = 0 := by
      dsimp only [d]
      split_ifs with h
      · have hle : c (π ⟨k.1 + 1, h⟩) ≤ c (π k) := hanti k ⟨k.1 + 1, h⟩ (Nat.le_succ _)
        have hpk1 : posC ⟨k.1 + 1, h⟩ = 0 := max_eq_right (le_trans hle (not_lt.mp hpos))
        rw [hpk, hpk1, sub_self]
      · exact hpk
    rw [hdk, zero_mul, zero_mul]

private lemma exists_anti_equiv {E : Type*} [Fintype E] (c : E → ℝ) :
    ∃ π : Fin (Fintype.card E) ≃ E, ∀ i j, i ≤ j → c (π j) ≤ c (π i) := by
  let e0 : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let perm : Equiv.Perm (Fin (Fintype.card E)) := Tuple.sort fun i => -c (e0 i)
  refine ⟨perm.trans e0, fun i j hij => ?_⟩
  have hm := Tuple.monotone_sort (fun i => -c (e0 i)) hij
  dsimp only [Function.comp_apply, Equiv.trans_apply] at hm ⊢
  linarith

private lemma mem_of_forall_linear_le {E : Type*} [Fintype E] [DecidableEq E]
    {s : Set (E → ℝ)} (hc : Convex ℝ s) (hcl : IsClosed s)
    {x : E → ℝ} (h : ∀ c : E → ℝ, ∃ y ∈ s, ∑ e, c e * x e ≤ ∑ e, c e * y e) :
    x ∈ s := by
  by_contra hx
  obtain ⟨L, u, hs, hux⟩ := geometric_hahn_banach_closed_point hc hcl hx
  let c : E → ℝ := fun e => L (Pi.single e (1 : ℝ))
  have hL : ∀ z : E → ℝ, L z = ∑ e : E, c e * z e := by
    intro z
    have hz : z = ∑ e : E, z e • Pi.single e (1 : ℝ) := by
      ext a
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨y, hy, hxy⟩ := h c
  have hLy : L y < u := hs y hy
  rw [hL x] at hux
  rw [hL y] at hLy
  linarith

private lemma polyP_add {E : Type*} [Fintype E] [DecidableEq E]
    {f₁ f₂ : Finset E → ℝ} (hf₁ : IsPolymatroid f₁) (hf₂ : IsPolymatroid f₂) :
    polyP (fun S => f₁ S + f₂ S) =
      {z | ∃ x₁ ∈ polyP f₁, ∃ x₂ ∈ polyP f₂, z = x₁ + x₂} := by
  have hf12 : IsPolymatroid (fun S => f₁ S + f₂ S) := by
    refine ⟨by simp [hf₁.1, hf₂.1], fun A B h => add_le_add (hf₁.2.1 A B h) (hf₂.2.1 A B h),
      fun A B => ?_⟩
    linarith [hf₁.2.2 A B, hf₂.2.2 A B]
  let Ssum : Set (E → ℝ) := {z | ∃ x₁ ∈ polyP f₁, ∃ x₂ ∈ polyP f₂, z = x₁ + x₂}
  have hconv : Convex ℝ Ssum := by
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩ _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • y₁, polyP_convex f₁ hx₁ hy₁ ha hb hab,
      a • x₂ + b • y₂, polyP_convex f₂ hx₂ hy₂ ha hb hab, ?_⟩
    ext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomp : IsCompact Ssum := by
    have hEq : Ssum = (fun p : (E → ℝ) × (E → ℝ) => p.1 + p.2) '' (polyP f₁ ×ˢ polyP f₂) := by
      ext z
      simp only [Ssum, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨x₁, h1, x₂, h2, rfl⟩; exact ⟨x₁, x₂, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨x₁, x₂, ⟨h1, h2⟩, rfl⟩; exact ⟨x₁, h1, x₂, h2, rfl⟩
    rw [hEq]
    exact ((polyP_isCompact f₁).prod (polyP_isCompact f₂)).image continuous_add
  ext w
  constructor
  · intro hw
    refine mem_of_forall_linear_le hconv hcomp.isClosed fun c => ?_
    obtain ⟨π, hanti⟩ := exists_anti_equiv c
    have hg1 : greedyVec f₁ c π ∈ polyP f₁ := greedyVec_mem_polyP hf₁ c π
    have hg2 : greedyVec f₂ c π ∈ polyP f₂ := greedyVec_mem_polyP hf₂ c π
    have hg12 : greedyVec (fun S => f₁ S + f₂ S) c π =
        greedyVec f₁ c π + greedyVec f₂ c π := by
      ext e
      simp only [greedyVec, Pi.add_apply]
      split_ifs <;> ring
    refine ⟨greedyVec f₁ c π + greedyVec f₂ c π, ⟨_, hg1, _, hg2, rfl⟩, ?_⟩
    rw [← hg12]
    exact greedyVec_optimal hf12 c π hanti hw
  · rintro ⟨x₁, h1, x₂, h2, rfl⟩
    refine ⟨fun e => add_nonneg (h1.1 e) (h2.1 e), fun S => ?_⟩
    simp only [Pi.add_apply]
    rw [sum_add_distrib]
    exact add_le_add (h1.2 S) (h2.2 S)

private lemma polyP_smul {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroid f) {a : ℝ} (ha : 0 ≤ a) :
    ∀ w ∈ polyP (fun S => a * f S), ∃ x ∈ polyP f, w = a • x := by
  intro w hw
  rcases eq_or_lt_of_le ha with rfl | hpos
  · refine ⟨0, ⟨fun _ => le_rfl, fun S => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sum_const_zero]
      rw [← hf.1]
      exact hf.2.1 ∅ S (empty_subset S)
    · ext e
      have h1 : 0 ≤ w e := hw.1 e
      have h2 := hw.2 {e}
      simp only [sum_singleton, zero_mul] at h2
      simp only [zero_smul, Pi.zero_apply]
      linarith
  · refine ⟨a⁻¹ • w, ⟨fun e => mul_nonneg (inv_nonneg.mpr ha) (hw.1 e), fun S => ?_⟩, ?_⟩
    · have hsum : ∑ e ∈ S, (a⁻¹ • w) e = a⁻¹ * ∑ e ∈ S, w e := by
        simp [Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [hsum]
      calc
        a⁻¹ * ∑ e ∈ S, w e ≤ a⁻¹ * (a * f S) :=
          mul_le_mul_of_nonneg_left (hw.2 S) (inv_nonneg.mpr ha)
        _ = f S := by field_simp
    · ext e
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

private structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  Indep : Finset E → Prop
  indep_empty : Indep ∅
  indep_subset : ∀ {I J}, Indep J → I ⊆ J → Indep I
  indep_aug : ∀ {I J}, Indep I → Indep J → I.card < J.card →
    ∃ e ∈ J \ I, Indep (insert e I)

variable {E : Type*} [Fintype E] [DecidableEq E]

private noncomputable def FinMatroid.rank (M : FinMatroid E) (S : Finset E) : ℕ := by
  classical
  exact ((S.powerset.filter M.Indep).image Finset.card).max'
    ⟨0, mem_image.mpr ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S, M.indep_empty⟩, card_empty⟩⟩

private lemma FinMatroid.card_le_rank (M : FinMatroid E) {I S : Finset E}
    (hI : M.Indep I) (hIS : I ⊆ S) : I.card ≤ M.rank S := by
  classical
  unfold FinMatroid.rank
  exact le_max' _ _ (mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIS, hI⟩, rfl⟩)

private lemma FinMatroid.exists_indep_card_eq_rank (M : FinMatroid E) (S : Finset E) :
    ∃ I ⊆ S, M.Indep I ∧ I.card = M.rank S := by
  classical
  have hmem := max'_mem ((S.powerset.filter M.Indep).image Finset.card)
    ⟨0, mem_image.mpr ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S, M.indep_empty⟩, card_empty⟩⟩
  rcases mem_image.mp hmem with ⟨I, hI, hcard⟩
  rcases mem_filter.mp hI with ⟨hIS, hInd⟩
  exact ⟨I, mem_powerset.mp hIS, hInd, hcard⟩

private lemma FinMatroid.rank_empty (M : FinMatroid E) : M.rank ∅ = 0 := by
  obtain ⟨I, hI, _, hcard⟩ := M.exists_indep_card_eq_rank ∅
  rw [subset_empty.mp hI, card_empty] at hcard
  exact hcard.symm

private lemma FinMatroid.rank_mono (M : FinMatroid E) {A B : Finset E} (hAB : A ⊆ B) :
    M.rank A ≤ M.rank B := by
  obtain ⟨I, hIA, hInd, hcard⟩ := M.exists_indep_card_eq_rank A
  rw [← hcard]
  exact M.card_le_rank hInd (hIA.trans hAB)

private lemma FinMatroid.extend_to_rank (M : FinMatroid E) {I S : Finset E}
    (hI : M.Indep I) (hIS : I ⊆ S) :
    ∃ J, I ⊆ J ∧ J ⊆ S ∧ M.Indep J ∧ J.card = M.rank S := by
  have haux : ∀ d : ℕ, ∀ I, M.Indep I → I ⊆ S → M.rank S - I.card = d →
      ∃ J, I ⊆ J ∧ J ⊆ S ∧ M.Indep J ∧ J.card = M.rank S := by
    intro d
    induction d with
    | zero =>
      intro I hI hIS hd
      have hle := M.card_le_rank hI hIS
      exact ⟨I, Subset.rfl, hIS, hI, by omega⟩
    | succ d ih =>
      intro I hI hIS hd
      obtain ⟨K, hKS, hKind, hKcard⟩ := M.exists_indep_card_eq_rank S
      have hlt : I.card < K.card := by omega
      obtain ⟨e, he, hins⟩ := M.indep_aug hI hKind hlt
      rcases mem_sdiff.mp he with ⟨heK, heI⟩
      have hsub : insert e I ⊆ S := insert_subset (hKS heK) hIS
      have hcard : (insert e I).card = I.card + 1 := card_insert_of_notMem heI
      obtain ⟨J, hIJ, hJS, hJind, hJcard⟩ := ih (insert e I) hins hsub (by omega)
      exact ⟨J, (subset_insert e I).trans hIJ, hJS, hJind, hJcard⟩
  exact haux (M.rank S - I.card) I hI hIS rfl

private lemma FinMatroid.rank_submod (M : FinMatroid E) (A B : Finset E) :
    M.rank (A ∪ B) + M.rank (A ∩ B) ≤ M.rank A + M.rank B := by
  obtain ⟨I, hIAB, hIind, hIcard⟩ := M.exists_indep_card_eq_rank (A ∩ B)
  obtain ⟨J, hIJ, hJsub, hJind, hJcard⟩ :=
    M.extend_to_rank hIind (hIAB.trans (inter_subset_left.trans subset_union_left))
  have hJA : (J ∩ A).card ≤ M.rank A :=
    M.card_le_rank (M.indep_subset hJind inter_subset_left) inter_subset_right
  have hJB : (J ∩ B).card ≤ M.rank B :=
    M.card_le_rank (M.indep_subset hJind inter_subset_left) inter_subset_right
  have hun : (J ∩ A) ∪ (J ∩ B) = J := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr hJsub
  have hint : I ⊆ (J ∩ A) ∩ (J ∩ B) := by
    intro e he
    simp only [mem_inter]
    exact ⟨⟨hIJ he, (mem_inter.mp (hIAB he)).1⟩, ⟨hIJ he, (mem_inter.mp (hIAB he)).2⟩⟩
  have hcard_eq := card_union_add_card_inter (J ∩ A) (J ∩ B)
  rw [hun, hJcard] at hcard_eq
  have hI_le : M.rank (A ∩ B) ≤ ((J ∩ A) ∩ (J ∩ B)).card := by
    rw [← hIcard]
    exact card_le_card hint
  omega

private lemma FinMatroid.isPolymatroid_rank (M : FinMatroid E) :
    IsPolymatroid (fun S => (M.rank S : ℝ)) := by
  refine ⟨by simp [M.rank_empty], fun A B h => by dsimp only; exact_mod_cast M.rank_mono h,
    fun A B => ?_⟩
  dsimp only
  exact_mod_cast M.rank_submod A B

private def indVec (S : Finset E) : E → ℝ :=
  fun e => if e ∈ S then 1 else 0

private lemma FinMatroid.rank_insert_le (M : FinMatroid E) (S : Finset E) (e : E) :
    M.rank (insert e S) ≤ M.rank S + 1 := by
  obtain ⟨I, hIsub, hIind, hIcard⟩ := M.exists_indep_card_eq_rank (insert e S)
  have hsub : I.erase e ⊆ S := by
    intro x hx
    rcases mem_erase.mp hx with ⟨hne, hxI⟩
    rcases mem_insert.mp (hIsub hxI) with rfl | hxS
    · exact absurd rfl hne
    · exact hxS
  have hle := M.card_le_rank (M.indep_subset hIind (erase_subset e I)) hsub
  have hcard_er : I.card ≤ (I.erase e).card + 1 := by
    by_cases he : e ∈ I
    · rw [card_erase_of_mem he]; have := card_pos.mpr ⟨e, he⟩; omega
    · rw [erase_eq_of_notMem he]; omega
  omega

private lemma FinMatroid.greedyVec_eq_indVec {N : ℕ} (M : FinMatroid E)
    (c : E → ℝ) (π : Fin N ≃ E) (hanti : ∀ i j : Fin N, i ≤ j → c (π j) ≤ c (π i)) :
    ∃ I : Finset E, M.Indep I ∧
      greedyVec (fun S => (M.rank S : ℝ)) c π = indVec I := by
  classical
  let m : ℕ := (univ.filter fun i : Fin N => 0 < c (π i)).card
  have hlt_iff : ∀ i : Fin N, i.1 < m ↔ 0 < c (π i) := by
    intro i
    have hflt_eq : ∀ k : ℕ, k ≤ N → (∀ j : Fin N, j.1 < k ↔ 0 < c (π j)) → k = m := by
      intro k hkN hk
      have hset : univ.filter (fun j : Fin N => 0 < c (π j)) =
          univ.filter (fun j : Fin N => j.1 < k) := by
        ext j; simp [hk j]
      have hcard : (univ.filter (fun j : Fin N => j.1 < k)).card = min k N := by
        clear hset hk hkN
        induction k with
        | zero => simp
        | succ k ih =>
          by_cases hltN : k < N
          · have h1 : univ.filter (fun j : Fin N => j.1 < k + 1) =
                insert ⟨k, hltN⟩ (univ.filter (fun j : Fin N => j.1 < k)) := by
              ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
            have hnot : (⟨k, hltN⟩ : Fin N) ∉ univ.filter (fun j : Fin N => j.1 < k) := by simp
            rw [h1, card_insert_of_notMem hnot, ih]
            omega
          · have h1 : univ.filter (fun j : Fin N => j.1 < k + 1) =
                univ.filter (fun j : Fin N => j.1 < k) := by
              ext j; simp only [mem_filter, mem_univ, true_and]; omega
            rw [h1, ih]; omega
      dsimp only [m]
      rw [hset, hcard, min_eq_left hkN]
    by_cases hex : ∃ j : Fin N, ¬ 0 < c (π j)
    · let Sneg := univ.filter fun j : Fin N => ¬ 0 < c (π j)
      have hSne : Sneg.Nonempty := by
        rcases hex with ⟨j, hj⟩
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      let j0 := Sneg.min' hSne
      have hj0_mem : j0 ∈ Sneg := min'_mem Sneg hSne
      have hj0_neg : ¬ 0 < c (π j0) := (mem_filter.mp hj0_mem).2
      have hchar : ∀ j : Fin N, j.1 < j0.1 ↔ 0 < c (π j) := by
        intro j
        constructor
        · intro hlt
          by_contra hneg
          have hle : j0 ≤ j := min'_le Sneg j (mem_filter.mpr ⟨mem_univ _, hneg⟩)
          exact not_le_of_gt hlt hle
        · intro hpos
          by_contra hge
          have hle : j0 ≤ j := not_lt.mp hge
          have := hanti j0 j hle
          linarith [not_lt.mp hj0_neg]
      have hm_eq : j0.1 = m := hflt_eq j0.1 (Nat.le_of_lt j0.2) hchar
      rw [← hm_eq]
      exact hchar i
    · push Not at hex
      have hm_eq : N = m := hflt_eq N le_rfl fun j => ⟨fun _ => hex j, fun _ => j.2⟩
      rw [← hm_eq]
      exact ⟨fun _ => hex i, fun _ => i.2⟩
  let I : ℕ → Finset E := fun k =>
    (univ.filter fun j : Fin N => j.1 < k ∧ M.rank (pref π j.1) < M.rank (pref π (j.1 + 1))).image
      π
  have hI_prop : ∀ k ≤ N, M.Indep (I k) ∧ (I k).card = M.rank (pref π k) ∧ I k ⊆ pref π k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have : I 0 = ∅ := by simp [I]
        rw [this]; exact M.indep_empty
      · have : I 0 = ∅ := by simp [I]
        rw [this, pref_zero, card_empty, M.rank_empty]
      · simp [I]
    | succ k ih =>
      have hk' : k < N := hk
      obtain ⟨hInd, hcard, hsub⟩ := ih (Nat.le_of_lt hk')
      let i : Fin N := ⟨k, hk'⟩
      have hmono : M.rank (pref π k) ≤ M.rank (pref π (k + 1)) := by
        apply M.rank_mono; rw [pref_succ π i]; exact subset_insert _ _
      have hle1 : M.rank (pref π (k + 1)) ≤ M.rank (pref π k) + 1 := by
        rw [pref_succ π i]; exact M.rank_insert_le _ _
      by_cases hlt : M.rank (pref π k) < M.rank (pref π (k + 1))
      · have hIeq : I (k + 1) = insert (π i) (I k) := by
          ext e
          simp only [I, mem_image, mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjk | hjeq
            · exact Or.inr ⟨j, ⟨hjk, hj2⟩, rfl⟩
            · exact Or.inl (congrArg π (Fin.ext hjeq))
          · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
            · exact ⟨i, ⟨Nat.lt_succ_self k, hlt⟩, rfl⟩
            · exact ⟨j, ⟨Nat.lt_succ_of_lt hj1, hj2⟩, rfl⟩
        have hnot : π i ∉ I k := fun hm => not_mem_pref_self π i (hsub hm)
        obtain ⟨J, hJsub, hJind, hJcard⟩ := M.exists_indep_card_eq_rank (pref π (k + 1))
        have hcardlt : (I k).card < J.card := by omega
        obtain ⟨e, he, hins⟩ := M.indep_aug hInd hJind hcardlt
        rcases mem_sdiff.mp he with ⟨heJ, heIk⟩
        have he_eq : e = π i := by
          have he_mem : e ∈ insert (π i) (pref π k) := by
            rw [← pref_succ π i]; exact hJsub heJ
          rcases mem_insert.mp he_mem with rfl | hepref
          · rfl
          · exfalso
            have hle := M.card_le_rank hins (insert_subset hepref hsub)
            rw [card_insert_of_notMem heIk, hcard] at hle
            omega
        subst he_eq
        refine ⟨hIeq ▸ hins, ?_, ?_⟩
        · rw [hIeq, card_insert_of_notMem hnot, hcard]; omega
        · rw [hIeq, pref_succ π i]; exact insert_subset_insert _ hsub
      · have heq : M.rank (pref π (k + 1)) = M.rank (pref π k) := by omega
        have hIeq : I (k + 1) = I k := by
          ext e
          simp only [I, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hjk | hjeq
            · exact ⟨j, ⟨hjk, hj2⟩, rfl⟩
            · have : j = i := Fin.ext hjeq
              subst this; exact absurd hj2 hlt
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            exact ⟨j, ⟨Nat.lt_succ_of_lt hj1, hj2⟩, rfl⟩
        refine ⟨hIeq ▸ hInd, ?_, ?_⟩
        · rw [hIeq, hcard, heq]
        · rw [hIeq, pref_succ π i]; exact hsub.trans (subset_insert _ _)
  have hmN : m ≤ N := by
    dsimp only [m]
    calc
      (univ.filter fun i : Fin N => 0 < c (π i)).card ≤ (univ : Finset (Fin N)).card :=
        card_le_card (filter_subset _ _)
      _ = N := by simp
  refine ⟨I m, (hI_prop m hmN).1, ?_⟩
  ext e
  let i := π.symm e
  have he : π i = e := π.apply_symm_apply e
  have hmono : M.rank (pref π i.1) ≤ M.rank (pref π (i.1 + 1)) := by
    apply M.rank_mono; rw [pref_succ π i]; exact subset_insert _ _
  have hle1 : M.rank (pref π (i.1 + 1)) ≤ M.rank (pref π i.1) + 1 := by
    rw [pref_succ π i]; exact M.rank_insert_le _ _
  unfold greedyVec indVec
  by_cases hpos : 0 < c e
  · simp only [hpos, ite_true]
    have him : i.1 < m := (hlt_iff i).mpr (he.symm ▸ hpos)
    by_cases hlt : M.rank (pref π i.1) < M.rank (pref π (i.1 + 1))
    · have hmem : e ∈ I m := by
        simp only [I, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨i, ⟨him, hlt⟩, he⟩
      simp only [hmem, ite_true]
      have heq : M.rank (pref π (i.1 + 1)) = M.rank (pref π i.1) + 1 := by omega
      change (M.rank (pref π (i.1 + 1)) : ℝ) - (M.rank (pref π i.1) : ℝ) = 1
      rw [heq]; push_cast; ring
    · have hnot : e ∉ I m := by
        simp only [I, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        rintro j ⟨_, hj2⟩ hje
        have hji : j = i := π.injective (hje.trans he.symm)
        subst hji; exact hlt hj2
      simp only [hnot, ite_false]
      have heq : M.rank (pref π (i.1 + 1)) = M.rank (pref π i.1) := by omega
      change (M.rank (pref π (i.1 + 1)) : ℝ) - (M.rank (pref π i.1) : ℝ) = 0
      rw [heq, sub_self]
  · simp only [hpos, ite_false]
    have hnot : e ∉ I m := by
      simp only [I, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
      rintro j ⟨hj1, _⟩ hje
      have hji : j = i := π.injective (hje.trans he.symm)
      subst hji
      exact hpos (he ▸ (hlt_iff i).mp hj1)
    simp only [hnot, ite_false]

private def indepVecSet (M : FinMatroid E) : Set (E → ℝ) :=
  {v | ∃ I : Finset E, M.Indep I ∧ v = indVec I}

private lemma FinMatroid.polyP_eq_convexHull (M : FinMatroid E) :
    polyP (fun S => (M.rank S : ℝ)) = convexHull ℝ (indepVecSet M) := by
  have hfin : (indepVecSet M).Finite := by
    refine Set.Finite.subset ((Set.toFinite (Set.univ : Set (Finset E))).image indVec) ?_
    rintro v ⟨I, _, rfl⟩
    exact ⟨I, Set.mem_univ _, rfl⟩
  have hconv : Convex ℝ (convexHull ℝ (indepVecSet M)) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (indepVecSet M)) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    refine mem_of_forall_linear_le hconv hclosed fun c => ?_
    obtain ⟨π, hanti⟩ := exists_anti_equiv c
    obtain ⟨I, hIind, hg⟩ := M.greedyVec_eq_indVec c π hanti
    refine ⟨indVec I, subset_convexHull ℝ _ ⟨I, hIind, rfl⟩, ?_⟩
    rw [← hg]
    exact greedyVec_optimal M.isPolymatroid_rank c π hanti hx
  · refine convexHull_min ?_ (polyP_convex _)
    rintro v ⟨I, hIind, rfl⟩
    refine ⟨fun e => by unfold indVec; split_ifs <;> norm_num, fun S => ?_⟩
    have hsum : ∑ e ∈ S, indVec I e = ((S ∩ I).card : ℝ) := by
      unfold indVec
      rw [sum_boole]
      norm_cast
    rw [hsum]
    dsimp only
    exact_mod_cast M.card_le_rank (M.indep_subset hIind inter_subset_right) inter_subset_left

private lemma matroid_partition_fractional (M₁ M₂ : FinMatroid E) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw : ∀ X : Finset E, ∑ e ∈ X, w e ≤ a₁ * M₁.rank X + a₂ * M₂.rank X) :
    ∃ x₁ ∈ convexHull ℝ (indepVecSet M₁), ∃ x₂ ∈ convexHull ℝ (indepVecSet M₂),
      w = a₁ • x₁ + a₂ • x₂ := by
  have hf1 : IsPolymatroid (fun S => a₁ * (M₁.rank S : ℝ)) := by
    refine ⟨by simp [M₁.rank_empty],
      fun A B h => mul_le_mul_of_nonneg_left (by exact_mod_cast M₁.rank_mono h) ha₁,
      fun A B => ?_⟩
    have hsub : (M₁.rank (A ∪ B) : ℝ) + (M₁.rank (A ∩ B) : ℝ) ≤
        (M₁.rank A : ℝ) + (M₁.rank B : ℝ) := by exact_mod_cast M₁.rank_submod A B
    nlinarith
  have hf2 : IsPolymatroid (fun S => a₂ * (M₂.rank S : ℝ)) := by
    refine ⟨by simp [M₂.rank_empty],
      fun A B h => mul_le_mul_of_nonneg_left (by exact_mod_cast M₂.rank_mono h) ha₂,
      fun A B => ?_⟩
    have hsub : (M₂.rank (A ∪ B) : ℝ) + (M₂.rank (A ∩ B) : ℝ) ≤
        (M₂.rank A : ℝ) + (M₂.rank B : ℝ) := by exact_mod_cast M₂.rank_submod A B
    nlinarith
  have hw_mem : w ∈ polyP (fun S => a₁ * (M₁.rank S : ℝ) + a₂ * (M₂.rank S : ℝ)) := ⟨hw0, hw⟩
  rw [polyP_add hf1 hf2] at hw_mem
  rcases hw_mem with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  obtain ⟨x₁, hx₁, rfl⟩ := polyP_smul M₁.isPolymatroid_rank ha₁ w₁ hw₁
  obtain ⟨x₂, hx₂, rfl⟩ := polyP_smul M₂.isPolymatroid_rank ha₂ w₂ hw₂
  rw [M₁.polyP_eq_convexHull] at hx₁
  rw [M₂.polyP_eq_convexHull] at hx₂
  exact ⟨x₁, hx₁, x₂, hx₂, rfl⟩

private lemma convexHull_indep_to_list {M : FinMatroid E} {x : E → ℝ}
    (hx : x ∈ convexHull ℝ (indepVecSet M)) :
    ∃ L : List (ℝ × Finset E),
      (∀ p ∈ L, 0 < p.1 ∧ M.Indep p.2) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ e : E, x e = (L.map fun p => p.1 * indVec p.2 e).sum) := by
  classical
  let s : Finset (Finset E) := univ.filter M.Indep
  have hs_eq : indepVecSet M = ((s.image indVec : Finset (E → ℝ)) : Set (E → ℝ)) := by
    ext v
    simp only [indepVecSet, Set.mem_ofPred_eq, mem_coe, mem_image, s, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
  rw [hs_eq, Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw0, hw1, hcm⟩
  have hsum_eq : ∑ v ∈ s.image indVec, w v • v = x := by
    rw [← centerMass_eq_of_sum_1 _ _ hw1]
    exact hcm
  have hind_inj : ∀ I J : Finset E, indVec I = indVec J → I = J := by
    intro I J h
    ext e
    have he := congrFun h e
    unfold indVec at he
    by_cases hI : e ∈ I <;> by_cases hJ : e ∈ J <;> simp [hI, hJ] at he ⊢
  let posS : Finset (Finset E) := s.filter fun I => 0 < w (indVec I)
  refine ⟨posS.toList.map fun I => (w (indVec I), I), ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨I, hI, rfl⟩
    have hIm := mem_toList.mp hI
    rcases mem_filter.mp hIm with ⟨hIs, hpos⟩
    exact ⟨hpos, (mem_filter.mp hIs).2⟩
  · rw [List.map_map]
    change (posS.toList.map fun I => w (indVec I)).sum = 1
    have hto : (posS.toList.map fun I => w (indVec I)).sum = ∑ I ∈ posS, w (indVec I) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hto]
    have hfilt : ∑ I ∈ posS, w (indVec I) = ∑ I ∈ s, w (indVec I) := by
      refine sum_subset (filter_subset _ _) fun I hIs hnot => ?_
      have hge : 0 ≤ w (indVec I) := hw0 _ (mem_image_of_mem _ hIs)
      have hle : ¬ 0 < w (indVec I) := fun hp => hnot (mem_filter.mpr ⟨hIs, hp⟩)
      linarith
    rw [hfilt, ← sum_image (fun I _ J _ h => hind_inj I J h)]
    exact hw1
  · intro e
    rw [List.map_map]
    change x e = (posS.toList.map fun I => w (indVec I) * indVec I e).sum
    have hto : (posS.toList.map fun I => w (indVec I) * indVec I e).sum =
        ∑ I ∈ posS, w (indVec I) * indVec I e := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hto]
    have hfilt : ∑ I ∈ posS, w (indVec I) * indVec I e = ∑ I ∈ s, w (indVec I) * indVec I e := by
      refine sum_subset (filter_subset _ _) fun I hIs hnot => ?_
      have hge : 0 ≤ w (indVec I) := hw0 _ (mem_image_of_mem _ hIs)
      have hle : ¬ 0 < w (indVec I) := fun hp => hnot (mem_filter.mpr ⟨hIs, hp⟩)
      have hz : w (indVec I) = 0 := by linarith
      rw [hz, zero_mul]
    rw [hfilt]
    have hx_e := congrFun hsum_eq e
    rw [← hx_e, Finset.sum_apply, sum_image (fun I _ J _ h => hind_inj I J h)]
    rfl

end Polymatroid

section GraphBasics

open Boundless.Problems.Curated.PathTSPIntegralityRatio

private abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : Edge n :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma mkEdge_ends {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    ((mkEdge h).1.1 = u ∧ (mkEdge h).1.2 = v) ∨ ((mkEdge h).1.1 = v ∧ (mkEdge h).1.2 = u) := by
  unfold mkEdge
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private def incEdges {n : ℕ} (v : Fin n) : Finset (Edge n) :=
  univ.filter fun e => e.1.1 = v ∨ e.1.2 = v

private def cutEdges {n : ℕ} (U : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter fun e => (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.2 ∈ U ∧ e.1.1 ∉ U)

private def inEdges {n : ℕ} (U : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U

private def betweenEdges {n : ℕ} (A B : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter fun e => (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.2 ∈ A ∧ e.1.1 ∈ B)

private def toEdgeVec {n : ℕ} (x : Fin n → Fin n → ℝ) : Edge n → ℝ :=
  fun e => x e.1.1 e.1.2

private lemma cutEdges_compl {n : ℕ} (U : Finset (Fin n)) :
    cutEdges Uᶜ = cutEdges U := by
  ext e
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl]
  tauto

private lemma cutEdges_singleton {n : ℕ} (v : Fin n) :
    cutEdges ({v} : Finset (Fin n)) = incEdges v := by
  ext e
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  simp only [cutEdges, incEdges, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
    · exact Or.inr ⟨h2, fun h1 => hne (h1.trans h2.symm)⟩

private lemma cutEdges_empty {n : ℕ} : cutEdges (∅ : Finset (Fin n)) = ∅ := by
  ext e; simp [cutEdges]

private lemma cutEdges_univ {n : ℕ} : cutEdges (univ : Finset (Fin n)) = ∅ := by
  ext e; simp [cutEdges]

private lemma inEdges_univ {n : ℕ} : inEdges (univ : Finset (Fin n)) = univ := by
  ext e; simp [inEdges]

private lemma sum_incEdges_eq {n : ℕ} (y : Edge n → ℝ) (U : Finset (Fin n)) :
    ∑ v ∈ U, ∑ e ∈ incEdges v, y e =
      2 * ∑ e ∈ inEdges U, y e + ∑ e ∈ cutEdges U, y e := by
  have h1 : ∑ v ∈ U, ∑ e ∈ incEdges v, y e =
      ∑ e : Edge n, ∑ v ∈ U, if e.1.1 = v ∨ e.1.2 = v then y e else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [incEdges, sum_filter]
  rw [h1]
  have h2 : ∑ e ∈ inEdges U, y e =
      ∑ e : Edge n, if e.1.1 ∈ U ∧ e.1.2 ∈ U then y e else 0 := by
    rw [inEdges, sum_filter]
  have h3 : ∑ e ∈ cutEdges U, y e =
      ∑ e : Edge n, if (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.2 ∈ U ∧ e.1.1 ∉ U) then y e else 0 := by
    rw [cutEdges, sum_filter]
  rw [h2, h3, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  have hinner :
      (∑ v ∈ U, if e.1.1 = v ∨ e.1.2 = v then y e else 0) =
        (if e.1.1 ∈ U then y e else 0) + (if e.1.2 ∈ U then y e else 0) := by
    have hsplit : ∀ v ∈ U,
        (if e.1.1 = v ∨ e.1.2 = v then y e else 0) =
          (if e.1.1 = v then y e else 0) + (if e.1.2 = v then y e else 0) := by
      intro v _
      by_cases h1 : e.1.1 = v <;> by_cases h2 : e.1.2 = v
      · exact absurd (h1.trans h2.symm) hne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [sum_congr rfl hsplit, sum_add_distrib]
    simp [sum_ite_eq]
  rw [hinner]
  by_cases h1 : e.1.1 ∈ U <;> by_cases h2 : e.1.2 ∈ U <;> simp [h1, h2]
  ring

private lemma cutEdges_submod {n : ℕ} (y : Edge n → ℝ) (A B : Finset (Fin n)) :
    (∑ e ∈ cutEdges A, y e) + (∑ e ∈ cutEdges B, y e) =
      (∑ e ∈ cutEdges (A ∩ B), y e) + (∑ e ∈ cutEdges (A ∪ B), y e) +
        2 * (∑ e ∈ betweenEdges (A \ B) (B \ A), y e) := by
  simp only [cutEdges, betweenEdges, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;>
    by_cases h3 : e.1.1 ∈ B <;> by_cases h4 : e.1.2 ∈ B <;>
    simp [h1, h2, h3, h4] <;> ring

private lemma inEdges_partition {n : ℕ} (y : Edge n → ℝ) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) :
    ∑ e ∈ inEdges (A ∪ B), y e =
      (∑ e ∈ inEdges A, y e) + (∑ e ∈ inEdges B, y e) + ∑ e ∈ betweenEdges A B, y e := by
  simp only [inEdges, betweenEdges, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;>
    by_cases h3 : e.1.1 ∈ B <;> by_cases h4 : e.1.2 ∈ B
  all_goals
    first
    | exact absurd h3 (Finset.disjoint_left.mp hdisj h1)
    | exact absurd h4 (Finset.disjoint_left.mp hdisj h2)
    | simp [h1, h2, h3, h4]

private lemma lpCost_eq_sum_edge {n : ℕ} (c x : Fin n → Fin n → ℝ) :
    lpCost c x = ∑ e : Edge n, c e.1.1 e.1.2 * toEdgeVec x e := by
  unfold lpCost toEdgeVec
  rw [← Fintype.sum_prod_type']
  rw [← sum_filter]
  refine sum_bij (fun p hp => ⟨p, (mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
  · intro p _; exact mem_univ _
  · intro p1 _ p2 _ h; exact congrArg Subtype.val h
  · intro e _
    exact ⟨e.1, mem_filter.mpr ⟨mem_univ _, e.2⟩, rfl⟩
  · intro p _; rfl

private lemma cutValue_eq_sum_cutEdges {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, x i j = x j i) (U : Finset (Fin n)) :
    cutValue x U = ∑ e ∈ cutEdges U, toEdgeVec x e := by
  unfold cutValue toEdgeVec
  have hpart : ∑ i ∈ U, ∑ j ∈ Uᶜ, x i j =
      (∑ i ∈ U, ∑ j ∈ Uᶜ, if i < j then x i j else 0) +
      (∑ i ∈ U, ∑ j ∈ Uᶜ, if j < i then x i j else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  rw [hpart]
  have h1 : (∑ i ∈ U, ∑ j ∈ Uᶜ, if i < j then x i j else 0) =
      ∑ e ∈ univ.filter (fun e : Edge n => e.1.1 ∈ U ∧ e.1.2 ∉ U), x e.1.1 e.1.2 := by
    rw [← sum_product', ← sum_filter]
    refine sum_bij (fun p hp => ⟨p, (mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hmem, _⟩
      rcases mem_product.mp hmem with ⟨h1, h2⟩
      exact mem_filter.mpr ⟨mem_univ _, h1, mem_compl.mp h2⟩
    · intro p1 _ p2 _ h; exact congrArg Subtype.val h
    · intro e he
      rcases mem_filter.mp he with ⟨_, h1, h2⟩
      exact ⟨e.1, mem_filter.mpr ⟨mem_product.mpr ⟨h1, mem_compl.mpr h2⟩, e.2⟩, rfl⟩
    · intro p _; rfl
  have h2 : (∑ i ∈ U, ∑ j ∈ Uᶜ, if j < i then x i j else 0) =
      ∑ e ∈ univ.filter (fun e : Edge n => e.1.2 ∈ U ∧ e.1.1 ∉ U), x e.1.1 e.1.2 := by
    rw [← sum_product', ← sum_filter]
    refine sum_bij (fun p hp => ⟨(p.2, p.1), (mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases mem_filter.mp hp with ⟨hmem, _⟩
      rcases mem_product.mp hmem with ⟨h1, h2⟩
      exact mem_filter.mpr ⟨mem_univ _, h1, mem_compl.mp h2⟩
    · intro p1 _ p2 _ h
      have h' := congrArg Subtype.val h
      exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
    · intro e he
      rcases mem_filter.mp he with ⟨_, h1, h2⟩
      refine ⟨(e.1.2, e.1.1),
        mem_filter.mpr ⟨mem_product.mpr ⟨h1, mem_compl.mpr h2⟩, e.2⟩, ?_⟩
      ext <;> rfl
    · intro p _; exact hsym p.1 p.2
  rw [h1, h2, ← sum_union]
  · congr 1
    ext e
    simp only [cutEdges, mem_union, mem_filter, mem_univ, true_and]
  · rw [disjoint_left]
    intro e he1 he2
    rcases mem_filter.mp he1 with ⟨_, h1, h2⟩
    rcases mem_filter.mp he2 with ⟨_, h3, _⟩
    exact h2 h3

private lemma sum_row_eq_sum_incEdges {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, x i j = x j i) (hdiag : ∀ i, x i i = 0) (v : Fin n) :
    ∑ j : Fin n, x v j = ∑ e ∈ incEdges v, toEdgeVec x e := by
  rw [← cutEdges_singleton, ← cutValue_eq_sum_cutEdges hsym]
  unfold cutValue
  rw [sum_singleton]
  have hsplit : ∑ j : Fin n, x v j = x v v + ∑ j ∈ ({v} : Finset (Fin n))ᶜ, x v j := by
    have h1 : (univ : Finset (Fin n)) = insert v ({v} : Finset (Fin n))ᶜ := by
      ext j; simp
    rw [h1, sum_insert (by simp)]
  rw [hsplit, hdiag v, zero_add]

private def adjOf {n : ℕ} (F : Finset (Edge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ F, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

private def reachOf {n : ℕ} (F : Finset (Edge n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (adjOf F)

private lemma adjOf_symm {n : ℕ} {F : Finset (Edge n)} {u v : Fin n} (h : adjOf F u v) :
    adjOf F v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

private lemma reachOf_refl {n : ℕ} (F : Finset (Edge n)) (u : Fin n) : reachOf F u u :=
  Relation.ReflTransGen.refl

private lemma reachOf_trans {n : ℕ} {F : Finset (Edge n)} {u v w : Fin n}
    (h1 : reachOf F u v) (h2 : reachOf F v w) : reachOf F u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma reachOf_symm {n : ℕ} {F : Finset (Edge n)} {u v : Fin n}
    (h : reachOf F u v) : reachOf F v u := by
  induction h with
  | refl => exact reachOf_refl F _
  | tail _ hab ih => exact reachOf_trans (Relation.ReflTransGen.single (adjOf_symm hab)) ih

private lemma reachOf_mono {n : ℕ} {F G : Finset (Edge n)} (hFG : F ⊆ G) {u v : Fin n}
    (h : reachOf F u v) : reachOf G u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hend⟩ => ⟨e, hFG he, hend⟩) u v h

private lemma reachOf_of_mem {n : ℕ} {F : Finset (Edge n)} {e : Edge n} (he : e ∈ F) :
    reachOf F e.1.1 e.1.2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private noncomputable def compOf {n : ℕ} (F : Finset (Edge n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun u => reachOf F v u

private lemma mem_compOf {n : ℕ} {F : Finset (Edge n)} {v u : Fin n} :
    u ∈ compOf F v ↔ reachOf F v u := by
  classical
  simp [compOf]

private lemma self_mem_compOf {n : ℕ} (F : Finset (Edge n)) (v : Fin n) :
    v ∈ compOf F v :=
  mem_compOf.mpr (reachOf_refl F v)

private lemma compOf_eq_of_reach {n : ℕ} {F : Finset (Edge n)} {u v : Fin n}
    (h : reachOf F u v) : compOf F u = compOf F v := by
  ext w
  simp only [mem_compOf]
  exact ⟨fun hu => reachOf_trans (reachOf_symm h) hu, fun hv => reachOf_trans h hv⟩

private lemma compOf_disjoint {n : ℕ} {F : Finset (Edge n)} {u v : Fin n}
    (h : ¬ reachOf F u v) : Disjoint (compOf F u) (compOf F v) := by
  rw [disjoint_left]
  intro w hwu hwv
  exact h (reachOf_trans (mem_compOf.mp hwu) (reachOf_symm (mem_compOf.mp hwv)))

private lemma compOf_cut_empty {n : ℕ} (F : Finset (Edge n)) (v : Fin n) :
    F ∩ cutEdges (compOf F v) = ∅ := by
  ext e
  simp only [mem_inter, cutEdges, mem_filter, mem_univ, true_and, mem_compOf, notMem_empty,
    iff_false, not_and]
  intro heF hcut
  rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (reachOf_trans h1 (reachOf_of_mem heF))
  · exact h2 (reachOf_trans h1 (reachOf_symm (reachOf_of_mem heF)))

private noncomputable def compsOf {n : ℕ} (F : Finset (Edge n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.image (compOf F)

private noncomputable def numComps {n : ℕ} (F : Finset (Edge n)) : ℕ :=
  (compsOf F).card

private lemma numComps_empty (n : ℕ) : numComps (∅ : Finset (Edge n)) = n := by
  classical
  have hcomp : ∀ v : Fin n, compOf (∅ : Finset (Edge n)) v = {v} := by
    intro v
    ext u
    simp only [mem_compOf, mem_singleton]
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ hab => rcases hab with ⟨e, he, _⟩; exact absurd he (notMem_empty e)
    · rintro rfl; exact reachOf_refl _ _
  have hinj : Function.Injective (compOf (∅ : Finset (Edge n))) := by
    intro u v h
    rw [hcomp u, hcomp v] at h
    exact singleton_injective h
  unfold numComps compsOf
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

private lemma reachOf_insert_iff {n : ℕ} (F : Finset (Edge n)) (e : Edge n) (u v : Fin n) :
    reachOf (insert e F) u v ↔
      reachOf F u v ∨
      (reachOf F u e.1.1 ∧ reachOf F e.1.2 v) ∨
      (reachOf F u e.1.2 ∧ reachOf F e.1.1 v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (reachOf_refl F _)
    | tail _ hab ih =>
      rcases hab with ⟨f, hf, hend⟩
      rcases mem_insert.mp hf with rfl | hfF
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, reachOf_refl F _⟩)
          · exact Or.inr (Or.inl ⟨h1, reachOf_refl F _⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, reachOf_refl F _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, reachOf_refl F _⟩)
      · have hstep : reachOf F _ _ := Relation.ReflTransGen.single ⟨f, hfF, hend⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (reachOf_trans h1 hstep)
        · exact Or.inr (Or.inl ⟨h1, reachOf_trans h2 hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, reachOf_trans h2 hstep⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachOf_mono (subset_insert e F) h
    · exact reachOf_trans (reachOf_mono (subset_insert e F) h1)
        (reachOf_trans (reachOf_of_mem (mem_insert_self e F))
          (reachOf_mono (subset_insert e F) h2))
    · exact reachOf_trans (reachOf_mono (subset_insert e F) h1)
        (reachOf_trans (reachOf_symm (reachOf_of_mem (mem_insert_self e F)))
          (reachOf_mono (subset_insert e F) h2))

private lemma numComps_insert_of_reach {n : ℕ} {F : Finset (Edge n)} {e : Edge n}
    (h : reachOf F e.1.1 e.1.2) :
    numComps (insert e F) = numComps F := by
  have heq : compOf (insert e F) = compOf F := by
    funext v
    ext u
    simp only [mem_compOf, reachOf_insert_iff]
    constructor
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1
      · exact reachOf_trans h1 (reachOf_trans h h2)
      · exact reachOf_trans h1 (reachOf_trans (reachOf_symm h) h2)
    · exact Or.inl
  unfold numComps compsOf
  rw [heq]

private lemma numComps_insert_of_not_reach {n : ℕ} {F : Finset (Edge n)} {e : Edge n}
    (h : ¬ reachOf F e.1.1 e.1.2) :
    numComps (insert e F) + 1 = numComps F := by
  classical
  let A := compOf F e.1.1
  let B := compOf F e.1.2
  have hAB_ne : A ≠ B := by
    intro heq
    have hmem : e.1.2 ∈ A := heq ▸ self_mem_compOf F e.1.2
    exact h (mem_compOf.mp hmem)
  have hcomp_ins : ∀ v : Fin n, compOf (insert e F) v =
      if v ∈ A ∪ B then A ∪ B else compOf F v := by
    intro v
    ext u
    simp only [mem_compOf, reachOf_insert_iff]
    by_cases hv : v ∈ A ∪ B
    · simp only [hv, ite_true, mem_union, A, B, mem_compOf]
      rcases mem_union.mp hv with hvA | hvB
      · have hv1 : reachOf F v e.1.1 := reachOf_symm (mem_compOf.mp hvA)
        constructor
        · rintro (h1 | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inl (reachOf_trans (mem_compOf.mp hvA) h1)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (h1 | h2)
          · exact Or.inl (reachOf_trans hv1 h1)
          · exact Or.inr (Or.inl ⟨hv1, h2⟩)
      · have hv2 : reachOf F v e.1.2 := reachOf_symm (mem_compOf.mp hvB)
        constructor
        · rintro (h1 | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr (reachOf_trans (mem_compOf.mp hvB) h1)
          · exact Or.inr h2
          · exact Or.inl h2
        · rintro (h1 | h2)
          · exact Or.inr (Or.inr ⟨hv2, h1⟩)
          · exact Or.inl (reachOf_trans hv2 h2)
    · simp only [hv, ite_false]
      have hvA : ¬ reachOf F v e.1.1 := fun hr =>
        hv (mem_union.mpr (Or.inl (mem_compOf.mpr (reachOf_symm hr))))
      have hvB : ¬ reachOf F v e.1.2 := fun hr =>
        hv (mem_union.mpr (Or.inr (mem_compOf.mpr (reachOf_symm hr))))
      simp [hvA, hvB, mem_compOf]
  have hA_mem : A ∈ compsOf F := mem_image_of_mem _ (mem_univ _)
  have hB_mem : B ∈ compsOf F := mem_image_of_mem _ (mem_univ _)
  have hAB_not : A ∪ B ∉ ((compsOf F).erase A).erase B := by
    intro hmem
    have h1 := mem_of_mem_erase (mem_of_mem_erase hmem)
    rcases mem_image.mp h1 with ⟨v, _, hv⟩
    have hv1 : e.1.1 ∈ compOf F v := hv.symm ▸ mem_union_left B (self_mem_compOf F e.1.1)
    have hv2 : e.1.2 ∈ compOf F v := hv.symm ▸ mem_union_right A (self_mem_compOf F e.1.2)
    exact h (reachOf_trans (reachOf_symm (mem_compOf.mp hv1)) (mem_compOf.mp hv2))
  have hcomps_eq : compsOf (insert e F) = insert (A ∪ B) (((compsOf F).erase A).erase B) := by
    ext S
    simp only [compsOf, mem_image, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcomp_ins v]
      by_cases hv : v ∈ A ∪ B
      · simp [hv]
      · simp only [hv, ite_false]
        right
        refine ⟨?_, ?_, v, rfl⟩
        · intro heq
          exact hv (mem_union_right A (heq ▸ self_mem_compOf F v))
        · intro heq
          exact hv (mem_union_left B (heq ▸ self_mem_compOf F v))
    · rintro (rfl | ⟨hSB, hSA, v, rfl⟩)
      · refine ⟨e.1.1, ?_⟩
        rw [hcomp_ins]
        simp [mem_union, A, self_mem_compOf]
      · refine ⟨v, ?_⟩
        rw [hcomp_ins]
        have hv : v ∉ A ∪ B := by
          intro hmem
          rcases mem_union.mp hmem with h1 | h2
          · exact hSA (compOf_eq_of_reach (reachOf_symm (mem_compOf.mp h1)))
          · exact hSB (compOf_eq_of_reach (reachOf_symm (mem_compOf.mp h2)))
        simp [hv]
  unfold numComps
  rw [hcomps_eq, card_insert_of_notMem hAB_not,
    card_erase_of_mem (mem_erase.mpr ⟨hAB_ne.symm, hB_mem⟩), card_erase_of_mem hA_mem]
  have hcard2 : 2 ≤ (compsOf F).card := by
    have hsub : ({A, B} : Finset (Finset (Fin n))) ⊆ compsOf F := by
      intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact hA_mem
      · rw [mem_singleton.mp hS]; exact hB_mem
    have := card_le_card hsub
    rw [card_pair hAB_ne] at this
    exact this
  omega

private lemma numComps_le_insert_add_one {n : ℕ} (F : Finset (Edge n)) (e : Edge n) :
    numComps F ≤ numComps (insert e F) + 1 := by
  by_cases h : reachOf F e.1.1 e.1.2
  · rw [numComps_insert_of_reach h]; omega
  · rw [numComps_insert_of_not_reach h]

private lemma card_add_numComps_ge {n : ℕ} (F : Finset (Edge n)) :
    n ≤ F.card + numComps F := by
  induction F using Finset.induction_on with
  | empty => simp [numComps_empty]
  | insert e F he ih =>
    rw [card_insert_of_notMem he]
    have := numComps_le_insert_add_one F e
    omega

private lemma numComps_le_of_reach_imp {n : ℕ} {F G : Finset (Edge n)}
    (h : ∀ u v, reachOf F u v → reachOf G u v) :
    numComps G ≤ numComps F := by
  classical
  let mapC : Finset (Fin n) → Finset (Fin n) := fun S =>
    if hne : S.Nonempty then compOf G hne.choose else ∅
  have hsurj : compsOf G ⊆ (compsOf F).image mapC := by
    intro T hT
    rcases mem_image.mp hT with ⟨v, _, rfl⟩
    refine mem_image.mpr ⟨compOf F v, mem_image_of_mem _ (mem_univ v), ?_⟩
    have hne : (compOf F v).Nonempty := ⟨v, self_mem_compOf F v⟩
    simp only [mapC, hne, dite_true]
    have hch : reachOf F v hne.choose := mem_compOf.mp hne.choose_spec
    exact compOf_eq_of_reach (reachOf_symm (h v hne.choose hch))
  exact (card_le_card hsurj).trans card_image_le

private lemma numComps_anti {n : ℕ} {F G : Finset (Edge n)} (hFG : F ⊆ G) :
    numComps G ≤ numComps F :=
  numComps_le_of_reach_imp fun _ _ h => reachOf_mono hFG h

private def IsForest {n : ℕ} (F : Finset (Edge n)) : Prop :=
  F.card + numComps F = n

private lemma isForest_empty (n : ℕ) : IsForest (∅ : Finset (Edge n)) := by
  unfold IsForest; simp [numComps_empty]

private lemma isForest_subset {n : ℕ} {I J : Finset (Edge n)}
    (hJ : IsForest J) (hIJ : I ⊆ J) : IsForest I := by
  have haux : ∀ d : ℕ, ∀ A B : Finset (Edge n), A ⊆ B → (B \ A).card = d →
      numComps A ≤ numComps B + d := by
    intro d
    induction d with
    | zero =>
      intro A B hAB hd
      have hBA : B \ A = ∅ := card_eq_zero.mp hd
      have heq : A = B := Subset.antisymm hAB (sdiff_eq_empty_iff_subset.mp hBA)
      rw [heq]; omega
    | succ d ih =>
      intro A B hAB hd
      have hne : (B \ A).Nonempty := card_pos.mp (by omega)
      rcases hne with ⟨e, he⟩
      rcases mem_sdiff.mp he with ⟨heB, heA⟩
      have hsub : insert e A ⊆ B := insert_subset heB hAB
      have hsdiff : B \ insert e A = (B \ A).erase e := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      have hcard : (B \ insert e A).card = d := by
        rw [hsdiff, card_erase_of_mem he]; omega
      have h1 := numComps_le_insert_add_one A e
      have h2 := ih (insert e A) B hsub hcard
      omega
  have hle := haux (J \ I).card I J hIJ rfl
  have hge := card_add_numComps_ge I
  have hcard_sdiff : (J \ I).card = J.card - I.card := card_sdiff_of_subset hIJ
  have hcard_le : I.card ≤ J.card := card_le_card hIJ
  unfold IsForest at hJ ⊢
  omega

private lemma isForest_insert_iff {n : ℕ} {F : Finset (Edge n)} {e : Edge n}
    (hF : IsForest F) (he : e ∉ F) :
    IsForest (insert e F) ↔ ¬ reachOf F e.1.1 e.1.2 := by
  unfold IsForest at hF ⊢
  rw [card_insert_of_notMem he]
  constructor
  · intro hins hr
    rw [numComps_insert_of_reach hr] at hins
    omega
  · intro hnr
    have := numComps_insert_of_not_reach hnr
    omega

private lemma exists_edge_not_reach {n : ℕ} {I J : Finset (Edge n)}
    (h : numComps J < numComps I) :
    ∃ e ∈ J, ¬ reachOf I e.1.1 e.1.2 := by
  by_contra hall
  push Not at hall
  have himp : ∀ u v, reachOf J u v → reachOf I u v := by
    intro u v hrv
    induction hrv with
    | refl => exact reachOf_refl I _
    | tail _ hab ih =>
      rcases hab with ⟨e, heJ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact reachOf_trans ih (hall e heJ)
      · exact reachOf_trans ih (reachOf_symm (hall e heJ))
  exact not_le_of_gt h (numComps_le_of_reach_imp himp)

private def cycleMatroid (n : ℕ) : FinMatroid (Edge n) where
  Indep := IsForest
  indep_empty := isForest_empty n
  indep_subset := isForest_subset
  indep_aug := by
    intro I J hI hJ hlt
    have hnc : numComps J < numComps I := by unfold IsForest at hI hJ; omega
    obtain ⟨e, heJ, hnr⟩ := exists_edge_not_reach hnc
    have heI : e ∉ I := fun h => hnr (reachOf_of_mem h)
    exact ⟨e, mem_sdiff.mpr ⟨heJ, heI⟩, (isForest_insert_iff hI heI).mpr hnr⟩

private lemma cycleMatroid_rank_eq {n : ℕ} (X : Finset (Edge n)) :
    (cycleMatroid n).rank X = n - numComps X := by
  obtain ⟨I, hIX, hIf, hIcard⟩ := (cycleMatroid n).exists_indep_card_eq_rank X
  have hnc_le : numComps X ≤ numComps I := numComps_anti hIX
  have hnc_eq : numComps X = numComps I := by
    by_contra hne
    have hlt : numComps X < numComps I := lt_of_le_of_ne hnc_le hne
    obtain ⟨e, heX, hnr⟩ := exists_edge_not_reach hlt
    have heI : e ∉ I := fun h => hnr (reachOf_of_mem h)
    have hins : IsForest (insert e I) := (isForest_insert_iff hIf heI).mpr hnr
    have hle := (cycleMatroid n).card_le_rank hins (insert_subset heX hIX)
    rw [card_insert_of_notMem heI, hIcard] at hle
    omega
  change IsForest I at hIf
  unfold IsForest at hIf
  omega

private def Connected {n : ℕ} (F : Finset (Edge n)) : Prop :=
  ∀ u v : Fin n, reachOf F u v

private lemma numComps_eq_one_iff {n : ℕ} (hn : 0 < n) (F : Finset (Edge n)) :
    numComps F = 1 ↔ Connected F := by
  classical
  constructor
  · intro h1 u v
    have hA : compOf F u ∈ compsOf F := mem_image_of_mem _ (mem_univ u)
    have hB : compOf F v ∈ compsOf F := mem_image_of_mem _ (mem_univ v)
    have heq : compOf F u = compOf F v := card_le_one.mp (le_of_eq h1) _ hA _ hB
    exact mem_compOf.mp (heq ▸ self_mem_compOf F v)
  · intro hconn
    let v0 : Fin n := ⟨0, hn⟩
    have hEq : compsOf F = {compOf F v0} := by
      ext S
      simp only [compsOf, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨v, rfl⟩; exact compOf_eq_of_reach (hconn v v0)
      · rintro rfl; exact ⟨v0, rfl⟩
    unfold numComps
    rw [hEq, card_singleton]

private def IsSpanningTree {n : ℕ} (F : Finset (Edge n)) : Prop :=
  IsForest F ∧ Connected F

private lemma isSpanningTree_card {n : ℕ} (hn : 0 < n) {F : Finset (Edge n)}
    (hF : IsSpanningTree F) : F.card = n - 1 := by
  have h1 := (numComps_eq_one_iff hn F).mpr hF.2
  have h2 := hF.1
  unfold IsForest at h2
  omega

private lemma isSpanningTree_of_isForest_card {n : ℕ} (hn : 0 < n) {F : Finset (Edge n)}
    (hF : IsForest F) (hc : F.card = n - 1) : IsSpanningTree F := by
  refine ⟨hF, (numComps_eq_one_iff hn F).mp ?_⟩
  unfold IsForest at hF
  omega

private lemma forest_card_inEdges_le {n : ℕ} {F : Finset (Edge n)} (hF : IsForest F)
    {U : Finset (Fin n)} (hU : U.Nonempty) :
    (F ∩ inEdges U).card ≤ U.card - 1 := by
  classical
  have hF' : IsForest (F ∩ inEdges U) := isForest_subset hF inter_subset_left
  let G := F ∩ inEdges U
  have hiso : ∀ v ∈ Uᶜ, compOf G v = {v} := by
    intro v hv
    ext u
    simp only [mem_compOf, mem_singleton]
    constructor
    · intro hr
      induction hr with
      | refl => rfl
      | tail _ hab ih =>
        rw [ih] at hab
        rcases hab with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · have heU := (mem_filter.mp (mem_inter.mp he).2).2.1
          exact absurd (h1 ▸ heU) (mem_compl.mp hv)
        · have heU := (mem_filter.mp (mem_inter.mp he).2).2.2
          exact absurd (h2 ▸ heU) (mem_compl.mp hv)
    · rintro rfl; exact reachOf_refl G _
  rcases hU with ⟨u0, hu0⟩
  have hnot : compOf G u0 ∉ Uᶜ.image (compOf G) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨v, hv, heq⟩
    have hv_mem : u0 ∈ compOf G v := heq ▸ self_mem_compOf G u0
    rw [hiso v hv, mem_singleton] at hv_mem
    exact mem_compl.mp hv (hv_mem ▸ hu0)
  have hsub : insert (compOf G u0) (Uᶜ.image (compOf G)) ⊆ compsOf G := by
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact mem_image_of_mem _ (mem_univ u0)
    · rcases mem_image.mp hS with ⟨v, _, rfl⟩
      exact mem_image_of_mem _ (mem_univ v)
  have hinj : Set.InjOn (compOf G) (Uᶜ : Finset (Fin n)) := by
    intro v1 hv1 v2 hv2 heq
    rw [hiso v1 (mem_coe.mp hv1), hiso v2 (mem_coe.mp hv2)] at heq
    exact singleton_injective heq
  have hnc_ge : Uᶜ.card + 1 ≤ numComps G := by
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_image_of_injOn hinj] at h1
    exact h1
  have hcompl_card : Uᶜ.card + U.card = n := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  change IsForest G at hF'
  unfold IsForest at hF'
  change G.card ≤ U.card - 1
  have hUpos : 1 ≤ U.card := card_pos.mpr ⟨u0, hu0⟩
  omega

private def ConnectedOn {n : ℕ} (F : Finset (Edge n)) (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, reachOf (F ∩ inEdges U) u v

private lemma connectedOn_iff_card_eq {n : ℕ} {F : Finset (Edge n)} (hF : IsForest F)
    {U : Finset (Fin n)} (hU : U.Nonempty) :
    ConnectedOn F U ↔ (F ∩ inEdges U).card = U.card - 1 := by
  classical
  let G := F ∩ inEdges U
  have hF' : IsForest G := isForest_subset hF inter_subset_left
  have hiso : ∀ v ∈ Uᶜ, compOf G v = {v} := by
    intro v hv
    ext u
    simp only [mem_compOf, mem_singleton]
    constructor
    · intro hr
      induction hr with
      | refl => rfl
      | tail _ hab ih =>
        rw [ih] at hab
        rcases hab with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact absurd (h1 ▸ (mem_filter.mp (mem_inter.mp he).2).2.1) (mem_compl.mp hv)
        · exact absurd (h2 ▸ (mem_filter.mp (mem_inter.mp he).2).2.2) (mem_compl.mp hv)
    · rintro rfl; exact reachOf_refl G _
  have hcompl_card : Uᶜ.card + U.card = n := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ U
    rw [Fintype.card_fin] at this
    omega
  rcases hU with ⟨u0, hu0⟩
  have hUpos : 1 ≤ U.card := card_pos.mpr ⟨u0, hu0⟩
  have hinj : Set.InjOn (compOf G) (Uᶜ : Finset (Fin n)) := by
    intro v1 hv1 v2 hv2 heq
    rw [hiso v1 (mem_coe.mp hv1), hiso v2 (mem_coe.mp hv2)] at heq
    exact singleton_injective heq
  have hnot : ∀ u ∈ U, compOf G u ∉ Uᶜ.image (compOf G) := by
    intro u hu hmem
    rcases mem_image.mp hmem with ⟨v, hv, heq⟩
    have := heq ▸ self_mem_compOf G u
    rw [hiso v hv, mem_singleton] at this
    exact mem_compl.mp hv (this ▸ hu)
  constructor
  · intro hconn
    have hcomps : compsOf G = insert (compOf G u0) (Uᶜ.image (compOf G)) := by
      ext S
      simp only [compsOf, mem_image, mem_univ, true_and, mem_insert, mem_compl]
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ U
        · exact Or.inl (compOf_eq_of_reach (hconn v hv u0 hu0))
        · exact Or.inr ⟨v, hv, rfl⟩
      · rintro (rfl | ⟨v, _, rfl⟩)
        · exact ⟨u0, rfl⟩
        · exact ⟨v, rfl⟩
    have hnc : numComps G = Uᶜ.card + 1 := by
      unfold numComps
      rw [hcomps, card_insert_of_notMem (hnot u0 hu0), card_image_of_injOn hinj]
    unfold IsForest at hF'
    change G.card = U.card - 1
    omega
  · intro hcard u hu v hv
    change G.card = U.card - 1 at hcard
    by_contra hnr
    have hne : compOf G u ≠ compOf G v := fun heq =>
      hnr (mem_compOf.mp (heq ▸ self_mem_compOf G v))
    have hsub : insert (compOf G u) (insert (compOf G v) (Uᶜ.image (compOf G))) ⊆ compsOf G := by
      intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact mem_image_of_mem _ (mem_univ u)
      · rcases mem_insert.mp hS with rfl | hS
        · exact mem_image_of_mem _ (mem_univ v)
        · rcases mem_image.mp hS with ⟨w, _, rfl⟩; exact mem_image_of_mem _ (mem_univ w)
    have hnot1 : compOf G u ∉ insert (compOf G v) (Uᶜ.image (compOf G)) := by
      intro hm
      rcases mem_insert.mp hm with heq | hm
      · exact hne heq
      · exact hnot u hu hm
    have hnc_ge : Uᶜ.card + 2 ≤ numComps G := by
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem (hnot v hv),
        card_image_of_injOn hinj] at h1
      exact h1
    unfold IsForest at hF'
    omega

private lemma connectedOn_inter {n : ℕ} {F : Finset (Edge n)} (hF : IsForest F)
    {S U : Finset (Fin n)} (hS : S.Nonempty) (hU : U.Nonempty) (hSU : (S ∩ U).Nonempty)
    (hcS : ConnectedOn F S) (hcU : ConnectedOn F U) :
    ConnectedOn F (S ∩ U) := by
  have h1 : (F ∩ inEdges S).card = S.card - 1 := (connectedOn_iff_card_eq hF hS).mp hcS
  have h2 : (F ∩ inEdges U).card = U.card - 1 := (connectedOn_iff_card_eq hF hU).mp hcU
  have hsub : (F ∩ inEdges S) ∪ (F ∩ inEdges U) ⊆ F ∩ inEdges (S ∪ U) := by
    intro e he
    simp only [mem_union, mem_inter, inEdges, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨heF, h1, h2⟩ | ⟨heF, h1, h2⟩
    · exact ⟨heF, Or.inl h1, Or.inl h2⟩
    · exact ⟨heF, Or.inr h1, Or.inr h2⟩
  have hinter : (F ∩ inEdges S) ∩ (F ∩ inEdges U) = F ∩ inEdges (S ∩ U) := by
    ext e
    simp only [mem_inter, inEdges, mem_filter, mem_univ, true_and]
    tauto
  have hle_un : ((F ∩ inEdges S) ∪ (F ∩ inEdges U)).card ≤ (S ∪ U).card - 1 :=
    (card_le_card hsub).trans (forest_card_inEdges_le hF (hS.mono subset_union_left))
  have hle_in : (F ∩ inEdges (S ∩ U)).card ≤ (S ∩ U).card - 1 :=
    forest_card_inEdges_le hF hSU
  have hie1 := card_union_add_card_inter (F ∩ inEdges S) (F ∩ inEdges U)
  have hie2 := card_union_add_card_inter S U
  rw [h1, h2, hinter] at hie1
  have hSp : 1 ≤ S.card := card_pos.mpr hS
  have hUp : 1 ≤ U.card := card_pos.mpr hU
  have hSUp : 1 ≤ (S ∩ U).card := card_pos.mpr hSU
  have hSUun : 1 ≤ (S ∪ U).card := card_pos.mpr (hS.mono subset_union_left)
  exact (connectedOn_iff_card_eq hF hSU).mpr (by omega)

private lemma isForest_union_disjoint {n : ℕ} {A B : Finset (Edge n)} {U V : Finset (Fin n)}
    (hA : IsForest A) (hB : IsForest B) (hAU : A ⊆ inEdges U) (hBV : B ⊆ inEdges V)
    (hdisj : Disjoint U V) : IsForest (A ∪ B) := by
  have haux : ∀ B' : Finset (Edge n), IsForest B' → B' ⊆ inEdges V → IsForest (A ∪ B') := by
    intro B'
    induction B' using Finset.induction_on with
    | empty => intro _ _; simpa using hA
    | insert e B' he ih =>
      intro hBf hBsub
      have hB'f : IsForest B' := isForest_subset hBf (subset_insert e B')
      have hB'sub : B' ⊆ inEdges V := (subset_insert e B').trans hBsub
      have hAB' : IsForest (A ∪ B') := ih hB'f hB'sub
      have heV : e ∈ inEdges V := hBsub (mem_insert_self e B')
      have he1V : e.1.1 ∈ V := (mem_filter.mp heV).2.1
      have he2V : e.1.2 ∈ V := (mem_filter.mp heV).2.2
      have heA : e ∉ A := fun h =>
        Finset.disjoint_left.mp hdisj (mem_filter.mp (hAU h)).2.1 he1V
      have heAB' : e ∉ A ∪ B' := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact heA h1
        · exact he h2
      have hnrB' : ¬ reachOf B' e.1.1 e.1.2 := (isForest_insert_iff hB'f he).mp hBf
      have hnrAB' : ¬ reachOf (A ∪ B') e.1.1 e.1.2 := by
        intro hr
        apply hnrB'
        have hstay : ∀ x y, reachOf (A ∪ B') x y → x ∈ V → y ∈ V ∧ reachOf B' x y := by
          intro x y hxy hxV
          induction hxy with
          | refl => exact ⟨hxV, reachOf_refl B' x⟩
          | tail _ hab ih' =>
            rcases ih' with ⟨hzV, hxz⟩
            rcases hab with ⟨f, hf, hend⟩
            rcases mem_union.mp hf with hfA | hfB'
            · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd hzV (Finset.disjoint_left.mp hdisj (mem_filter.mp (hAU hfA)).2.1)
              · exact absurd hzV (Finset.disjoint_left.mp hdisj (mem_filter.mp (hAU hfA)).2.2)
            · have hfV := (mem_filter.mp (hB'sub hfB')).2
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hfV.2, reachOf_trans hxz (reachOf_of_mem hfB')⟩
              · exact ⟨hfV.1, reachOf_trans hxz (reachOf_symm (reachOf_of_mem hfB'))⟩
        exact (hstay e.1.1 e.1.2 hr he1V).2
      have hEq : A ∪ insert e B' = insert e (A ∪ B') := by
        ext x; simp only [mem_union, mem_insert]; tauto
      rw [hEq]
      exact (isForest_insert_iff hAB' heAB').mpr hnrAB'
  exact haux B hB hBV

private lemma spanningTree_erase_cut_unique {n : ℕ} (hn : 0 < n) {S : Finset (Edge n)}
    (hS : IsSpanningTree S) {e : Edge n} (he : e ∈ S) {U C : Finset (Fin n)} {s t : Fin n}
    (hsU : s ∈ U) (htU : t ∉ U) (hsC : s ∈ C) (htC : t ∉ C)
    (hSU : S ∩ cutEdges U = {e}) (hSC : S ∩ cutEdges C = {e}) : U = C := by
  let F := S.erase e
  have hFf : IsForest F := isForest_subset hS.1 (erase_subset e S)
  have hS_ins : insert e F = S := insert_erase he
  have hnr : ¬ reachOf F e.1.1 e.1.2 := by
    have := (isForest_insert_iff hFf (notMem_erase e S)).mp (hS_ins ▸ hS.1)
    exact this
  have hnc2 : numComps F = 2 := by
    have h1 := numComps_insert_of_not_reach hnr
    rw [hS_ins, (numComps_eq_one_iff hn S).mpr hS.2] at h1
    omega
  have hcover : ∀ v : Fin n, reachOf F e.1.1 v ∨ reachOf F e.1.2 v := by
    intro v
    have hv := hS.2 e.1.1 v
    rw [← hS_ins, reachOf_insert_iff] at hv
    rcases hv with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h1 hnr
  have hcut_eq : ∀ W : Finset (Fin n), s ∈ W → t ∉ W → S ∩ cutEdges W = {e} →
      W = compOf F s := by
    intro W hsW htW hSW
    have hFW : F ∩ cutEdges W = ∅ := by
      ext f
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hfF hfW
      have hfS : f ∈ S ∩ cutEdges W := mem_inter.mpr ⟨mem_of_mem_erase hfF, hfW⟩
      rw [hSW, mem_singleton] at hfS
      exact (mem_erase.mp hfF).1 hfS
    have hcomp_sub : ∀ x y, reachOf F x y → (x ∈ W ↔ y ∈ W) := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | tail _ hab ih =>
        rcases hab with ⟨f, hfF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hnot : f ∉ cutEdges W := fun hc =>
            notMem_empty f (hFW ▸ mem_inter.mpr ⟨hfF, hc⟩)
          simp only [cutEdges, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hnot
          tauto
        · have hnot : f ∉ cutEdges W := fun hc =>
            notMem_empty f (hFW ▸ mem_inter.mpr ⟨hfF, hc⟩)
          simp only [cutEdges, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at hnot
          tauto
    have hst : ¬ reachOf F s t := fun hr => htW ((hcomp_sub s t hr).mp hsW)
    ext v
    simp only [mem_compOf]
    constructor
    · intro hvW
      rcases hcover s with hs1 | hs2 <;> rcases hcover t with ht1 | ht2 <;>
        rcases hcover v with hv1 | hv2
      · exact absurd (reachOf_trans (reachOf_symm hs1) ht1) hst
      · exact absurd (reachOf_trans (reachOf_symm hs1) ht1) hst
      · exact reachOf_trans (reachOf_symm hs1) hv1
      · exact absurd ((hcomp_sub t v (reachOf_trans (reachOf_symm ht2) hv2)).mpr hvW) htW
      · exact absurd ((hcomp_sub t v (reachOf_trans (reachOf_symm ht1) hv1)).mpr hvW) htW
      · exact reachOf_trans (reachOf_symm hs2) hv2
      · exact absurd (reachOf_trans (reachOf_symm hs2) ht2) hst
      · exact absurd (reachOf_trans (reachOf_symm hs2) ht2) hst
    · intro hsv
      exact (hcomp_sub s v hsv).mp hsW
  rw [hcut_eq U hsU htU hSU, hcut_eq C hsC htC hSC]

private def IsSp {n : ℕ} (x : Edge n → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧
  (∀ U : Finset (Fin n), U.Nonempty → ∑ e ∈ inEdges U, x e ≤ (U.card : ℝ) - 1) ∧
  ∑ e : Edge n, x e = (n : ℝ) - 1

private lemma isSp_mem_convexHull_spanningTrees {n : ℕ} (hn : 0 < n) {x : Edge n → ℝ}
    (hx : IsSp x) :
    ∃ L : List (ℝ × Finset (Edge n)),
      (∀ p ∈ L, 0 < p.1 ∧ IsSpanningTree p.2) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ e : Edge n, x e = (L.map fun p => p.1 * indVec p.2 e).sum) := by
  classical
  have hpoly : x ∈ polyP (fun X => ((cycleMatroid n).rank X : ℝ)) := by
    refine ⟨hx.1, fun X => ?_⟩
    dsimp only
    rw [cycleMatroid_rank_eq X]
    have hX_sub : X ⊆ (compsOf X).biUnion inEdges := by
      intro e heX
      refine mem_biUnion.mpr ⟨compOf X e.1.1, mem_image_of_mem _ (mem_univ _), ?_⟩
      exact mem_filter.mpr
        ⟨mem_univ _, self_mem_compOf X e.1.1, mem_compOf.mpr (reachOf_of_mem heX)⟩
    have hpw : (compsOf X : Set (Finset (Fin n))).PairwiseDisjoint inEdges := by
      intro A hA B hB hAB
      rcases mem_image.mp hA with ⟨u, _, rfl⟩
      rcases mem_image.mp hB with ⟨v, _, rfl⟩
      have hnr : ¬ reachOf X u v := fun hr => hAB (compOf_eq_of_reach hr)
      rw [Function.onFun, disjoint_left]
      intro e heA heB
      exact Finset.disjoint_left.mp (compOf_disjoint hnr)
        (mem_filter.mp heA).2.1 (mem_filter.mp heB).2.1
    have hsum_le : ∑ e ∈ X, x e ≤ ∑ C ∈ compsOf X, ∑ e ∈ inEdges C, x e := by
      calc
        ∑ e ∈ X, x e ≤ ∑ e ∈ (compsOf X).biUnion inEdges, x e :=
          sum_le_sum_of_subset_of_nonneg hX_sub fun e _ _ => hx.1 e
        _ = ∑ C ∈ compsOf X, ∑ e ∈ inEdges C, x e := sum_biUnion hpw
    have hcard_sum : ∑ C ∈ compsOf X, C.card = n := by
      have hdisj : (compsOf X : Set (Finset (Fin n))).PairwiseDisjoint id := by
        intro A hA B hB hAB
        rcases mem_image.mp hA with ⟨u, _, rfl⟩
        rcases mem_image.mp hB with ⟨v, _, rfl⟩
        exact compOf_disjoint fun hr => hAB (compOf_eq_of_reach hr)
      have hun : (compsOf X).biUnion id = univ := by
        ext v
        simp only [mem_biUnion, id_eq, mem_univ, iff_true]
        exact ⟨compOf X v, mem_image_of_mem _ (mem_univ v), self_mem_compOf X v⟩
      calc
        ∑ C ∈ compsOf X, C.card = ((compsOf X).biUnion id).card := (card_biUnion hdisj).symm
        _ = n := by rw [hun, card_univ, Fintype.card_fin]
    have hnc_le : numComps X ≤ n := by
      have := card_add_numComps_ge X
      have h0 : 0 ≤ X.card := Nat.zero_le _
      have hle : numComps X ≤ (univ : Finset (Fin n)).card := by
        unfold numComps compsOf; exact card_image_le
      simpa using hle
    calc
      ∑ e ∈ X, x e ≤ ∑ C ∈ compsOf X, ∑ e ∈ inEdges C, x e := hsum_le
      _ ≤ ∑ C ∈ compsOf X, ((C.card : ℝ) - 1) := by
          refine sum_le_sum fun C hC => ?_
          rcases mem_image.mp hC with ⟨v, _, rfl⟩
          exact hx.2.1 _ ⟨v, self_mem_compOf X v⟩
      _ = (∑ C ∈ compsOf X, (C.card : ℝ)) - (numComps X : ℝ) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; rfl
      _ = (n : ℝ) - (numComps X : ℝ) := by rw [← Nat.cast_sum, hcard_sum]
      _ = ((n - numComps X : ℕ) : ℝ) := by rw [Nat.cast_sub hnc_le]
  rw [(cycleMatroid n).polyP_eq_convexHull] at hpoly
  obtain ⟨L, hLpos, hLsum, hLx⟩ := convexHull_indep_to_list hpoly
  refine ⟨L, fun p hp => ?_, hLsum, hLx⟩
  have hpf := (hLpos p hp).2
  have hp_pos := (hLpos p hp).1
  refine ⟨hp_pos, isSpanningTree_of_isForest_card hn hpf ?_⟩
  have hle_all : ∀ q ∈ L, (q.2.card : ℝ) ≤ (n : ℝ) - 1 := by
    intro q hq
    have hqf : IsForest q.2 := (hLpos q hq).2
    have hq_le := forest_card_inEdges_le hqf (U := univ) ⟨⟨0, hn⟩, mem_univ _⟩
    rw [inEdges_univ, inter_univ, card_univ, Fintype.card_fin] at hq_le
    have : (q.2.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hq_le
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  have htot : (L.map fun q => q.1 * (q.2.card : ℝ)).sum = (n : ℝ) - 1 := by
    have hsum_e : ∑ e : Edge n, x e =
        (L.map fun q => q.1 * ∑ e : Edge n, indVec q.2 e).sum := by
      have hrew : ∀ e : Edge n, x e = (L.map fun q => q.1 * indVec q.2 e).sum := hLx
      simp_rw [hrew]
      clear hrew hLx hLpos hLsum hle_all hpoly hx hpf hp_pos hp p
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, mul_sum]
    have hind_card : ∀ S : Finset (Edge n), ∑ e : Edge n, indVec S e = (S.card : ℝ) := by
      intro S
      unfold indVec
      rw [sum_boole]
      norm_cast
      rw [filter_mem_eq_inter, univ_inter]
    simp_rw [hind_card] at hsum_e
    rw [← hsum_e, hx.2.2]
  have heq_p : (p.2.card : ℝ) = (n : ℝ) - 1 := by
    by_contra hne
    have hlt : (p.2.card : ℝ) < (n : ℝ) - 1 := lt_of_le_of_ne (hle_all p hp) hne
    have hstrict : ∀ M : List (ℝ × Finset (Edge n)),
        (∀ q ∈ M, 0 < q.1 ∧ (q.2.card : ℝ) ≤ (n : ℝ) - 1) →
        (∃ q ∈ M, (q.2.card : ℝ) < (n : ℝ) - 1) →
        (M.map fun q => q.1 * (q.2.card : ℝ)).sum < (M.map Prod.fst).sum * ((n : ℝ) - 1) := by
      intro M
      induction M with
      | nil => rintro _ ⟨q, hq, _⟩; simp at hq
      | cons a tl ih =>
        intro hall hex
        simp only [List.map_cons, List.sum_cons, add_mul]
        have ha := hall a (List.mem_cons_self)
        have htl_all : ∀ q ∈ tl, 0 < q.1 ∧ (q.2.card : ℝ) ≤ (n : ℝ) - 1 :=
          fun q hq => hall q (List.mem_cons_of_mem a hq)
        have htl_le : (tl.map fun q => q.1 * (q.2.card : ℝ)).sum ≤
            (tl.map Prod.fst).sum * ((n : ℝ) - 1) := by
          clear ih hex hall ha a
          induction tl with
          | nil => simp
          | cons b tl' ih' =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have hb := htl_all b List.mem_cons_self
            have h1 : b.1 * (b.2.card : ℝ) ≤ b.1 * ((n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hb.2 (le_of_lt hb.1)
            have h2 := ih' fun q hq => htl_all q (List.mem_cons_of_mem b hq)
            linarith
        rcases hex with ⟨q, hq, hqlt⟩
        rcases List.mem_cons.mp hq with rfl | hqtl
        · have h1 : q.1 * (q.2.card : ℝ) < q.1 * ((n : ℝ) - 1) :=
            mul_lt_mul_of_pos_left hqlt ha.1
          linarith
        · have h1 : a.1 * (a.2.card : ℝ) ≤ a.1 * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left ha.2 (le_of_lt ha.1)
          have h2 := ih htl_all ⟨q, hqtl, hqlt⟩
          linarith
    have hst := hstrict L (fun q hq => ⟨(hLpos q hq).1, hle_all q hq⟩) ⟨p, hp, hlt⟩
    rw [hLsum, one_mul] at hst
    linarith
  have hcast : (p.2.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; exact heq_p
  exact_mod_cast hcast

private structure Chain (n : ℕ) where
  k : ℕ
  V : Fin (k + 1) → Finset (Fin n)
  ne_zero : (V 0).Nonempty
  strict_mono : ∀ i : Fin k, V i.castSucc ⊂ V i.succ
  lt_univ : V (Fin.last k) ⊂ univ

private lemma Chain.mono {n : ℕ} (C : Chain n) {i j : Fin (C.k + 1)} (hij : i ≤ j) :
    C.V i ⊆ C.V j := by
  have haux : ∀ d : ℕ, ∀ i j : Fin (C.k + 1), j.1 = i.1 + d → C.V i ⊆ C.V j := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have : i = j := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro i j h
      have hlt : i.1 + d < C.k := by omega
      let mid : Fin (C.k + 1) := ⟨i.1 + d, by omega⟩
      have h1 : C.V i ⊆ C.V mid := ih i mid rfl
      have h2 : C.V mid ⊂ C.V j := by
        have hstep := C.strict_mono ⟨i.1 + d, hlt⟩
        have hm : (⟨i.1 + d, hlt⟩ : Fin C.k).castSucc = mid := Fin.ext rfl
        have hj : (⟨i.1 + d, hlt⟩ : Fin C.k).succ = j := Fin.ext (by simp; omega)
        rw [hm, hj] at hstep
        exact hstep
      exact h1.trans h2.1
  exact haux (j.1 - i.1) i j (by have : i.1 ≤ j.1 := hij; omega)

private lemma Chain.strict_mono_lt {n : ℕ} (C : Chain n) {i j : Fin (C.k + 1)} (hij : i < j) :
    C.V i ⊂ C.V j := by
  have hlt : i.1 < C.k := by omega
  have h1 : C.V i ⊂ C.V (⟨i.1, hlt⟩ : Fin C.k).succ := C.strict_mono ⟨i.1, hlt⟩
  have h2 : C.V (⟨i.1, hlt⟩ : Fin C.k).succ ⊆ C.V j := C.mono (by change i.1 + 1 ≤ j.1; omega)
  exact Finset.ssubset_of_ssubset_of_subset h1 h2

private def lvl {n : ℕ} (C : Chain n) (v : Fin n) : ℕ :=
  (univ.filter fun i : Fin (C.k + 1) => v ∉ C.V i).card

private lemma lvl_le_iff {n : ℕ} (C : Chain n) (v : Fin n) (i : Fin (C.k + 1)) :
    lvl C v ≤ i.1 ↔ v ∈ C.V i := by
  have hcard_lt : (univ.filter fun j : Fin (C.k + 1) => j.1 < i.1).card = i.1 := by
    have haux : ∀ m ≤ C.k + 1, (univ.filter fun j : Fin (C.k + 1) => j.1 < m).card = m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hflt : univ.filter (fun j : Fin (C.k + 1) => j.1 < m + 1) =
            insert ⟨m, hm⟩ (univ.filter fun j : Fin (C.k + 1) => j.1 < m) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hflt, card_insert_of_notMem (by simp), ih (Nat.le_of_lt hm)]
    exact haux i.1 (Nat.le_of_lt i.2)
  constructor
  · intro hle
    by_contra hnot
    have hsub : univ.filter (fun j : Fin (C.k + 1) => j.1 < i.1 + 1) ⊆
        univ.filter (fun j : Fin (C.k + 1) => v ∉ C.V j) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      intro hvj
      exact hnot (C.mono (show j ≤ i from Nat.lt_succ_iff.mp hj) hvj)
    have hcard_le := card_le_card hsub
    have hflt : univ.filter (fun j : Fin (C.k + 1) => j.1 < i.1 + 1) =
        insert i (univ.filter fun j : Fin (C.k + 1) => j.1 < i.1) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hflt, card_insert_of_notMem (by simp), hcard_lt] at hcard_le
    unfold lvl at hle
    omega
  · intro hv
    have hsub : univ.filter (fun j : Fin (C.k + 1) => v ∉ C.V j) ⊆
        univ.filter (fun j : Fin (C.k + 1) => j.1 < i.1) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hge
      exact hj (C.mono (show i ≤ j from not_lt.mp hge) hv)
    calc
      lvl C v ≤ (univ.filter fun j : Fin (C.k + 1) => j.1 < i.1).card := card_le_card hsub
      _ = i.1 := hcard_lt

private lemma lvl_lt {n : ℕ} (C : Chain n) (v : Fin n) : lvl C v < C.k + 2 := by
  unfold lvl
  have hle : (univ.filter fun i : Fin (C.k + 1) => v ∉ C.V i).card ≤ C.k + 1 := by
    calc
      _ ≤ (univ : Finset (Fin (C.k + 1))).card := card_le_card (filter_subset _ _)
      _ = C.k + 1 := by simp
  omega

private def levelSet {n : ℕ} (C : Chain n) (r : ℕ) : Finset (Fin n) :=
  univ.filter fun v => lvl C v = r

private lemma levelSet_zero {n : ℕ} (C : Chain n) : levelSet C 0 = C.V 0 := by
  ext v
  simp only [levelSet, mem_filter, mem_univ, true_and]
  have := lvl_le_iff C v 0
  simp only [Fin.val_zero, Nat.le_zero] at this
  exact this

private lemma levelSet_succ {n : ℕ} (C : Chain n) (i : Fin C.k) :
    levelSet C (i.1 + 1) = C.V i.succ \ C.V i.castSucc := by
  ext v
  simp only [levelSet, mem_filter, mem_univ, true_and, mem_sdiff]
  have h1 := lvl_le_iff C v i.succ
  have h2 := lvl_le_iff C v i.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
  rw [← h1, ← h2]
  omega

private lemma levelSet_last {n : ℕ} (C : Chain n) :
    levelSet C (C.k + 1) = (C.V (Fin.last C.k))ᶜ := by
  ext v
  simp only [levelSet, mem_filter, mem_univ, true_and, mem_compl]
  have h1 := lvl_le_iff C v (Fin.last C.k)
  have h2 := lvl_lt C v
  simp only [Fin.val_last] at h1
  rw [← h1]
  omega

private lemma levelSet_nonempty {n : ℕ} (C : Chain n) (r : Fin (C.k + 2)) :
    (levelSet C r.1).Nonempty := by
  by_cases h0 : r.1 = 0
  · rw [h0, levelSet_zero]; exact C.ne_zero
  · by_cases hlast : r.1 = C.k + 1
    · rw [hlast, levelSet_last]
      obtain ⟨v, _, hv⟩ := exists_of_ssubset C.lt_univ
      exact ⟨v, mem_compl.mpr hv⟩
    · have hlt : r.1 - 1 < C.k := by omega
      have heq : r.1 = (⟨r.1 - 1, hlt⟩ : Fin C.k).1 + 1 := by simp; omega
      rw [heq, levelSet_succ]
      obtain ⟨v, hv1, hv2⟩ := exists_of_ssubset (C.strict_mono ⟨r.1 - 1, hlt⟩)
      exact ⟨v, mem_sdiff.mpr ⟨hv1, hv2⟩⟩

private def gaoEdges {n : ℕ} (C : Chain n) (i : Fin (C.k + 1)) : Finset (Edge n) :=
  univ.filter fun e =>
    (lvl C e.1.1 = i.1 ∧ lvl C e.1.2 = i.1 + 1) ∨
    (lvl C e.1.2 = i.1 ∧ lvl C e.1.1 = i.1 + 1)

private lemma mem_cutEdges_chain_iff {n : ℕ} (C : Chain n) (i : Fin (C.k + 1)) (e : Edge n) :
    e ∈ cutEdges (C.V i) ↔
      (lvl C e.1.1 ≤ i.1 ∧ i.1 < lvl C e.1.2) ∨
      (lvl C e.1.2 ≤ i.1 ∧ i.1 < lvl C e.1.1) := by
  simp only [cutEdges, mem_filter, mem_univ, true_and, ← lvl_le_iff, not_le]

private lemma gaoEdges_subset_cutEdges {n : ℕ} (C : Chain n) (i : Fin (C.k + 1)) :
    gaoEdges C i ⊆ cutEdges (C.V i) := by
  intro e he
  rw [mem_cutEdges_chain_iff]
  simp only [gaoEdges, mem_filter, mem_univ, true_and] at he
  omega

private lemma gaoEdges_disjoint_cutEdges {n : ℕ} (C : Chain n) {i j : Fin (C.k + 1)} (hij : i ≠ j) :
    Disjoint (gaoEdges C i) (cutEdges (C.V j)) := by
  rw [disjoint_left]
  intro e hei hej
  rw [mem_cutEdges_chain_iff] at hej
  simp only [gaoEdges, mem_filter, mem_univ, true_and] at hei
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  omega

private lemma levelEdges_disjoint_cutEdges {n : ℕ} (C : Chain n) (r : ℕ) (i : Fin (C.k + 1)) :
    Disjoint (inEdges (levelSet C r)) (cutEdges (C.V i)) := by
  rw [disjoint_left]
  intro e her hei
  rw [mem_cutEdges_chain_iff] at hei
  simp only [inEdges, levelSet, mem_filter, mem_univ, true_and] at her
  omega

private def GaoIndep {n : ℕ} (C : Chain n) (I : Finset (Edge n)) : Prop :=
  (∀ e ∈ I, (∃ r : Fin (C.k + 2), e ∈ inEdges (levelSet C r.1)) ∨
    (∃ i : Fin (C.k + 1), e ∈ gaoEdges C i)) ∧
  (∀ r : Fin (C.k + 2), IsForest (I ∩ inEdges (levelSet C r.1))) ∧
  (∀ i : Fin (C.k + 1), (I ∩ gaoEdges C i).card ≤ 1)

private lemma gaoIndep_card_decomp {n : ℕ} (C : Chain n) {I : Finset (Edge n)}
    (hI : GaoIndep C I) :
    I.card = (∑ r : Fin (C.k + 2), (I ∩ inEdges (levelSet C r.1)).card) +
      (∑ i : Fin (C.k + 1), (I ∩ gaoEdges C i).card) := by
  have hpwL : ((univ : Finset (Fin (C.k + 2))) : Set (Fin (C.k + 2))).PairwiseDisjoint
      (fun r => I ∩ inEdges (levelSet C r.1)) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    have hr1 := (mem_filter.mp (mem_filter.mp (mem_inter.mp h1).2).2.1).2
    have hr2 := (mem_filter.mp (mem_filter.mp (mem_inter.mp h2).2).2.1).2
    exact hne (Fin.ext (hr1.symm.trans hr2))
  have hpwG : ((univ : Finset (Fin (C.k + 1))) : Set (Fin (C.k + 1))).PairwiseDisjoint
      (fun i => I ∩ gaoEdges C i) := by
    intro i1 _ i2 _ hne
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    have hg1 := (mem_filter.mp (mem_inter.mp h1).2).2
    have hg2 := (mem_filter.mp (mem_inter.mp h2).2).2
    have : i1.1 = i2.1 := by omega
    exact hne (Fin.ext this)
  have hdisjLG : Disjoint
      (univ.biUnion fun r : Fin (C.k + 2) => I ∩ inEdges (levelSet C r.1))
      (univ.biUnion fun i : Fin (C.k + 1) => I ∩ gaoEdges C i) := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
    rcases mem_biUnion.mp h2 with ⟨i, _, hi⟩
    exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i)
      (mem_inter.mp hr).2 (gaoEdges_subset_cutEdges C i (mem_inter.mp hi).2)
  have hun : I = (univ.biUnion fun r : Fin (C.k + 2) => I ∩ inEdges (levelSet C r.1)) ∪
      (univ.biUnion fun i : Fin (C.k + 1) => I ∩ gaoEdges C i) := by
    ext e
    simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · intro he
      rcases hI.1 e he with ⟨r, hr⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨r, he, hr⟩
      · exact Or.inr ⟨i, he, hi⟩
    · rintro (⟨_, he, _⟩ | ⟨_, he, _⟩) <;> exact he
  conv_lhs => rw [hun]
  rw [card_union_of_disjoint hdisjLG, card_biUnion hpwL, card_biUnion hpwG]

private def gaoMatroid {n : ℕ} (C : Chain n) : FinMatroid (Edge n) where
  Indep := GaoIndep C
  indep_empty := ⟨fun _ h => absurd h (notMem_empty _), fun _ => by simp [isForest_empty],
    fun _ => by simp⟩
  indep_subset := fun hJ hIJ =>
    ⟨fun e he => hJ.1 e (hIJ he),
     fun r => isForest_subset (hJ.2.1 r) (inter_subset_inter_right hIJ),
     fun i => (card_le_card (inter_subset_inter_right hIJ)).trans (hJ.2.2 i)⟩
  indep_aug := by
    intro I J hI hJ hlt
    rw [gaoIndep_card_decomp C hI, gaoIndep_card_decomp C hJ] at hlt
    by_cases hL : ∃ r : Fin (C.k + 2),
        (I ∩ inEdges (levelSet C r.1)).card < (J ∩ inEdges (levelSet C r.1)).card
    · rcases hL with ⟨r, hr⟩
      obtain ⟨e, he, hins⟩ := (cycleMatroid n).indep_aug (hI.2.1 r) (hJ.2.1 r) hr
      rcases mem_sdiff.mp he with ⟨heJ, heI⟩
      rcases mem_inter.mp heJ with ⟨heJ', her⟩
      have heI' : e ∉ I := fun h => heI (mem_inter.mpr ⟨h, her⟩)
      refine ⟨e, mem_sdiff.mpr ⟨heJ', heI'⟩, ?_, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hfI
        · exact Or.inl ⟨r, her⟩
        · exact hI.1 f hfI
      · intro r'
        by_cases hrr : r' = r
        · subst hrr
          have heq : insert e I ∩ inEdges (levelSet C r'.1) =
              insert e (I ∩ inEdges (levelSet C r'.1)) := by
            ext f; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨rfl | hfI, hfr⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hfI, hfr⟩
            · rintro (rfl | ⟨hfI, hfr⟩)
              · exact ⟨Or.inl rfl, her⟩
              · exact ⟨Or.inr hfI, hfr⟩
          rw [heq]; exact hins
        · have henot : e ∉ inEdges (levelSet C r'.1) := fun h => by
            have h1 := (mem_filter.mp (mem_filter.mp her).2.1).2
            have h2 := (mem_filter.mp (mem_filter.mp h).2.1).2
            exact hrr (Fin.ext (h2.symm.trans h1))
          have heq : insert e I ∩ inEdges (levelSet C r'.1) = I ∩ inEdges (levelSet C r'.1) := by
            ext f; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨rfl | hfI, hfr⟩
              · exact absurd hfr henot
              · exact ⟨hfI, hfr⟩
            · rintro ⟨hfI, hfr⟩; exact ⟨Or.inr hfI, hfr⟩
          rw [heq]; exact hI.2.1 r'
      · intro i
        have henot : e ∉ gaoEdges C i := fun h =>
          Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i) her
            (gaoEdges_subset_cutEdges C i h)
        have heq : insert e I ∩ gaoEdges C i = I ∩ gaoEdges C i := by
          ext f; simp only [mem_inter, mem_insert]; constructor
          · rintro ⟨rfl | hfI, hfi⟩
            · exact absurd hfi henot
            · exact ⟨hfI, hfi⟩
          · rintro ⟨hfI, hfi⟩; exact ⟨Or.inr hfI, hfi⟩
        rw [heq]; exact hI.2.2 i
    · push Not at hL
      have hG : ∃ i : Fin (C.k + 1), (I ∩ gaoEdges C i).card < (J ∩ gaoEdges C i).card := by
        by_contra hno
        push Not at hno
        have h1 := sum_le_sum fun r (_ : r ∈ univ) => hL r
        have h2 := sum_le_sum fun i (_ : i ∈ univ) => hno i
        omega
      rcases hG with ⟨i, hi⟩
      have hI0 : (I ∩ gaoEdges C i).card = 0 := by have := hJ.2.2 i; omega
      have hJpos : (J ∩ gaoEdges C i).Nonempty := card_pos.mp (by omega)
      rcases hJpos with ⟨e, heJ⟩
      rcases mem_inter.mp heJ with ⟨heJ', hei⟩
      have heI' : e ∉ I := fun h => by
        have hm : e ∈ I ∩ gaoEdges C i := mem_inter.mpr ⟨h, hei⟩
        rw [card_eq_zero.mp hI0] at hm; exact notMem_empty e hm
      refine ⟨e, mem_sdiff.mpr ⟨heJ', heI'⟩, ?_, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hfI
        · exact Or.inr ⟨i, hei⟩
        · exact hI.1 f hfI
      · intro r
        have henot : e ∉ inEdges (levelSet C r.1) := fun h =>
          Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i) h
            (gaoEdges_subset_cutEdges C i hei)
        have heq : insert e I ∩ inEdges (levelSet C r.1) = I ∩ inEdges (levelSet C r.1) := by
          ext f; simp only [mem_inter, mem_insert]; constructor
          · rintro ⟨rfl | hfI, hfr⟩
            · exact absurd hfr henot
            · exact ⟨hfI, hfr⟩
          · rintro ⟨hfI, hfr⟩; exact ⟨Or.inr hfI, hfr⟩
        rw [heq]; exact hI.2.1 r
      · intro j
        by_cases hji : j = i
        · subst hji
          have heq : insert e I ∩ gaoEdges C j = {e} := by
            ext f
            simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | hfI, hfj⟩
              · rfl
              · have hm : f ∈ I ∩ gaoEdges C j := mem_inter.mpr ⟨hfI, hfj⟩
                rw [card_eq_zero.mp hI0] at hm; exact absurd hm (notMem_empty f)
            · rintro rfl; exact ⟨Or.inl rfl, hei⟩
          rw [heq, card_singleton]
        · have henot : e ∉ gaoEdges C j := fun h =>
            Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hji) h
              (gaoEdges_subset_cutEdges C i hei)
          have heq : insert e I ∩ gaoEdges C j = I ∩ gaoEdges C j := by
            ext f; simp only [mem_inter, mem_insert]; constructor
            · rintro ⟨rfl | hfI, hfj⟩
              · exact absurd hfj henot
              · exact ⟨hfI, hfj⟩
            · rintro ⟨hfI, hfj⟩; exact ⟨Or.inr hfI, hfj⟩
          rw [heq]; exact hI.2.2 j

private lemma gaoIndep_isForest {n : ℕ} (C : Chain n) {I : Finset (Edge n)}
    (hI : GaoIndep C I) : IsForest I := by
  let I_lvl : Finset (Edge n) :=
    univ.biUnion fun r : Fin (C.k + 2) => I ∩ inEdges (levelSet C r.1)
  let I_gao : Finset (Edge n) :=
    univ.biUnion fun i : Fin (C.k + 1) => I ∩ gaoEdges C i
  have hI_eq : I = I_lvl ∪ I_gao := by
    ext e
    simp only [I_lvl, I_gao, mem_union, mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · intro he
      rcases hI.1 e he with ⟨r, hr⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨r, he, hr⟩
      · exact Or.inr ⟨i, he, hi⟩
    · rintro (⟨_, he, _⟩ | ⟨_, he, _⟩) <;> exact he
  have hIlvl_f : IsForest I_lvl := by
    have haux : ∀ m ≤ C.k + 2,
        IsForest ((univ.filter fun r : Fin (C.k + 2) => r.1 < m).biUnion
          fun r => I ∩ inEdges (levelSet C r.1)) ∧
        ((univ.filter fun r : Fin (C.k + 2) => r.1 < m).biUnion
          fun r => I ∩ inEdges (levelSet C r.1)) ⊆
        inEdges (univ.filter fun v => lvl C v < m) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hemp : (univ.filter fun r : Fin (C.k + 2) => r.1 < 0) = ∅ := by ext r; simp
        rw [hemp, biUnion_empty]
        exact ⟨isForest_empty n, empty_subset _⟩
      | succ m ih =>
        intro hm
        have hflt : (univ.filter fun r : Fin (C.k + 2) => r.1 < m + 1) =
            insert ⟨m, hm⟩ (univ.filter fun r : Fin (C.k + 2) => r.1 < m) := by
          ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        obtain ⟨hprev_f, hprev_sub⟩ := ih (Nat.le_of_lt hm)
        rw [hflt, biUnion_insert]
        have hdisj : Disjoint (univ.filter fun v => lvl C v < m) (levelSet C m) := by
          rw [disjoint_left]
          intro v h1 h2
          simp only [levelSet, mem_filter, mem_univ, true_and] at h1 h2
          omega
        have hun_f := isForest_union_disjoint hprev_f (hI.2.1 ⟨m, hm⟩) hprev_sub
          inter_subset_right hdisj
        rw [union_comm] at hun_f
        refine ⟨hun_f, ?_⟩
        intro e he
        rcases mem_union.mp he with h1 | h2
        · have hm' := (mem_filter.mp (mem_inter.mp h1).2).2
          simp only [levelSet, inEdges, mem_filter, mem_univ, true_and] at hm' ⊢
          omega
        · have hm' := (mem_filter.mp (hprev_sub h2)).2
          simp only [inEdges, mem_filter, mem_univ, true_and] at hm' ⊢
          omega
    have hfull := (haux (C.k + 2) le_rfl).1
    have hfeq : (univ.filter fun r : Fin (C.k + 2) => r.1 < C.k + 2) = univ := by
      ext r; simp
    rwa [hfeq] at hfull
  have hadd_gao : ∀ G : Finset (Edge n), G ⊆ I_gao → IsForest (I_lvl ∪ G) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simpa using hIlvl_f
    | insert e G he ih =>
      intro hGsub
      have hG' : IsForest (I_lvl ∪ G) := ih ((subset_insert e G).trans hGsub)
      have heIgao : e ∈ I_gao := hGsub (mem_insert_self e G)
      rcases mem_biUnion.mp heIgao with ⟨i, _, hei⟩
      rcases mem_inter.mp hei with ⟨heI, hegi⟩
      have he_not_lvl : e ∉ I_lvl := by
        intro h
        rcases mem_biUnion.mp h with ⟨r, _, hr⟩
        exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i)
          (mem_inter.mp hr).2 (gaoEdges_subset_cutEdges C i hegi)
      have he_not : e ∉ I_lvl ∪ G := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact he_not_lvl h1
        · exact he h2
      have hno_cut : ∀ f ∈ I_lvl ∪ G, f ∉ cutEdges (C.V i) := by
        intro f hf hcut
        rcases mem_union.mp hf with h1 | h2
        · rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
          exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i)
            (mem_inter.mp hr).2 hcut
        · have hfIgao := hGsub (mem_insert_of_mem h2)
          rcases mem_biUnion.mp hfIgao with ⟨j, _, hfj⟩
          rcases mem_inter.mp hfj with ⟨hfI, hfgj⟩
          by_cases hji : j = i
          · subst hji
            have hfe : f = e := card_le_one.mp (hI.2.2 j) f
              (mem_inter.mpr ⟨hfI, hfgj⟩) e (mem_inter.mpr ⟨heI, hegi⟩)
            exact he (hfe ▸ h2)
          · exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hji) hfgj hcut
      have hnr : ¬ reachOf (I_lvl ∪ G) e.1.1 e.1.2 := by
        intro hr
        have hstay : ∀ x y, reachOf (I_lvl ∪ G) x y → (x ∈ C.V i ↔ y ∈ C.V i) := by
          intro x y hxy
          induction hxy with
          | refl => rfl
          | tail _ hab ih' =>
            refine ih'.trans ?_
            rcases hab with ⟨f, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · have hnc := hno_cut f hf
              constructor
              · intro h1; by_contra h2
                exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1, h2⟩⟩)
              · intro h2; by_contra h1
                exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2, h1⟩⟩)
            · have hnc := hno_cut f hf
              constructor
              · intro h1; by_contra h2
                exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h1, h2⟩⟩)
              · intro h2; by_contra h1
                exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h2, h1⟩⟩)
        have hcut_e := gaoEdges_subset_cutEdges C i hegi
        have hiff := hstay e.1.1 e.1.2 hr
        rcases (mem_filter.mp hcut_e).2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact h2 (hiff.mp h1)
        · exact h1 (hiff.mpr h2)
      have heq : I_lvl ∪ insert e G = insert e (I_lvl ∪ G) := by
        ext x; simp only [mem_union, mem_insert]; tauto
      rw [heq]
      exact (isForest_insert_iff hG' he_not).mpr hnr
  rw [hI_eq]
  exact hadd_gao I_gao Subset.rfl

private def IsGaoTree {n : ℕ} (C : Chain n) (T : Finset (Edge n)) : Prop :=
  GaoIndep C T ∧ T.card = n - 1

private lemma isGaoTree_props {n : ℕ} (hn : 0 < n) (C : Chain n) {T : Finset (Edge n)}
    (hT : IsGaoTree C T) :
    IsSpanningTree T ∧
    (∀ i : Fin (C.k + 1), (T ∩ cutEdges (C.V i)).card = 1) ∧
    (∀ i₁ i₂ : Fin (C.k + 1), i₁ ≠ i₂ →
      Disjoint (T ∩ cutEdges (C.V i₁)) (T ∩ cutEdges (C.V i₂))) := by
  have hTf : IsForest T := gaoIndep_isForest C hT.1
  have hTst : IsSpanningTree T := isSpanningTree_of_isForest_card hn hTf hT.2
  have hL_le : ∀ r : Fin (C.k + 2),
      (T ∩ inEdges (levelSet C r.1)).card ≤ (levelSet C r.1).card - 1 := fun r =>
    forest_card_inEdges_le hTf (levelSet_nonempty C r)
  have hG_le : ∀ i : Fin (C.k + 1), (T ∩ gaoEdges C i).card ≤ 1 := hT.1.2.2
  have hsum_lvl : ∑ r : Fin (C.k + 2), (levelSet C r.1).card = n := by
    have hpw : ((univ : Finset (Fin (C.k + 2))) : Set (Fin (C.k + 2))).PairwiseDisjoint
        (fun r => levelSet C r.1) := by
      intro r1 _ r2 _ hne
      rw [Function.onFun, disjoint_left]
      intro v h1 h2
      have hv1 := (mem_filter.mp h1).2
      have hv2 := (mem_filter.mp h2).2
      exact hne (Fin.ext (hv1.symm.trans hv2))
    have hun : (univ.biUnion fun r : Fin (C.k + 2) => levelSet C r.1) = univ := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, levelSet, mem_filter, iff_true]
      exact ⟨⟨lvl C v, lvl_lt C v⟩, rfl⟩
    calc
      ∑ r : Fin (C.k + 2), (levelSet C r.1).card
          = (univ.biUnion fun r : Fin (C.k + 2) => levelSet C r.1).card := (card_biUnion hpw).symm
      _ = n := by rw [hun, card_univ, Fintype.card_fin]
  have hsum_L_le : ∑ r : Fin (C.k + 2), (T ∩ inEdges (levelSet C r.1)).card + (C.k + 2) ≤ n := by
    have h1 : ∑ r : Fin (C.k + 2), ((T ∩ inEdges (levelSet C r.1)).card + 1) ≤
        ∑ r : Fin (C.k + 2), (levelSet C r.1).card := by
      refine sum_le_sum fun r _ => ?_
      have hpos : 1 ≤ (levelSet C r.1).card := card_pos.mpr (levelSet_nonempty C r)
      have := hL_le r
      omega
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hsum_lvl] at h1
    exact h1
  have hdecomp := gaoIndep_card_decomp C hT.1
  have hG_eq : ∀ i : Fin (C.k + 1), (T ∩ gaoEdges C i).card = 1 := by
    intro i
    by_contra hne
    have h0 : (T ∩ gaoEdges C i).card = 0 := by have := hG_le i; omega
    have hGsum : ∑ j : Fin (C.k + 1), (T ∩ gaoEdges C j).card ≤ C.k := by
      have h1 : ∑ j : Fin (C.k + 1), (T ∩ gaoEdges C j).card =
          (T ∩ gaoEdges C i).card + ∑ j ∈ univ.erase i, (T ∩ gaoEdges C j).card :=
        (add_sum_erase univ _ (mem_univ i)).symm
      rw [h1, h0, zero_add]
      calc
        ∑ j ∈ univ.erase i, (T ∩ gaoEdges C j).card ≤ ∑ _j ∈ univ.erase i, 1 :=
          sum_le_sum fun j _ => hG_le j
        _ = C.k := by simp
    have hTcard := hT.2
    omega
  have hcut_eq : ∀ i : Fin (C.k + 1), T ∩ cutEdges (C.V i) = T ∩ gaoEdges C i := by
    intro i
    ext e
    simp only [mem_inter]
    constructor
    · rintro ⟨heT, hecut⟩
      refine ⟨heT, ?_⟩
      rcases hT.1.1 e heT with ⟨r, her⟩ | ⟨j, hegj⟩
      · exact absurd hecut (Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i) her)
      · by_cases hji : j = i
        · exact hji ▸ hegj
        · exact absurd hecut (Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hji) hegj)
    · rintro ⟨heT, hegi⟩
      exact ⟨heT, gaoEdges_subset_cutEdges C i hegi⟩
  refine ⟨hTst, fun i => by rw [hcut_eq i, hG_eq i], fun i₁ i₂ hne => ?_⟩
  rw [hcut_eq i₁, hcut_eq i₂]
  rw [disjoint_left]
  intro e h1 h2
  exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hne) (mem_inter.mp h1).2
    (gaoEdges_subset_cutEdges C i₂ (mem_inter.mp h2).2)

private lemma convexHull_gaoIndep_eq_gaoTrees {n : ℕ} (hn : 0 < n) (C : Chain n) {y : Edge n → ℝ}
    (hy : y ∈ convexHull ℝ (indepVecSet (gaoMatroid C))) (hsum : ∑ e : Edge n, y e = (n : ℝ) - 1) :
    ∃ L : List (ℝ × Finset (Edge n)),
      (∀ p ∈ L, 0 < p.1 ∧ IsGaoTree C p.2) ∧
      (L.map Prod.fst).sum = 1 ∧
      (∀ e : Edge n, y e = (L.map fun p => p.1 * indVec p.2 e).sum) := by
  obtain ⟨L, hLpos, hLsum, hLy⟩ := convexHull_indep_to_list hy
  refine ⟨L, fun p hp => ?_, hLsum, hLy⟩
  have hp_ind : GaoIndep C p.2 := (hLpos p hp).2
  refine ⟨(hLpos p hp).1, hp_ind, ?_⟩
  have hle_all : ∀ q ∈ L, (q.2.card : ℝ) ≤ (n : ℝ) - 1 := by
    intro q hq
    have hqf : IsForest q.2 := gaoIndep_isForest C (hLpos q hq).2
    have hq_le := forest_card_inEdges_le hqf (U := univ) ⟨⟨0, hn⟩, mem_univ _⟩
    rw [inEdges_univ, inter_univ, card_univ, Fintype.card_fin] at hq_le
    have : (q.2.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hq_le
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  have htot : (L.map fun q => q.1 * (q.2.card : ℝ)).sum = (n : ℝ) - 1 := by
    have hsum_e : ∑ e : Edge n, y e =
        (L.map fun q => q.1 * ∑ e : Edge n, indVec q.2 e).sum := by
      simp_rw [hLy]
      clear hLy hLpos hLsum hle_all hy hsum hp_ind hp p
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, mul_sum]
    have hind_card : ∀ S : Finset (Edge n), ∑ e : Edge n, indVec S e = (S.card : ℝ) := by
      intro S
      unfold indVec
      rw [sum_boole]
      norm_cast
      rw [filter_mem_eq_inter, univ_inter]
    simp_rw [hind_card] at hsum_e
    rw [← hsum_e, hsum]
  have heq_p : (p.2.card : ℝ) = (n : ℝ) - 1 := by
    by_contra hne
    have hlt : (p.2.card : ℝ) < (n : ℝ) - 1 := lt_of_le_of_ne (hle_all p hp) hne
    have hstrict : ∀ M : List (ℝ × Finset (Edge n)),
        (∀ q ∈ M, 0 < q.1 ∧ (q.2.card : ℝ) ≤ (n : ℝ) - 1) →
        (∃ q ∈ M, (q.2.card : ℝ) < (n : ℝ) - 1) →
        (M.map fun q => q.1 * (q.2.card : ℝ)).sum < (M.map Prod.fst).sum * ((n : ℝ) - 1) := by
      intro M
      induction M with
      | nil => rintro _ ⟨q, hq, _⟩; simp at hq
      | cons a tl ih =>
        intro hall hex
        simp only [List.map_cons, List.sum_cons, add_mul]
        have ha := hall a List.mem_cons_self
        have htl_all : ∀ q ∈ tl, 0 < q.1 ∧ (q.2.card : ℝ) ≤ (n : ℝ) - 1 :=
          fun q hq => hall q (List.mem_cons_of_mem a hq)
        have htl_le : (tl.map fun q => q.1 * (q.2.card : ℝ)).sum ≤
            (tl.map Prod.fst).sum * ((n : ℝ) - 1) := by
          clear ih hex hall ha a
          induction tl with
          | nil => simp
          | cons b tl' ih' =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have hb := htl_all b List.mem_cons_self
            have h1 : b.1 * (b.2.card : ℝ) ≤ b.1 * ((n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hb.2 (le_of_lt hb.1)
            have h2 := ih' fun q hq => htl_all q (List.mem_cons_of_mem b hq)
            linarith
        rcases hex with ⟨q, hq, hqlt⟩
        rcases List.mem_cons.mp hq with rfl | hqtl
        · have h1 : q.1 * (q.2.card : ℝ) < q.1 * ((n : ℝ) - 1) :=
            mul_lt_mul_of_pos_left hqlt ha.1
          linarith
        · have h1 : a.1 * (a.2.card : ℝ) ≤ a.1 * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left ha.2 (le_of_lt ha.1)
          have h2 := ih htl_all ⟨q, hqtl, hqlt⟩
          linarith
    have hst := hstrict L (fun q hq => ⟨(hLpos q hq).1, hle_all q hq⟩) ⟨p, hp, hlt⟩
    rw [hLsum, one_mul] at hst
    linarith
  have hcast : (p.2.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; exact heq_p
  exact_mod_cast hcast

end GraphBasics

section LayeredGao

open Boundless.Problems.Curated.PathTSPIntegralityRatio

private lemma lpFeasible_isSp {n : ℕ} {s t : Fin n} (hst : s ≠ t)
    {x : Fin n → Fin n → ℝ} (hx : LPFeasible s t x) :
    IsSp (toEdgeVec x) := by
  rcases hx with ⟨hx0, hxsym, hxdiag, hxdeg, hxs, hxt, hxnon, hxst⟩
  have hrow : ∀ v : Fin n, ∑ e ∈ incEdges v, toEdgeVec x e =
      if v = s ∨ v = t then 1 else 2 := by
    intro v
    rw [← sum_row_eq_sum_incEdges hxsym hxdiag v]
    by_cases hvs : v = s
    · subst hvs; simp [hxs]
    · by_cases hvt : v = t
      · subst hvt; simp [hxt]
      · simp [hvs, hvt, hxdeg v hvs hvt]
  refine ⟨fun e => hx0 e.1.1 e.1.2, fun U hU => ?_, ?_⟩
  · have hhs := sum_incEdges_eq (toEdgeVec x) U
    by_cases hsU : s ∈ U <;> by_cases htU : t ∈ U
    · have hsum_deg : ∑ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e = 2 * (U.card : ℝ) - 2 := by
        have h1 : ∀ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e =
            (2 : ℝ) - (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
          intro v _
          rw [hrow v]
          by_cases hvs : v = s <;> by_cases hvt : v = t
          · exact absurd (hvs.symm.trans hvt) hst
          · simp [hvs, hst]; norm_num
          · simp [hvt, hst.symm]; norm_num
          · simp [hvs, hvt]
        rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
          sum_ite_eq', sum_ite_eq']
        simp [hsU, htU]
        ring
      have hcut0 : 0 ≤ ∑ e ∈ cutEdges U, toEdgeVec x e :=
        sum_nonneg fun e _ => hx0 e.1.1 e.1.2
      linarith
    · have hsum_deg : ∑ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e = 2 * (U.card : ℝ) - 1 := by
        have h1 : ∀ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e =
            (2 : ℝ) - (if v = s then 1 else 0) := by
          intro v hv
          rw [hrow v]
          have hvt : v ≠ t := fun h => htU (h ▸ hv)
          by_cases hvs : v = s <;> simp [hvs, hvt]
          norm_num
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
        simp [hsU]
        ring
      have hcut1 : 1 ≤ ∑ e ∈ cutEdges U, toEdgeVec x e := by
        rw [← cutValue_eq_sum_cutEdges hxsym]; exact hxst U hsU htU
      linarith
    · have hsum_deg : ∑ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e = 2 * (U.card : ℝ) - 1 := by
        have h1 : ∀ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e =
            (2 : ℝ) - (if v = t then 1 else 0) := by
          intro v hv
          rw [hrow v]
          have hvs : v ≠ s := fun h => hsU (h ▸ hv)
          by_cases hvt : v = t <;> simp [hvs, hvt]
          norm_num
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
        simp [htU]
        ring
      have hcut1 : 1 ≤ ∑ e ∈ cutEdges U, toEdgeVec x e := by
        rw [← cutEdges_compl, ← cutValue_eq_sum_cutEdges hxsym]
        exact hxst Uᶜ (mem_compl.mpr hsU) (by simp [htU])
      linarith
    · have hsum_deg : ∑ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e = 2 * (U.card : ℝ) := by
        have h1 : ∀ v ∈ U, ∑ e ∈ incEdges v, toEdgeVec x e = 2 := by
          intro v hv
          rw [hrow v]
          have hvs : v ≠ s := fun h => hsU (h ▸ hv)
          have hvt : v ≠ t := fun h => htU (h ▸ hv)
          simp [hvs, hvt]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
        ring
      have hcut2 : 2 ≤ ∑ e ∈ cutEdges U, toEdgeVec x e := by
        rw [← cutValue_eq_sum_cutEdges hxsym]; exact hxnon U hU hsU htU
      linarith
  · have hhs := sum_incEdges_eq (toEdgeVec x) univ
    rw [inEdges_univ, cutEdges_univ, sum_empty, add_zero] at hhs
    have hsum_deg : ∑ v : Fin n, ∑ e ∈ incEdges v, toEdgeVec x e = 2 * (n : ℝ) - 2 := by
      have h1 : ∀ v : Fin n, ∑ e ∈ incEdges v, toEdgeVec x e =
          (2 : ℝ) - (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
        intro v
        rw [hrow v]
        by_cases hvs : v = s <;> by_cases hvt : v = t
        · exact absurd (hvs.symm.trans hvt) hst
        · simp [hvs, hst]; norm_num
        · simp [hvt, hst.symm]; norm_num
        · simp [hvs, hvt]
      rw [sum_congr rfl (fun v _ => h1 v), sum_sub_distrib, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', sum_ite_eq']
      simp
      ring
    linarith

private def IsChainPoint {n : ℕ} (C : Chain n) (x : Edge n → ℝ) : Prop :=
  IsSp x ∧
  (∑ e ∈ cutEdges (C.V 0), x e = 1) ∧
  (∑ e ∈ cutEdges (C.V (Fin.last C.k)), x e = 1) ∧
  (∀ i : Fin (C.k + 1), ∑ e ∈ cutEdges (C.V i), x e < 2) ∧
  (∀ r : Fin C.k, ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, x e =
    2 * (levelSet C (r.1 + 1)).card)

private lemma lpFeasible_narrow_chain {n : ℕ} {s t : Fin n} (hst : s ≠ t)
    {x : Fin n → Fin n → ℝ} (hx : LPFeasible s t x) :
    ∃ C : Chain n,
      C.V 0 = {s} ∧
      C.V (Fin.last C.k) = ({t} : Finset (Fin n))ᶜ ∧
      (∀ U : Finset (Fin n), (s ∈ U ∧ t ∉ U ∧ ∑ e ∈ cutEdges U, toEdgeVec x e < 2) ↔
        ∃ i : Fin (C.k + 1), C.V i = U) ∧
      IsChainPoint C (toEdgeVec x) := by
  classical
  let xe := toEdgeVec x
  have hsp : IsSp xe := lpFeasible_isSp hst hx
  rcases hx with ⟨hx0, hxsym, hxdiag, hxdeg, hxs, hxt, hxnon, hxst⟩
  let Nset : Finset (Finset (Fin n)) :=
    univ.filter fun U => s ∈ U ∧ t ∉ U ∧ ∑ e ∈ cutEdges U, xe e < 2
  have hs_cut : ∑ e ∈ cutEdges ({s} : Finset (Fin n)), xe e = 1 := by
    rw [cutEdges_singleton, ← sum_row_eq_sum_incEdges hxsym hxdiag s, hxs]
  have ht_cut : ∑ e ∈ cutEdges (({t} : Finset (Fin n))ᶜ), xe e = 1 := by
    rw [cutEdges_compl, cutEdges_singleton, ← sum_row_eq_sum_incEdges hxsym hxdiag t, hxt]
  have hs_mem : ({s} : Finset (Fin n)) ∈ Nset := by
    simp only [Nset, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hst.symm, by linarith⟩
  have ht_mem : ({t} : Finset (Fin n))ᶜ ∈ Nset := by
    simp only [Nset, mem_filter, mem_univ, true_and, mem_compl, mem_singleton]
    exact ⟨hst, by simp, by linarith⟩
  have hchain : ∀ A ∈ Nset, ∀ B ∈ Nset, A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    rcases (mem_filter.mp hA).2 with ⟨hsA, htA, hcutA⟩
    rcases (mem_filter.mp hB).2 with ⟨hsB, htB, hcutB⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAB, hBA⟩
    have h1 : (A ∩ Bᶜ).Nonempty := by
      rcases not_subset.mp hAB with ⟨u, huA, huB⟩
      exact ⟨u, mem_inter.mpr ⟨huA, mem_compl.mpr huB⟩⟩
    have h2 : ((A ∪ Bᶜ)ᶜ).Nonempty := by
      rcases not_subset.mp hBA with ⟨u, huB, huA⟩
      exact ⟨u, mem_compl.mpr (by simp [huA, huB])⟩
    have hcut1 : 2 ≤ ∑ e ∈ cutEdges (A ∩ Bᶜ), xe e := by
      rw [← cutValue_eq_sum_cutEdges hxsym]
      exact hxnon (A ∩ Bᶜ) h1 (by simp [hsB]) (by simp [htA])
    have hcut2 : 2 ≤ ∑ e ∈ cutEdges (A ∪ Bᶜ), xe e := by
      rw [← cutEdges_compl, ← cutValue_eq_sum_cutEdges hxsym]
      exact hxnon (A ∪ Bᶜ)ᶜ h2 (by simp [hsA]) (by simp [htB])
    have hsubm := cutEdges_submod xe A Bᶜ
    rw [cutEdges_compl] at hsubm
    have hbet0 : 0 ≤ ∑ e ∈ betweenEdges (A \ Bᶜ) (Bᶜ \ A), xe e :=
      sum_nonneg fun e _ => hx0 e.1.1 e.1.2
    linarith
  have hNpos : 0 < Nset.card := card_pos.mpr ⟨{s}, hs_mem⟩
  let k := Nset.card - 1
  have hk : k + 1 = Nset.card := by omega
  let e0 : Fin (k + 1) ≃ Nset := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  let perm : Equiv.Perm (Fin (k + 1)) := Tuple.sort fun i => (e0 i).1.card
  let Vfn : Fin (k + 1) → Finset (Fin n) := fun i => (e0 (perm i)).1
  have hVmem : ∀ i, Vfn i ∈ Nset := fun i => (e0 (perm i)).2
  have hVinj : Function.Injective Vfn := by
    intro i j h
    exact perm.injective (e0.injective (Subtype.ext h))
  have hVcard_mono : ∀ i j : Fin (k + 1), i ≤ j → (Vfn i).card ≤ (Vfn j).card := fun i j hij =>
    Tuple.monotone_sort (fun r => (e0 r).1.card) hij
  have hVstrict : ∀ i : Fin k, Vfn i.castSucc ⊂ Vfn i.succ := by
    intro i
    have hne : Vfn i.castSucc ≠ Vfn i.succ := fun h => by
      have := hVinj h
      exact absurd (congrArg Fin.val this) (by simp)
    have hcle : (Vfn i.castSucc).card ≤ (Vfn i.succ).card :=
      hVcard_mono i.castSucc i.succ (Nat.le_succ _)
    rcases hchain _ (hVmem i.castSucc) _ (hVmem i.succ) with hsub | hsub
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    · have hss : Vfn i.succ ⊂ Vfn i.castSucc :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
      exact absurd (card_lt_card hss) (not_lt_of_ge hcle)
  have hV0 : Vfn 0 = {s} := by
    obtain ⟨i0, hi0⟩ : ∃ i0, Vfn i0 = {s} := by
      refine ⟨perm.symm (e0.symm ⟨{s}, hs_mem⟩), ?_⟩
      simp [Vfn]
    have hle := hVcard_mono 0 i0 (Fin.zero_le i0)
    rw [hi0, card_singleton] at hle
    have hs_in : s ∈ Vfn 0 := (mem_filter.mp (hVmem 0)).2.1
    have hsub : {s} ⊆ Vfn 0 := singleton_subset_iff.mpr hs_in
    exact (eq_of_subset_of_card_le hsub (by simpa using hle)).symm
  have hVlast : Vfn (Fin.last k) = ({t} : Finset (Fin n))ᶜ := by
    obtain ⟨il, hil⟩ : ∃ il, Vfn il = ({t} : Finset (Fin n))ᶜ := by
      refine ⟨perm.symm (e0.symm ⟨({t} : Finset (Fin n))ᶜ, ht_mem⟩), ?_⟩
      simp [Vfn]
    have hle := hVcard_mono il (Fin.last k) (Fin.le_last il)
    rw [hil] at hle
    have ht_not : t ∉ Vfn (Fin.last k) := (mem_filter.mp (hVmem (Fin.last k))).2.2.1
    have hsub : Vfn (Fin.last k) ⊆ ({t} : Finset (Fin n))ᶜ := by
      intro v hv
      exact mem_compl.mpr fun h => ht_not ((mem_singleton.mp h) ▸ hv)
    exact eq_of_subset_of_card_le hsub hle
  let C : Chain n :=
    { k := k
      V := Vfn
      ne_zero := hV0 ▸ singleton_nonempty s
      strict_mono := hVstrict
      lt_univ := by
        rw [hVlast]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => by
          have : t ∈ ({t} : Finset (Fin n))ᶜ := h.symm ▸ mem_univ t
          simp at this⟩ }
  refine ⟨C, hV0, hVlast, fun U => ?_, hsp,
    by change ∑ e ∈ cutEdges (Vfn 0), xe e = 1; rw [hV0, hs_cut],
    by change ∑ e ∈ cutEdges (Vfn (Fin.last k)), xe e = 1; rw [hVlast, ht_cut],
    fun i => (mem_filter.mp (hVmem i)).2.2.2, fun r => ?_⟩
  · constructor
    · intro hU
      have hUm : U ∈ Nset := mem_filter.mpr ⟨mem_univ _, hU⟩
      refine ⟨perm.symm (e0.symm ⟨U, hUm⟩), ?_⟩
      change Vfn (perm.symm (e0.symm ⟨U, hUm⟩)) = U
      simp [Vfn]
    · rintro ⟨i, rfl⟩
      exact (mem_filter.mp (hVmem i)).2
  · have hdeg2 : ∀ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, xe e = 2 := by
      intro v hv
      rw [levelSet_succ] at hv
      rcases mem_sdiff.mp hv with ⟨hv1, hv2⟩
      have hvs : v ≠ s := by
        intro h
        rw [h] at hv2
        have hs0 : s ∈ C.V 0 := by change s ∈ Vfn 0; rw [hV0]; exact mem_singleton_self s
        exact hv2 (C.mono (Fin.zero_le r.castSucc) hs0)
      have hvt : v ≠ t := by
        intro h
        rw [h] at hv1
        have ht1 : t ∈ C.V (Fin.last C.k) := C.mono (Fin.le_last r.succ) hv1
        change t ∈ Vfn (Fin.last k) at ht1
        rw [hVlast] at ht1
        simp at ht1
      rw [← sum_row_eq_sum_incEdges hxsym hxdiag v]
      exact hxdeg v hvs hvt
    rw [sum_congr rfl hdeg2, sum_const, nsmul_eq_mul]
    ring

private lemma gaoTree_level_deg_sum {n : ℕ} (hn : 0 < n) (C : Chain n) {T : Finset (Edge n)}
    (hT : IsGaoTree C T) (r : Fin C.k) :
    ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, indVec T e =
      2 * (levelSet C (r.1 + 1)).card := by
  have hprops := isGaoTree_props hn C hT
  have hTf : IsForest T := hprops.1.1
  have hsum_lvl : ∑ r' : Fin (C.k + 2), (levelSet C r'.1).card = n := by
    have hpw : ((univ : Finset (Fin (C.k + 2))) : Set (Fin (C.k + 2))).PairwiseDisjoint
        (fun r' => levelSet C r'.1) := by
      intro r1 _ r2 _ hne
      rw [Function.onFun, disjoint_left]
      intro v h1 h2
      exact hne (Fin.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hun : (univ.biUnion fun r' : Fin (C.k + 2) => levelSet C r'.1) = univ := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, levelSet, mem_filter, iff_true]
      exact ⟨⟨lvl C v, lvl_lt C v⟩, rfl⟩
    calc
      ∑ r' : Fin (C.k + 2), (levelSet C r'.1).card
          = (univ.biUnion fun r' : Fin (C.k + 2) => levelSet C r'.1).card := (card_biUnion hpw).symm
      _ = n := by rw [hun, card_univ, Fintype.card_fin]
  have hL_le : ∀ r' : Fin (C.k + 2),
      (T ∩ inEdges (levelSet C r'.1)).card ≤ (levelSet C r'.1).card - 1 := fun r' =>
    forest_card_inEdges_le hTf (levelSet_nonempty C r')
  have hG_eq : ∀ i : Fin (C.k + 1), (T ∩ gaoEdges C i).card = 1 := by
    intro i
    have hsub : T ∩ gaoEdges C i ⊆ T ∩ cutEdges (C.V i) :=
      inter_subset_inter_left (gaoEdges_subset_cutEdges C i)
    have hcut_eq : T ∩ cutEdges (C.V i) = T ∩ gaoEdges C i := by
      ext e
      simp only [mem_inter]
      constructor
      · rintro ⟨heT, hecut⟩
        refine ⟨heT, ?_⟩
        rcases hT.1.1 e heT with ⟨r', her'⟩ | ⟨j, hegj⟩
        · exact absurd hecut (Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r'.1 i) her')
        · by_cases hji : j = i
          · exact hji ▸ hegj
          · exact absurd hecut (Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hji) hegj)
      · rintro ⟨heT, hegi⟩; exact ⟨heT, gaoEdges_subset_cutEdges C i hegi⟩
    rw [← hcut_eq]
    exact hprops.2.1 i
  let rf : Fin (C.k + 2) := ⟨r.1 + 1, by omega⟩
  have hL_eq : (T ∩ inEdges (levelSet C (r.1 + 1))).card = (levelSet C (r.1 + 1)).card - 1 := by
    by_contra hne
    have hlt : (T ∩ inEdges (levelSet C rf.1)).card + 1 < (levelSet C rf.1).card := by
      have hpos : 1 ≤ (levelSet C rf.1).card := card_pos.mpr (levelSet_nonempty C rf)
      have := hL_le rf
      dsimp only [rf] at hpos this ⊢
      omega
    have hsum_lt : ∑ r' : Fin (C.k + 2), ((T ∩ inEdges (levelSet C r'.1)).card + 1) <
        ∑ r' : Fin (C.k + 2), (levelSet C r'.1).card := by
      refine sum_lt_sum (fun r' _ => ?_) ⟨rf, mem_univ rf, hlt⟩
      have hpos : 1 ≤ (levelSet C r'.1).card := card_pos.mpr (levelSet_nonempty C r')
      have := hL_le r'
      omega
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hsum_lvl] at hsum_lt
    have hdecomp := gaoIndep_card_decomp C hT.1
    have hGsum : ∑ i : Fin (C.k + 1), (T ∩ gaoEdges C i).card = C.k + 1 := by
      simp [hG_eq]
    have hTc := hT.2
    omega
  have hcut_L : T ∩ cutEdges (levelSet C (r.1 + 1)) =
      (T ∩ gaoEdges C r.castSucc) ∪ (T ∩ gaoEdges C r.succ) := by
    ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨heT, hecut⟩
      rcases hT.1.1 e heT with ⟨r', her'⟩ | ⟨i, hegi⟩
      · exfalso
        simp only [inEdges, levelSet, mem_filter, mem_univ, true_and] at her'
        simp only [cutEdges, levelSet, mem_filter, mem_univ, true_and] at hecut
        omega
      · have hegi' := hegi
        simp only [gaoEdges, mem_filter, mem_univ, true_and] at hegi'
        simp only [cutEdges, levelSet, mem_filter, mem_univ, true_and] at hecut
        have hi : i = r.castSucc ∨ i = r.succ := by
          rcases hegi' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hecut with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inr (Fin.ext (by simp; omega))
          · exact Or.inl (Fin.ext (by simp; omega))
          · exact Or.inl (Fin.ext (by simp; omega))
          · exact Or.inr (Fin.ext (by simp; omega))
        rcases hi with rfl | rfl
        · exact Or.inl ⟨heT, hegi⟩
        · exact Or.inr ⟨heT, hegi⟩
    · rintro (⟨heT, hegi⟩ | ⟨heT, hegi⟩)
      · refine ⟨heT, ?_⟩
        simp only [gaoEdges, mem_filter, mem_univ, true_and, Fin.val_castSucc] at hegi
        simp only [cutEdges, levelSet, mem_filter, mem_univ, true_and]
        omega
      · refine ⟨heT, ?_⟩
        simp only [gaoEdges, mem_filter, mem_univ, true_and, Fin.val_succ] at hegi
        simp only [cutEdges, levelSet, mem_filter, mem_univ, true_and]
        omega
  have hdisj_g : Disjoint (T ∩ gaoEdges C r.castSucc) (T ∩ gaoEdges C r.succ) := by
    have hne : r.castSucc ≠ r.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    rw [disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hne)
      (mem_inter.mp h1).2 (gaoEdges_subset_cutEdges C r.succ (mem_inter.mp h2).2)
  have hcut_card : (T ∩ cutEdges (levelSet C (r.1 + 1))).card = 2 := by
    rw [hcut_L, card_union_of_disjoint hdisj_g, hG_eq r.castSucc, hG_eq r.succ]
  have hsum_ind : ∀ S : Finset (Edge n), ∑ e ∈ S, indVec T e = ((T ∩ S).card : ℝ) := by
    intro S
    unfold indVec
    rw [sum_boole]
    norm_cast
    rw [filter_mem_eq_inter, inter_comm]
  rw [sum_incEdges_eq (indVec T) (levelSet C (r.1 + 1)), hsum_ind, hsum_ind, hL_eq, hcut_card]
  have hpos : 1 ≤ (levelSet C (r.1 + 1)).card := card_pos.mpr (levelSet_nonempty C rf)
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

private noncomputable def subchain {n : ℕ} (C : Chain n) (P : Fin (C.k + 1) → Prop)
    [DecidablePred P] (h0 : P 0) (hlast : P (Fin.last C.k)) : Chain n :=
  let S : Finset (Fin (C.k + 1)) := univ.filter P
  let k' := S.card - 1
  have hk' : S.card = k' + 1 := by
    have : 0 < S.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    omega
  let emb : Fin (k' + 1) ↪o Fin (C.k + 1) := S.orderEmbOfFin hk'
  { k := k'
    V := fun i => C.V (emb i)
    ne_zero := by
      have hmin : emb 0 = 0 := by
        have hmem0 : (0 : Fin (C.k + 1)) ∈ (S : Set (Fin (C.k + 1))) :=
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h0⟩)
        rw [← range_orderEmbOfFin S hk'] at hmem0
        rcases hmem0 with ⟨j, hj⟩
        have hle : emb 0 ≤ 0 := (emb.monotone (Fin.zero_le j)).trans (le_of_eq hj)
        exact le_antisymm hle (Fin.zero_le _)
      rw [hmin]; exact C.ne_zero
    strict_mono := fun i => C.strict_mono_lt (emb.strictMono (Fin.castSucc_lt_succ (i := i)))
    lt_univ := by
      have hmax : emb (Fin.last k') = Fin.last C.k := by
        have hmeml : Fin.last C.k ∈ (S : Set (Fin (C.k + 1))) :=
          mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlast⟩)
        rw [← range_orderEmbOfFin S hk'] at hmeml
        rcases hmeml with ⟨j, hj⟩
        have hge : Fin.last C.k ≤ emb (Fin.last k') :=
          (le_of_eq hj.symm).trans (emb.monotone (Fin.le_last j))
        exact le_antisymm (Fin.le_last _) hge
      rw [hmax]; exact C.lt_univ }

private lemma subchain_emb_props {n : ℕ} (C : Chain n) (P : Fin (C.k + 1) → Prop)
    [DecidablePred P] (h0 : P 0) (hlast : P (Fin.last C.k)) :
    let C' := subchain C P h0 hlast
    (∃ emb : Fin (C'.k + 1) ↪o Fin (C.k + 1),
      (∀ i, C'.V i = C.V (emb i)) ∧
      emb 0 = 0 ∧
      emb (Fin.last C'.k) = Fin.last C.k ∧
      (∀ j : Fin (C.k + 1), P j ↔ ∃ i, emb i = j)) := by
  let S : Finset (Fin (C.k + 1)) := univ.filter P
  have hk' : S.card = (S.card - 1) + 1 := by
    have : 0 < S.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    omega
  let emb : Fin ((S.card - 1) + 1) ↪o Fin (C.k + 1) := S.orderEmbOfFin hk'
  refine ⟨emb, fun _ => rfl, ?_, ?_, fun j => ?_⟩
  · have hmem0 : (0 : Fin (C.k + 1)) ∈ (S : Set (Fin (C.k + 1))) :=
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h0⟩)
    rw [← range_orderEmbOfFin S hk'] at hmem0
    rcases hmem0 with ⟨i, hi⟩
    exact le_antisymm ((emb.monotone (Fin.zero_le i)).trans (le_of_eq hi)) (Fin.zero_le _)
  · have hmeml : Fin.last C.k ∈ (S : Set (Fin (C.k + 1))) :=
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlast⟩)
    rw [← range_orderEmbOfFin S hk'] at hmeml
    rcases hmeml with ⟨i, hi⟩
    exact le_antisymm (Fin.le_last _) ((le_of_eq hi.symm).trans (emb.monotone (Fin.le_last i)))
  · change P j ↔ ∃ i, emb i = j
    have hiff : j ∈ (S : Set (Fin (C.k + 1))) ↔ j ∈ Set.range emb := by
      rw [range_orderEmbOfFin S hk']
    simpa [S, Set.mem_range] using hiff

private lemma chainPoint_peel_lemma2 {n : ℕ} (hn : 0 < n) (C : Chain n) {x y x' : Edge n → ℝ}
    {eps : ℝ} (_heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hx : IsChainPoint C x)
    (hy : y ∈ convexHull ℝ (indepVecSet (gaoMatroid C))) (hysum : ∑ e : Edge n, y e = (n : ℝ) - 1)
    (hx' : IsSp x') (hcomb : ∀ e, x e = eps * y e + (1 - eps) * x' e) :
    (∀ i : Fin (C.k + 1),
      ∑ e ∈ cutEdges (C.V i), x' e = ((∑ e ∈ cutEdges (C.V i), x e) - eps) / (1 - eps)) ∧
    (∀ P : Fin (C.k + 1) → Prop, [DecidablePred P] →
      (∀ i, P i ↔ ∑ e ∈ cutEdges (C.V i), x e < 2 - eps) →
      ∃ h0 : P 0, ∃ hlast : P (Fin.last C.k),
        IsChainPoint (subchain C P h0 hlast) x') ∧
    ((∀ i : Fin (C.k + 1), ∑ e ∈ cutEdges (C.V i), x e < 2 - eps) → IsChainPoint C x') := by
  obtain ⟨L, hLpos, hLsum, hLy⟩ := convexHull_gaoIndep_eq_gaoTrees hn C hy hysum
  have hsum_L : ∀ (S : Finset (Edge n)),
      ∑ e ∈ S, y e = (L.map fun p => p.1 * ∑ e ∈ S, indVec p.2 e).sum := by
    intro S
    simp_rw [hLy]
    clear hLy hLpos hLsum hy hysum hcomb hx hx'
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, mul_sum]
  have hy_cut : ∀ i : Fin (C.k + 1), ∑ e ∈ cutEdges (C.V i), y e = 1 := by
    intro i
    rw [hsum_L]
    have hmap : L.map (fun p => p.1 * ∑ e ∈ cutEdges (C.V i), indVec p.2 e) =
        L.map Prod.fst := by
      refine List.map_congr_left fun p hp => ?_
      have hcard := (isGaoTree_props hn C (hLpos p hp).2).2.1 i
      have hind : ∑ e ∈ cutEdges (C.V i), indVec p.2 e = ((p.2 ∩ cutEdges (C.V i)).card : ℝ) := by
        unfold indVec; rw [sum_boole]; norm_cast; rw [filter_mem_eq_inter, inter_comm]
      rw [hind, hcard, Nat.cast_one, mul_one]
    rw [hmap, hLsum]
  have hy_deg : ∀ r : Fin C.k,
      ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, y e = 2 * (levelSet C (r.1 + 1)).card := by
    intro r
    have hswap : ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, y e =
        (L.map fun p => p.1 * ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, indVec p.2 e).sum := by
      simp_rw [hsum_L]
      clear hsum_L hy_cut hLy hLpos hLsum hy hysum hcomb hx hx'
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib]
        rw [← mul_sum, ih]
    rw [hswap]
    have hmap : L.map (fun p => p.1 * ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, indVec p.2 e) =
        L.map fun p => p.1 * (2 * ((levelSet C (r.1 + 1)).card : ℝ)) := by
      refine List.map_congr_left fun p hp => ?_
      rw [gaoTree_level_deg_sum hn C (hLpos p hp).2 r]
    rw [hmap]
    have hfact : ∀ M : List (ℝ × Finset (Edge n)), ∀ c : ℝ,
        (M.map fun p => p.1 * c).sum = (M.map Prod.fst).sum * c := by
      intro M c
      induction M with
      | nil => simp
      | cons a tl ih => simp [ih, add_mul]
    rw [hfact, hLsum, one_mul]
  have h1me : 0 < 1 - eps := by linarith
  have hx'_cut : ∀ i : Fin (C.k + 1),
      ∑ e ∈ cutEdges (C.V i), x' e = ((∑ e ∈ cutEdges (C.V i), x e) - eps) / (1 - eps) := by
    intro i
    have h1 : ∑ e ∈ cutEdges (C.V i), x e =
        eps * (∑ e ∈ cutEdges (C.V i), y e) + (1 - eps) * (∑ e ∈ cutEdges (C.V i), x' e) := by
      simp_rw [hcomb, sum_add_distrib, ← mul_sum]
    rw [hy_cut i, mul_one] at h1
    field_simp
    linarith
  have hx'_deg : ∀ r : Fin C.k,
      ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, x' e = 2 * (levelSet C (r.1 + 1)).card := by
    intro r
    have h1 : ∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, x e =
        eps * (∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, y e) +
        (1 - eps) * (∑ v ∈ levelSet C (r.1 + 1), ∑ e ∈ incEdges v, x' e) := by
      simp_rw [hcomb, sum_add_distrib, ← mul_sum]
    rw [hx.2.2.2.2 r, hy_deg r] at h1
    have hne : (1 - eps : ℝ) ≠ 0 := ne_of_gt h1me
    apply mul_left_cancel₀ hne
    linarith
  refine ⟨hx'_cut, fun P _ hP => ?_, fun hall => ?_⟩
  · have h0 : P 0 := (hP 0).mpr (by rw [hx.2.1]; linarith)
    have hlast : P (Fin.last C.k) := (hP (Fin.last C.k)).mpr (by rw [hx.2.2.1]; linarith)
    refine ⟨h0, hlast, ?_⟩
    obtain ⟨emb, hembV, hemb0, hembl, hembP⟩ := subchain_emb_props C P h0 hlast
    refine ⟨hx', ?_, ?_, ?_, ?_⟩
    · rw [hembV 0, hemb0, hx'_cut 0, hx.2.1]; field_simp
    · rw [hembV (Fin.last _), hembl, hx'_cut (Fin.last C.k), hx.2.2.1]; field_simp
    · intro i
      rw [hembV i, hx'_cut (emb i)]
      have hlt : ∑ e ∈ cutEdges (C.V (emb i)), x e < 2 - eps :=
        (hP (emb i)).mp ((hembP (emb i)).mpr ⟨i, rfl⟩)
      rw [div_lt_iff₀ h1me]
      linarith
    · intro r
      let J : Finset (Fin C.k) :=
        univ.filter fun j => (emb r.castSucc).1 ≤ j.1 ∧ j.1 < (emb r.succ).1
      have hpw : (J : Set (Fin C.k)).PairwiseDisjoint (fun j => levelSet C (j.1 + 1)) := by
        intro j1 _ j2 _ hne
        rw [Function.onFun, disjoint_left]
        intro v h1 h2
        have hv1 := (mem_filter.mp h1).2
        have hv2 := (mem_filter.mp h2).2
        exact hne (Fin.ext (by omega))
      have hun : levelSet (subchain C P h0 hlast) (r.1 + 1) =
          J.biUnion fun j => levelSet C (j.1 + 1) := by
        ext v
        rw [levelSet_succ, mem_sdiff, hembV r.succ, hembV r.castSucc, ← lvl_le_iff, ← lvl_le_iff,
          mem_biUnion]
        constructor
        · rintro ⟨h1, h2⟩
          have hgt : (emb r.castSucc).1 < lvl C v := not_le.mp h2
          have hjlt : lvl C v - 1 < C.k := by have := (emb r.succ).2; omega
          refine ⟨⟨lvl C v - 1, hjlt⟩, ?_, ?_⟩
          · simp only [J, mem_filter, mem_univ, true_and]; omega
          · simp only [levelSet, mem_filter, mem_univ, true_and]; omega
        · rintro ⟨j, hjJ, hvj⟩
          simp only [J, mem_filter, mem_univ, true_and] at hjJ
          simp only [levelSet, mem_filter, mem_univ, true_and] at hvj
          omega
      rw [hun, sum_biUnion hpw, card_biUnion hpw, Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun j _ => hx'_deg j
  · refine ⟨hx', ?_, ?_, fun i => ?_, hx'_deg⟩
    · rw [hx'_cut 0, hx.2.1]; field_simp
    · rw [hx'_cut (Fin.last C.k), hx.2.2.1]; field_simp
    · rw [hx'_cut i, div_lt_iff₀ h1me]; linarith [hall i]

private lemma chainPoint_tight_gao_indep {n : ℕ} (hn : 0 < n) (C : Chain n) {x : Edge n → ℝ}
    (hx : IsChainPoint C x) {U : Finset (Fin n)} (hU : U.Nonempty)
    (htight : ∑ e ∈ inEdges U, x e = (U.card : ℝ) - 1) :
    ∃ F : Finset (Edge n),
      F ⊆ inEdges U ∧ (∀ e ∈ F, 0 < x e) ∧ GaoIndep C F ∧ F.card = U.card - 1 := by
  classical
  have hclaim1 : ∀ r1 r r2 : Fin (C.k + 2), r1 < r → r < r2 →
      (levelSet C r1.1 ∩ U).Nonempty → (levelSet C r2.1 ∩ U).Nonempty →
      (levelSet C r.1 ∩ U).Nonempty := by
    intro r1 r r2 h12 h23 hne1 hne2
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hlt_k : r.1 - 1 < C.k := by omega
    let j : Fin C.k := ⟨r.1 - 1, hlt_k⟩
    have hr_eq : r.1 = j.1 + 1 := by simp [j]; omega
    have hLr : levelSet C r.1 = C.V j.succ \ C.V j.castSucc := by
      rw [hr_eq, levelSet_succ]
    have hsubm := cutEdges_submod x (C.V j.succ) (C.V j.castSucc)ᶜ
    rw [cutEdges_compl] at hsubm
    have hAint : C.V j.succ ∩ (C.V j.castSucc)ᶜ = levelSet C r.1 := by
      rw [hLr]; ext v; simp [mem_inter, mem_compl, mem_sdiff]
    have hAun : C.V j.succ ∪ (C.V j.castSucc)ᶜ = univ := by
      ext v
      simp only [mem_union, mem_compl, mem_univ, iff_true]
      by_cases hv : v ∈ C.V j.castSucc
      · exact Or.inl (C.mono (Nat.le_succ _) hv)
      · exact Or.inr hv
    have hAsub : C.V j.succ \ (C.V j.castSucc)ᶜ = C.V j.castSucc := by
      ext v
      simp only [mem_sdiff, mem_compl, not_not]
      exact ⟨fun h => h.2, fun h => ⟨C.mono (Nat.le_succ _) h, h⟩⟩
    have hBsub : (C.V j.castSucc)ᶜ \ C.V j.succ = (C.V j.succ)ᶜ := by
      ext v
      simp only [mem_sdiff, mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => h (C.mono (Nat.le_succ _) h'), h⟩⟩
    rw [hAint, hAun, cutEdges_univ, sum_empty, add_zero, hAsub, hBsub] at hsubm
    have hcut_L : 2 ≤ ∑ e ∈ cutEdges (levelSet C r.1), x e := by
      have hhs := sum_incEdges_eq x (levelSet C r.1)
      have hdeg := hr_eq ▸ hx.2.2.2.2 j
      have hspL := hx.1.2.1 (levelSet C r.1) (levelSet_nonempty C r)
      linarith
    let U1 := U ∩ C.V j.castSucc
    let U2 := U ∩ (C.V j.succ)ᶜ
    have hU1_ne : U1.Nonempty := by
      rcases hne1 with ⟨v, hv⟩
      rcases mem_inter.mp hv with ⟨hvL, hvU⟩
      have hl := (mem_filter.mp hvL).2
      refine ⟨v, mem_inter.mpr ⟨hvU, (lvl_le_iff C v j.castSucc).mp ?_⟩⟩
      simp [j]; omega
    have hU2_ne : U2.Nonempty := by
      rcases hne2 with ⟨v, hv⟩
      rcases mem_inter.mp hv with ⟨hvL, hvU⟩
      have hl := (mem_filter.mp hvL).2
      refine ⟨v, mem_inter.mpr ⟨hvU, mem_compl.mpr fun h => ?_⟩⟩
      have := (lvl_le_iff C v j.succ).mpr h
      simp [j] at this; omega
    have hUdisj : Disjoint U1 U2 := by
      rw [disjoint_left]
      intro v h1 h2
      exact mem_compl.mp (mem_inter.mp h2).2 (C.mono (Nat.le_succ _) (mem_inter.mp h1).2)
    have hUun : U = U1 ∪ U2 := by
      ext v
      simp only [U1, U2, mem_union, mem_inter, mem_compl]
      constructor
      · intro hvU
        by_cases h1 : v ∈ C.V j.castSucc
        · exact Or.inl ⟨hvU, h1⟩
        · by_cases h2 : v ∈ C.V j.succ
          · exfalso
            have hvL : v ∈ levelSet C r.1 := by rw [hLr]; exact mem_sdiff.mpr ⟨h2, h1⟩
            exact notMem_empty v (hemp ▸ mem_inter.mpr ⟨hvL, hvU⟩)
          · exact Or.inr ⟨hvU, h2⟩
      · rintro (⟨hvU, _⟩ | ⟨hvU, _⟩) <;> exact hvU
    have hbet_sub : betweenEdges U1 U2 ⊆ betweenEdges (C.V j.castSucc) (C.V j.succ)ᶜ := by
      intro e he
      simp only [betweenEdges, U1, U2, mem_filter, mem_univ, true_and, mem_inter] at he ⊢
      tauto
    have hbet_ge : 1 ≤ ∑ e ∈ betweenEdges (C.V j.castSucc) (C.V j.succ)ᶜ, x e := by
      have hpart := inEdges_partition x hUdisj
      rw [← hUun, htight] at hpart
      have hcard_un : U.card = U1.card + U2.card := by
        rw [hUun, card_union_of_disjoint hUdisj]
      have hle1 := hx.1.2.1 U1 hU1_ne
      have hle2 := hx.1.2.1 U2 hU2_ne
      have hle_bet : ∑ e ∈ betweenEdges U1 U2, x e ≤
          ∑ e ∈ betweenEdges (C.V j.castSucc) (C.V j.succ)ᶜ, x e :=
        sum_le_sum_of_subset_of_nonneg hbet_sub fun e _ _ => hx.1.1 e
      have hcast : (U.card : ℝ) = (U1.card : ℝ) + (U2.card : ℝ) := by exact_mod_cast hcard_un
      linarith
    have hlt1 := hx.2.2.2.1 j.succ
    have hlt2 := hx.2.2.2.1 j.castSucc
    linarith
  obtain ⟨L, hLpos, hLsum, hLx⟩ := isSp_mem_convexHull_spanningTrees hn hx.1
  have hL_supp : ∀ p ∈ L, ∀ e ∈ p.2, 0 < x e := by
    intro p hp e he
    rw [hLx e]
    have hnon : ∀ q ∈ L, 0 ≤ q.1 * indVec q.2 e := fun q hq => by
      have := (hLpos q hq).1
      unfold indVec; split_ifs <;> linarith
    have hpos_p : 0 < p.1 * indVec p.2 e := by
      unfold indVec; simp [he, (hLpos p hp).1]
    have haux : ∀ M : List (ℝ × Finset (Edge n)),
        (∀ q ∈ M, 0 ≤ q.1 * indVec q.2 e) → p ∈ M →
        0 < (M.map fun q => q.1 * indVec q.2 e).sum := by
      intro M
      induction M with
      | nil => intro _ hm; simp at hm
      | cons a tl ih =>
        intro hnn hm
        simp only [List.map_cons, List.sum_cons]
        have ha0 : 0 ≤ a.1 * indVec a.2 e := hnn a List.mem_cons_self
        have htl0 : 0 ≤ (tl.map fun q => q.1 * indVec q.2 e).sum :=
          List.sum_nonneg fun r hr => by
            rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
            exact hnn q (List.mem_cons_of_mem a hq)
        rcases List.mem_cons.mp hm with rfl | hptl
        · linarith
        · linarith [ih (fun q hq => hnn q (List.mem_cons_of_mem a hq)) hptl]
    exact haux L hnon hp
  have hsum_L_in : ∀ A : Finset (Fin n),
      ∑ e ∈ inEdges A, x e = (L.map fun p => p.1 * ((p.2 ∩ inEdges A).card : ℝ)).sum := by
    intro A
    have h1 : ∑ e ∈ inEdges A, x e =
        (L.map fun p => p.1 * ∑ e ∈ inEdges A, indVec p.2 e).sum := by
      simp_rw [hLx]
      clear hLx hL_supp hLpos hLsum hclaim1 hx
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, mul_sum]
    rw [h1]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    congr 1
    unfold indVec
    rw [sum_boole]
    norm_cast
    rw [filter_mem_eq_inter, inter_comm]
  have hT_U : ∀ p ∈ L, ConnectedOn p.2 U := by
    intro p hp
    have hle_all : ∀ q ∈ L, ((q.2 ∩ inEdges U).card : ℝ) ≤ (U.card : ℝ) - 1 := by
      intro q hq
      have hle := forest_card_inEdges_le (hLpos q hq).2.1 hU
      have hUpos : 1 ≤ U.card := card_pos.mpr hU
      have : ((q.2 ∩ inEdges U).card : ℝ) ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rwa [Nat.cast_sub hUpos, Nat.cast_one] at this
    have heq : ((p.2 ∩ inEdges U).card : ℝ) = (U.card : ℝ) - 1 := by
      by_contra hne
      have hlt : ((p.2 ∩ inEdges U).card : ℝ) < (U.card : ℝ) - 1 :=
        lt_of_le_of_ne (hle_all p hp) hne
      have htot := hsum_L_in U
      rw [htight] at htot
      have hstrict : ∀ M : List (ℝ × Finset (Edge n)),
          (∀ q ∈ M, 0 < q.1 ∧ ((q.2 ∩ inEdges U).card : ℝ) ≤ (U.card : ℝ) - 1) →
          (∃ q ∈ M, ((q.2 ∩ inEdges U).card : ℝ) < (U.card : ℝ) - 1) →
          (M.map fun q => q.1 * ((q.2 ∩ inEdges U).card : ℝ)).sum <
            (M.map Prod.fst).sum * ((U.card : ℝ) - 1) := by
        intro M
        induction M with
        | nil => rintro _ ⟨q, hq, _⟩; simp at hq
        | cons a tl ih =>
          intro hall hex
          simp only [List.map_cons, List.sum_cons, add_mul]
          have ha := hall a List.mem_cons_self
          have htl_all : ∀ q ∈ tl, 0 < q.1 ∧ ((q.2 ∩ inEdges U).card : ℝ) ≤ (U.card : ℝ) - 1 :=
            fun q hq => hall q (List.mem_cons_of_mem a hq)
          have htl_le : (tl.map fun q => q.1 * ((q.2 ∩ inEdges U).card : ℝ)).sum ≤
              (tl.map Prod.fst).sum * ((U.card : ℝ) - 1) := by
            clear ih hex hall ha a
            induction tl with
            | nil => simp
            | cons b tl' ih' =>
              simp only [List.map_cons, List.sum_cons, add_mul]
              have hb := htl_all b List.mem_cons_self
              have h1 := mul_le_mul_of_nonneg_left hb.2 (le_of_lt hb.1)
              have h2 := ih' fun q hq => htl_all q (List.mem_cons_of_mem b hq)
              linarith
          rcases hex with ⟨q, hq, hqlt⟩
          rcases List.mem_cons.mp hq with rfl | hqtl
          · linarith [mul_lt_mul_of_pos_left hqlt ha.1]
          · linarith [mul_le_mul_of_nonneg_left ha.2 (le_of_lt ha.1), ih htl_all ⟨q, hqtl, hqlt⟩]
      have hst := hstrict L (fun q hq => ⟨(hLpos q hq).1, hle_all q hq⟩) ⟨p, hp, hlt⟩
      rw [hLsum, one_mul] at hst
      linarith
    have hUpos : 1 ≤ U.card := card_pos.mpr hU
    have hcast : ((p.2 ∩ inEdges U).card : ℝ) = ((U.card - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hUpos, Nat.cast_one]; exact heq
    exact (connectedOn_iff_card_eq (hLpos p hp).2.1 hU).mpr (by exact_mod_cast hcast)
  let supp : Finset (Edge n) := univ.filter fun e => 0 < x e
  have hclaim2 : ∀ a b : ℕ, a ≤ b → b < C.k + 2 →
      let S := univ.filter fun v : Fin n => a ≤ lvl C v ∧ lvl C v ≤ b
      (S ∩ U).Nonempty → ConnectedOn supp (S ∩ U) := by
    intro a b hab hb S hSU
    have hSne : S.Nonempty := hSU.mono inter_subset_left
    have hstrict_S : (S.card : ℝ) - 2 < ∑ e ∈ inEdges S, x e := by
      by_cases ha0 : a = 0
      · by_cases hbl : b = C.k + 1
        · have hSv : S = univ := by
            ext v
            simp only [S, mem_filter, mem_univ, true_and, iff_true]
            have := lvl_lt C v
            omega
          rw [hSv, inEdges_univ, hx.1.2.2, card_univ, Fintype.card_fin]
          linarith
        · have hb_lt : b < C.k + 1 := by omega
          let bf : Fin (C.k + 1) := ⟨b, hb_lt⟩
          have hSv : S = C.V bf := by
            ext v
            simp only [S, mem_filter, mem_univ, true_and, ← lvl_le_iff]
            simp [bf]; omega
          have hSc_ne : Sᶜ.Nonempty := by
            rw [hSv]
            obtain ⟨v, _, hv⟩ := exists_of_ssubset C.lt_univ
            exact ⟨v, mem_compl.mpr fun h => hv (C.mono (Fin.le_last bf) h)⟩
          have hpart := inEdges_partition x (show Disjoint S Sᶜ from disjoint_compl_right)
          have hSuniv : S ∪ Sᶜ = univ := by ext v; simp
          rw [hSuniv, inEdges_univ, hx.1.2.2] at hpart
          have hbet_eq : betweenEdges S Sᶜ = cutEdges S := by
            ext e
            simp only [betweenEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl]
          rw [hbet_eq] at hpart
          have hle_c := hx.1.2.1 Sᶜ hSc_ne
          have hcut_lt : ∑ e ∈ cutEdges S, x e < 2 := by rw [hSv]; exact hx.2.2.2.1 bf
          have hcc : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
            have h1 : S.card + Sᶜ.card = n := by
              rw [card_compl, Fintype.card_fin]
              have := card_le_univ S; rw [Fintype.card_fin] at this; omega
            exact_mod_cast h1
          linarith
      · by_cases hbl : b = C.k + 1
        · have ha_lt : a - 1 < C.k + 1 := by omega
          let af : Fin (C.k + 1) := ⟨a - 1, ha_lt⟩
          have hSv : S = (C.V af)ᶜ := by
            ext v
            simp only [S, mem_filter, mem_univ, true_and, mem_compl, ← lvl_le_iff]
            have := lvl_lt C v
            simp [af]; omega
          have hSc_ne : Sᶜ.Nonempty := by
            rw [hSv, compl_compl]
            exact C.ne_zero.mono (C.mono (Fin.zero_le af))
          have hpart := inEdges_partition x (show Disjoint S Sᶜ from disjoint_compl_right)
          have hSuniv : S ∪ Sᶜ = univ := by ext v; simp
          rw [hSuniv, inEdges_univ, hx.1.2.2] at hpart
          have hbet_eq : betweenEdges S Sᶜ = cutEdges S := by
            ext e
            simp only [betweenEdges, cutEdges, mem_filter, mem_univ, true_and, mem_compl]
          rw [hbet_eq] at hpart
          have hle_c := hx.1.2.1 Sᶜ hSc_ne
          have hcut_lt : ∑ e ∈ cutEdges S, x e < 2 := by
            rw [hSv, cutEdges_compl]; exact hx.2.2.2.1 af
          have hcc : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
            have h1 : S.card + Sᶜ.card = n := by
              rw [card_compl, Fintype.card_fin]
              have := card_le_univ S; rw [Fintype.card_fin] at this; omega
            exact_mod_cast h1
          linarith
        · have ha_lt : a - 1 < C.k + 1 := by omega
          have hb_lt : b < C.k + 1 := by omega
          let af : Fin (C.k + 1) := ⟨a - 1, ha_lt⟩
          let bf : Fin (C.k + 1) := ⟨b, hb_lt⟩
          let J : Finset (Fin C.k) := univ.filter fun j => a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b
          have hpw : (J : Set (Fin C.k)).PairwiseDisjoint (fun j => levelSet C (j.1 + 1)) := by
            intro j1 _ j2 _ hne
            rw [Function.onFun, disjoint_left]
            intro v h1 h2
            exact hne (Fin.ext (by
              have hv1 := (mem_filter.mp h1).2
              have hv2 := (mem_filter.mp h2).2
              omega))
          have hSun : S = J.biUnion fun j => levelSet C (j.1 + 1) := by
            ext v
            simp only [S, J, levelSet, mem_filter, mem_univ, true_and, mem_biUnion]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨lvl C v - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
            · rintro ⟨j, ⟨h1, h2⟩, hv⟩
              omega
          have hdeg_S : ∑ v ∈ S, ∑ e ∈ incEdges v, x e = 2 * (S.card : ℝ) := by
            rw [hSun, sum_biUnion hpw, card_biUnion hpw, Nat.cast_sum, mul_sum]
            exact sum_congr rfl fun j _ => hx.2.2.2.2 j
          have hcut_sub : cutEdges S ⊆ cutEdges (C.V af) ∪ cutEdges (C.V bf) := by
            intro e he
            rw [mem_union, mem_cutEdges_chain_iff, mem_cutEdges_chain_iff]
            simp only [cutEdges, S, mem_filter, mem_univ, true_and] at he
            simp only [af, bf]
            omega
          have hcut_le : ∑ e ∈ cutEdges S, x e ≤
              (∑ e ∈ cutEdges (C.V af), x e) + (∑ e ∈ cutEdges (C.V bf), x e) := by
            have h1 : ∑ e ∈ cutEdges S, x e ≤
                ∑ e ∈ cutEdges (C.V af) ∪ cutEdges (C.V bf), x e :=
              sum_le_sum_of_subset_of_nonneg hcut_sub fun e _ _ => hx.1.1 e
            have h2 := sum_union_inter (s₁ := cutEdges (C.V af)) (s₂ := cutEdges (C.V bf)) (f := x)
            have h3 : 0 ≤ ∑ e ∈ cutEdges (C.V af) ∩ cutEdges (C.V bf), x e :=
              sum_nonneg fun e _ => hx.1.1 e
            linarith
          have hhs := sum_incEdges_eq x S
          have hlt1 := hx.2.2.2.1 af
          have hlt2 := hx.2.2.2.1 bf
          linarith
    have hex_T : ∃ p ∈ L, (S.card : ℝ) - 2 < ((p.2 ∩ inEdges S).card : ℝ) := by
      by_contra hno
      push Not at hno
      have htot := hsum_L_in S
      have hle : (L.map fun p => p.1 * ((p.2 ∩ inEdges S).card : ℝ)).sum ≤
          (L.map Prod.fst).sum * ((S.card : ℝ) - 2) := by
        have hpos' : ∀ q ∈ L, 0 < q.1 := fun q hq => (hLpos q hq).1
        clear htot hstrict_S hLsum hLpos hsum_L_in hT_U hL_supp hLx
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have h1 := mul_le_mul_of_nonneg_left (hno a List.mem_cons_self)
            (le_of_lt (hpos' a List.mem_cons_self))
          have h2 := ih (fun q hq => hno q (List.mem_cons_of_mem a hq))
            (fun q hq => hpos' q (List.mem_cons_of_mem a hq))
          linarith
      rw [hLsum, one_mul] at hle
      linarith
    rcases hex_T with ⟨p, hp, hplt⟩
    have hSpos : 1 ≤ S.card := card_pos.mpr hSne
    have hle_S := forest_card_inEdges_le (hLpos p hp).2.1 hSne
    have heq_S : (p.2 ∩ inEdges S).card = S.card - 1 := by
      have hgt_nat : S.card - 1 ≤ (p.2 ∩ inEdges S).card := by
        by_contra hlt'
        push Not at hlt'
        have hle2 : (p.2 ∩ inEdges S).card + 2 ≤ S.card := by omega
        have hle2r : ((p.2 ∩ inEdges S).card : ℝ) + 2 ≤ (S.card : ℝ) := by exact_mod_cast hle2
        linarith
      omega
    have hconnS : ConnectedOn p.2 S := (connectedOn_iff_card_eq (hLpos p hp).2.1 hSne).mpr heq_S
    have hconnU : ConnectedOn p.2 U := hT_U p hp
    have hconnSU : ConnectedOn p.2 (S ∩ U) :=
      connectedOn_inter (hLpos p hp).2.1 hSne hU hSU hconnS hconnU
    intro u hu v hv
    refine reachOf_mono (inter_subset_inter_right fun e he => ?_) (hconnSU u hu v hv)
    exact mem_filter.mpr ⟨mem_univ _, hL_supp p hp e he⟩
  let IU : Finset (Fin (C.k + 2)) := univ.filter fun r => (levelSet C r.1 ∩ U).Nonempty
  have hIU_ne : IU.Nonempty := by
    rcases hU with ⟨u, hu⟩
    refine ⟨⟨lvl C u, lvl_lt C u⟩, mem_filter.mpr ⟨mem_univ _, u, ?_⟩⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hu⟩
  let rmin := IU.min' hIU_ne
  let rmax := IU.max' hIU_ne
  have hIU_iff : ∀ r : Fin (C.k + 2), r ∈ IU ↔ rmin ≤ r ∧ r ≤ rmax := by
    intro r
    constructor
    · intro hr; exact ⟨min'_le IU r hr, le_max' IU r hr⟩
    · rintro ⟨h1, h2⟩
      by_cases h1e : rmin = r
      · exact h1e ▸ min'_mem IU hIU_ne
      · by_cases h2e : r = rmax
        · exact h2e ▸ max'_mem IU hIU_ne
        · exact mem_filter.mpr ⟨mem_univ _, hclaim1 rmin r rmax
            (lt_of_le_of_ne h1 h1e) (lt_of_le_of_ne h2 h2e)
            (mem_filter.mp (min'_mem IU hIU_ne)).2 (mem_filter.mp (max'_mem IU hIU_ne)).2⟩
  have hFr : ∀ r ∈ IU, ∃ Fr : Finset (Edge n),
      Fr ⊆ supp ∩ inEdges (levelSet C r.1 ∩ U) ∧ IsForest Fr ∧
      Fr.card = (levelSet C r.1 ∩ U).card - 1 := by
    intro r hr
    have hne : (levelSet C r.1 ∩ U).Nonempty := (mem_filter.mp hr).2
    have hSeq : (univ.filter fun v : Fin n => r.1 ≤ lvl C v ∧ lvl C v ≤ r.1) = levelSet C r.1 := by
      ext v; simp only [levelSet, mem_filter, mem_univ, true_and]; omega
    have hconn : ConnectedOn supp (levelSet C r.1 ∩ U) := by
      have := hclaim2 r.1 r.1 le_rfl r.2 (hSeq.symm ▸ hne)
      rwa [hSeq] at this
    let Xr := supp ∩ inEdges (levelSet C r.1 ∩ U)
    obtain ⟨Fr, hFrsub, hFrf, hFrcard⟩ := (cycleMatroid n).exists_indep_card_eq_rank Xr
    have hrank : (cycleMatroid n).rank Xr = (levelSet C r.1 ∩ U).card - 1 := by
      rw [cycleMatroid_rank_eq]
      let W := levelSet C r.1 ∩ U
      have hiso : ∀ v ∈ Wᶜ, compOf Xr v = {v} := by
        intro v hv
        ext u
        simp only [mem_compOf, mem_singleton]
        constructor
        · intro hru
          induction hru with
          | refl => rfl
          | tail _ hab ih =>
            rw [ih] at hab
            rcases hab with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact absurd (h1 ▸ (mem_filter.mp (mem_inter.mp he).2).2.1) (mem_compl.mp hv)
            · exact absurd (h2 ▸ (mem_filter.mp (mem_inter.mp he).2).2.2) (mem_compl.mp hv)
        · rintro rfl; exact reachOf_refl Xr _
      rcases hne with ⟨u0, hu0⟩
      have hcomps : compsOf Xr = insert (compOf Xr u0) (Wᶜ.image (compOf Xr)) := by
        ext A
        simp only [compsOf, mem_image, mem_univ, true_and, mem_insert, mem_compl]
        constructor
        · rintro ⟨v, rfl⟩
          by_cases hv : v ∈ W
          · exact Or.inl (compOf_eq_of_reach (hconn v hv u0 hu0))
          · exact Or.inr ⟨v, hv, rfl⟩
        · rintro (rfl | ⟨v, _, rfl⟩)
          · exact ⟨u0, rfl⟩
          · exact ⟨v, rfl⟩
      have hnot : compOf Xr u0 ∉ Wᶜ.image (compOf Xr) := by
        intro hm
        rcases mem_image.mp hm with ⟨v, hv, heq⟩
        have := heq ▸ self_mem_compOf Xr u0
        rw [hiso v hv, mem_singleton] at this
        exact mem_compl.mp hv (this ▸ hu0)
      have hinj : Set.InjOn (compOf Xr) (Wᶜ : Finset (Fin n)) := by
        intro v1 hv1 v2 hv2 heq
        rw [hiso v1 (mem_coe.mp hv1), hiso v2 (mem_coe.mp hv2)] at heq
        exact singleton_injective heq
      have hnc : numComps Xr = Wᶜ.card + 1 := by
        unfold numComps
        rw [hcomps, card_insert_of_notMem hnot, card_image_of_injOn hinj]
      have hcc : Wᶜ.card + W.card = n := by
        rw [card_compl, Fintype.card_fin]
        have := card_le_univ W; rw [Fintype.card_fin] at this; omega
      have hWpos : 1 ≤ W.card := card_pos.mpr ⟨u0, hu0⟩
      dsimp only [W] at hcc hWpos hnc
      omega
    exact ⟨Fr, hFrsub, hFrf, hFrcard.trans hrank⟩
  let IG : Finset (Fin (C.k + 1)) := univ.filter fun i => rmin.1 ≤ i.1 ∧ i.1 < rmax.1
  have hGe : ∀ i ∈ IG, ∃ e ∈ supp ∩ inEdges U ∩ gaoEdges C i, True := by
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨h1, h2⟩
    have hi0 : (⟨i.1, by omega⟩ : Fin (C.k + 2)) ∈ IU :=
      (hIU_iff ⟨i.1, by omega⟩).mpr ⟨h1, Nat.le_of_lt h2⟩
    have hi1 : (⟨i.1 + 1, by omega⟩ : Fin (C.k + 2)) ∈ IU :=
      (hIU_iff ⟨i.1 + 1, by omega⟩).mpr ⟨by change rmin.1 ≤ i.1 + 1; omega, h2⟩
    rcases (mem_filter.mp hi0).2 with ⟨u0, hu0⟩
    rcases (mem_filter.mp hi1).2 with ⟨u1, hu1⟩
    let S := univ.filter fun v : Fin n => i.1 ≤ lvl C v ∧ lvl C v ≤ i.1 + 1
    have hu0_lvl : lvl C u0 = i.1 := (mem_filter.mp (mem_inter.mp hu0).1).2
    have hu1_lvl : lvl C u1 = i.1 + 1 := (mem_filter.mp (mem_inter.mp hu1).1).2
    have hu0S : u0 ∈ S ∩ U := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, (mem_inter.mp hu0).2⟩
    have hu1S : u1 ∈ S ∩ U := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, (mem_inter.mp hu1).2⟩
    have hconn := hclaim2 i.1 (i.1 + 1) (Nat.le_succ _) (by omega) ⟨u0, hu0S⟩
    have hr := hconn u0 hu0S u1 hu1S
    have hcross : ∀ x y, reachOf (supp ∩ inEdges (S ∩ U)) x y →
        lvl C x = i.1 → lvl C y = i.1 + 1 →
        ∃ e ∈ supp ∩ inEdges (S ∩ U), e ∈ gaoEdges C i := by
      intro x y hxy hx' hy'
      induction hxy with
      | refl => omega
      | tail _ hab ih =>
        rcases hab with ⟨e, he, hend⟩
        have heS : e ∈ inEdges (S ∩ U) := (mem_inter.mp he).2
        have h1S := (mem_filter.mp (mem_inter.mp (mem_filter.mp heS).2.1).1).2
        have h2S := (mem_filter.mp (mem_inter.mp (mem_filter.mp heS).2.2).1).2
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hl : lvl C e.1.1 = i.1
          · exact ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hl, hy'⟩⟩⟩
          · exact ih (by omega)
        · by_cases hl : lvl C e.1.2 = i.1
          · exact ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hl, hy'⟩⟩⟩
          · exact ih (by omega)
    obtain ⟨e, he, hegi⟩ := hcross u0 u1 hr hu0_lvl hu1_lvl
    refine ⟨e, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp he).1, ?_⟩, hegi⟩, trivial⟩
    have heSU := (mem_filter.mp (mem_inter.mp he).2).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp heSU.1).2, (mem_inter.mp heSU.2).2⟩
  choose Fr hFr_sub hFr_f hFr_card using hFr
  choose ge hge_mem _ using hGe
  let FL : Finset (Edge n) := IU.attach.biUnion fun r => Fr r.1 r.2
  let FG : Finset (Edge n) := IG.attach.image fun i => ge i.1 i.2
  refine ⟨FL ∪ FG, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with h1 | h2
    · rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
      have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r.1 r.2 hr)).2).2
      exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hesub.1).2, (mem_inter.mp hesub.2).2⟩
    · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
      exact (mem_inter.mp (mem_inter.mp (hge_mem i.1 i.2)).1).2
  · intro e he
    rcases mem_union.mp he with h1 | h2
    · rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
      exact (mem_filter.mp (mem_inter.mp (hFr_sub r.1 r.2 hr)).1).2
    · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
      exact (mem_filter.mp (mem_inter.mp (mem_inter.mp (hge_mem i.1 i.2)).1).1).2
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with h1 | h2
      · rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
        have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r.1 r.2 hr)).2).2
        exact Or.inl ⟨r.1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hesub.1).1,
          (mem_inter.mp hesub.2).1⟩⟩
      · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
        exact Or.inr ⟨i.1, (mem_inter.mp (hge_mem i.1 i.2)).2⟩
    · intro r
      by_cases hr : r ∈ IU
      · have hsub : (FL ∪ FG) ∩ inEdges (levelSet C r.1) ⊆ Fr r hr := by
          intro e he
          rcases mem_inter.mp he with ⟨heU, her⟩
          rcases mem_union.mp heU with h1 | h2
          · rcases mem_biUnion.mp h1 with ⟨r', _, hr'⟩
            have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r'.1 r'.2 hr')).2).2
            have hl1 := (mem_filter.mp (mem_inter.mp hesub.1).1).2
            have hl2 := (mem_filter.mp (mem_filter.mp her).2.1).2
            have hreq : r'.1 = r := Fin.ext (hl1.symm.trans hl2)
            subst hreq; exact hr'
          · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
            exact absurd (gaoEdges_subset_cutEdges C i.1 (mem_inter.mp (hge_mem i.1 i.2)).2)
              (Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i.1) her)
        exact isForest_subset (hFr_f r hr) hsub
      · have hemp : (FL ∪ FG) ∩ inEdges (levelSet C r.1) = ∅ := by
          ext e
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro heU her
          rcases mem_union.mp heU with h1 | h2
          · rcases mem_biUnion.mp h1 with ⟨r', _, hr'⟩
            have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r'.1 r'.2 hr')).2).2
            have hl1 := (mem_filter.mp (mem_inter.mp hesub.1).1).2
            have hl2 := (mem_filter.mp (mem_filter.mp her).2.1).2
            have hreq : r'.1 = r := Fin.ext (hl1.symm.trans hl2)
            exact hr (hreq ▸ r'.2)
          · rcases mem_image.mp h2 with ⟨i, _, rfl⟩
            exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1 i.1) her
              (gaoEdges_subset_cutEdges C i.1 (mem_inter.mp (hge_mem i.1 i.2)).2)
        rw [hemp]; exact isForest_empty n
    · intro i
      by_cases hi : i ∈ IG
      · have hsub : (FL ∪ FG) ∩ gaoEdges C i ⊆ {ge i hi} := by
          intro e he
          rw [mem_singleton]
          rcases mem_inter.mp he with ⟨heU, hei⟩
          rcases mem_union.mp heU with h1 | h2
          · rcases mem_biUnion.mp h1 with ⟨r', _, hr'⟩
            have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r'.1 r'.2 hr')).2).2
            have her' : e ∈ inEdges (levelSet C r'.1.1) :=
              mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hesub.1).1, (mem_inter.mp hesub.2).1⟩
            exact absurd (gaoEdges_subset_cutEdges C i hei)
              (Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r'.1.1 i) her')
          · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            have hji : j.1 = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hne)
                (mem_inter.mp (hge_mem j.1 j.2)).2 (gaoEdges_subset_cutEdges C i hei)
            subst hji; rfl
        exact (card_le_card hsub).trans (by simp)
      · have hemp : (FL ∪ FG) ∩ gaoEdges C i = ∅ := by
          ext e
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro heU hei
          rcases mem_union.mp heU with h1 | h2
          · rcases mem_biUnion.mp h1 with ⟨r', _, hr'⟩
            have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r'.1 r'.2 hr')).2).2
            have her' : e ∈ inEdges (levelSet C r'.1.1) :=
              mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hesub.1).1, (mem_inter.mp hesub.2).1⟩
            exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r'.1.1 i) her'
              (gaoEdges_subset_cutEdges C i hei)
          · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
            have hji : j.1 = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hne)
                (mem_inter.mp (hge_mem j.1 j.2)).2 (gaoEdges_subset_cutEdges C i hei)
            exact hi (hji ▸ j.2)
        rw [hemp]; simp
  · have hdisj_LF : Disjoint FL FG := by
      rw [disjoint_left]
      intro e h1 h2
      rcases mem_biUnion.mp h1 with ⟨r, _, hr⟩
      rcases mem_image.mp h2 with ⟨i, _, rfl⟩
      have hesub := (mem_filter.mp (mem_inter.mp (hFr_sub r.1 r.2 hr)).2).2
      have her : ge i.1 i.2 ∈ inEdges (levelSet C r.1.1) :=
        mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hesub.1).1, (mem_inter.mp hesub.2).1⟩
      exact Finset.disjoint_left.mp (levelEdges_disjoint_cutEdges C r.1.1 i.1) her
        (gaoEdges_subset_cutEdges C i.1 (mem_inter.mp (hge_mem i.1 i.2)).2)
    have hpwL : (IU.attach : Set {r // r ∈ IU}).PairwiseDisjoint (fun r => Fr r.1 r.2) := by
      intro r1 _ r2 _ hne
      rw [Function.onFun, disjoint_left]
      intro e h1 h2
      have hs1 := (mem_filter.mp (mem_inter.mp (hFr_sub r1.1 r1.2 h1)).2).2
      have hs2 := (mem_filter.mp (mem_inter.mp (hFr_sub r2.1 r2.2 h2)).2).2
      have hl1 := (mem_filter.mp (mem_inter.mp hs1.1).1).2
      have hl2 := (mem_filter.mp (mem_inter.mp hs2.1).1).2
      exact hne (Subtype.ext (Fin.ext (hl1.symm.trans hl2)))
    have hinjG : Set.InjOn (fun i : {i // i ∈ IG} => ge i.1 i.2) (IG.attach : Finset _) := by
      intro i1 _ i2 _ heq
      dsimp only at heq
      by_contra hne
      have hne1 : i1.1 ≠ i2.1 := fun h => hne (Subtype.ext h)
      have hm1 := (mem_inter.mp (hge_mem i1.1 i1.2)).2
      have hm2 := (mem_inter.mp (hge_mem i2.1 i2.2)).2
      rw [← heq] at hm2
      exact Finset.disjoint_left.mp (gaoEdges_disjoint_cutEdges C hne1) hm1
        (gaoEdges_subset_cutEdges C i2.1 hm2)
    have hFL_card : FL.card = ∑ r ∈ IU, ((levelSet C r.1 ∩ U).card - 1) := by
      unfold FL
      rw [card_biUnion hpwL]
      calc
        ∑ r ∈ IU.attach, (Fr r.1 r.2).card
            = ∑ r ∈ IU.attach, ((levelSet C r.1.1 ∩ U).card - 1) :=
              sum_congr rfl fun r _ => hFr_card r.1 r.2
        _ = ∑ r ∈ IU, ((levelSet C r.1 ∩ U).card - 1) :=
              sum_attach IU (fun r => (levelSet C r.1 ∩ U).card - 1)
    have hFG_card : FG.card = IG.card := by
      unfold FG
      rw [card_image_of_injOn hinjG, card_attach]
    have hU_sum : ∑ r ∈ IU, (levelSet C r.1 ∩ U).card = U.card := by
      have hpwU : (IU : Set (Fin (C.k + 2))).PairwiseDisjoint (fun r => levelSet C r.1 ∩ U) := by
        intro r1 _ r2 _ hne
        rw [Function.onFun, disjoint_left]
        intro v h1 h2
        have hl1 := (mem_filter.mp (mem_inter.mp h1).1).2
        have hl2 := (mem_filter.mp (mem_inter.mp h2).1).2
        exact hne (Fin.ext (hl1.symm.trans hl2))
      have hunU : (IU.biUnion fun r => levelSet C r.1 ∩ U) = U := by
        ext v
        simp only [mem_biUnion, mem_inter, levelSet, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, _, _, hvU⟩; exact hvU
        · intro hvU
          refine ⟨⟨lvl C v, lvl_lt C v⟩, ?_, rfl, hvU⟩
          exact mem_filter.mpr
            ⟨mem_univ _, v, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hvU⟩⟩
      rw [← card_biUnion hpwU, hunU]
    have hIU_card : IU.card = IG.card + 1 := by
      have hbi : IU = insert rmax (IG.image fun i => ⟨i.1, by omega⟩) := by
        ext r
        simp only [hIU_iff, mem_insert, mem_image, IG, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hre : r = rmax
          · exact Or.inl hre
          · have hlt : r.1 < rmax.1 := lt_of_le_of_ne h2 (fun h => hre (Fin.ext h))
            exact Or.inr ⟨⟨r.1, by omega⟩, ⟨h1, hlt⟩, Fin.ext rfl⟩
        · rintro (rfl | ⟨i, ⟨h1, h2⟩, rfl⟩)
          · exact ⟨min'_le IU rmax (max'_mem IU hIU_ne), le_rfl⟩
          · exact ⟨h1, Nat.le_of_lt h2⟩
      have hnot : rmax ∉ IG.image (fun i : Fin (C.k + 1) =>
          (⟨i.1, by omega⟩ : Fin (C.k + 2))) := by
        simp only [mem_image, IG, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro i hi heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      have hinjI : Set.InjOn (fun i : Fin (C.k + 1) => (⟨i.1, by omega⟩ : Fin (C.k + 2)))
          (IG : Finset _) := by
        intro i1 _ i2 _ heq
        dsimp only at heq
        have hval := congrArg (fun x : Fin (C.k + 2) => x.1) heq
        exact Fin.ext hval
      rw [hbi, card_insert_of_notMem hnot, card_image_of_injOn hinjI]
    have hsum_add : (∑ r ∈ IU, ((levelSet C r.1 ∩ U).card - 1)) + IU.card = U.card := by
      have h1 : ∑ r ∈ IU, (((levelSet C r.1 ∩ U).card - 1) + 1) =
          ∑ r ∈ IU, (levelSet C r.1 ∩ U).card := by
        refine sum_congr rfl fun r hr => ?_
        have hpos : 1 ≤ (levelSet C r.1 ∩ U).card := card_pos.mpr (mem_filter.mp hr).2
        omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hU_sum] at h1
      exact h1
    rw [card_union_of_disjoint hdisj_LF, hFL_card, hFG_card]
    have hUpos : 1 ≤ U.card := card_pos.mpr hU
    omega

private lemma chainPoint_tight_rank_eq {n : ℕ} (hn : 0 < n) (C : Chain n) {x : Edge n → ℝ}
    (hx : IsChainPoint C x) (X : Finset (Edge n))
    (hX : ∑ e ∈ X, x e = ((cycleMatroid n).rank X : ℝ)) :
    (gaoMatroid C).rank X = (cycleMatroid n).rank X := by
  classical
  have hle_rank : (gaoMatroid C).rank X ≤ (cycleMatroid n).rank X := by
    obtain ⟨I, hIX, hIg, hIcard⟩ := (gaoMatroid C).exists_indep_card_eq_rank X
    rw [← hIcard]
    exact (cycleMatroid n).card_le_rank (gaoIndep_isForest C hIg) hIX
  have hX_sub : X ⊆ (compsOf X).biUnion inEdges := by
    intro e heX
    refine mem_biUnion.mpr ⟨compOf X e.1.1, mem_image_of_mem _ (mem_univ _), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, self_mem_compOf X e.1.1, mem_compOf.mpr (reachOf_of_mem heX)⟩
  have hpw_E : (compsOf X : Set (Finset (Fin n))).PairwiseDisjoint inEdges := by
    intro A hA B hB hAB
    rcases mem_image.mp hA with ⟨u, _, rfl⟩
    rcases mem_image.mp hB with ⟨v, _, rfl⟩
    have hnr : ¬ reachOf X u v := fun hr => hAB (compOf_eq_of_reach hr)
    rw [Function.onFun, disjoint_left]
    intro e heA heB
    exact Finset.disjoint_left.mp (compOf_disjoint hnr)
      (mem_filter.mp heA).2.1 (mem_filter.mp heB).2.1
  have hpw_V : (compsOf X : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases mem_image.mp hA with ⟨u, _, rfl⟩
    rcases mem_image.mp hB with ⟨v, _, rfl⟩
    exact compOf_disjoint fun hr => hAB (compOf_eq_of_reach hr)
  have hX_eq_union : X = (compsOf X).biUnion fun A => X ∩ inEdges A := by
    ext e
    simp only [mem_biUnion, mem_inter]
    constructor
    · intro heX
      rcases mem_biUnion.mp (hX_sub heX) with ⟨A, hA, heA⟩
      exact ⟨A, hA, heX, heA⟩
    · rintro ⟨_, _, heX, _⟩; exact heX
  have hpw_X : (compsOf X : Set (Finset (Fin n))).PairwiseDisjoint (fun A => X ∩ inEdges A) :=
    fun A hA B hB hAB =>
      (hpw_E hA hB hAB).mono inter_subset_right inter_subset_right
  have hcomp_ne : ∀ A ∈ compsOf X, A.Nonempty := by
    intro A hA
    rcases mem_image.mp hA with ⟨v, _, rfl⟩
    exact ⟨v, self_mem_compOf X v⟩
  have hcard_sum : ∑ A ∈ compsOf X, (A.card - 1) = (cycleMatroid n).rank X := by
    rw [cycleMatroid_rank_eq]
    have hun : (compsOf X).biUnion id = univ := by
      ext v
      simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨compOf X v, mem_image_of_mem _ (mem_univ v), self_mem_compOf X v⟩
    have hsum_A : ∑ A ∈ compsOf X, A.card = n := by
      have hbi := card_biUnion hpw_V
      simp only [id_eq] at hbi
      rw [← hbi, hun, card_univ, Fintype.card_fin]
    have h1 : ∑ A ∈ compsOf X, ((A.card - 1) + 1) = ∑ A ∈ compsOf X, A.card :=
      sum_congr rfl fun A hA => by have := card_pos.mpr (hcomp_ne A hA); omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum_A] at h1
    change (∑ A ∈ compsOf X, (A.card - 1)) + numComps X = n at h1
    omega
  have hA_tight : ∀ A ∈ compsOf X,
      (∑ e ∈ inEdges A, x e = (A.card : ℝ) - 1) ∧
      (∀ e ∈ inEdges A, 0 < x e → e ∈ X) := by
    have hle_each : ∀ A ∈ compsOf X, ∑ e ∈ X ∩ inEdges A, x e ≤ (A.card : ℝ) - 1 := fun A hA =>
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx.1.1 e).trans
        (hx.1.2.1 A (hcomp_ne A hA))
    have hsum_eq : ∑ A ∈ compsOf X, ∑ e ∈ X ∩ inEdges A, x e =
        ∑ A ∈ compsOf X, ((A.card : ℝ) - 1) := by
      rw [← sum_biUnion hpw_X, ← hX_eq_union, hX, ← hcard_sum, Nat.cast_sum]
      refine sum_congr rfl fun A hA => ?_
      have hpos : 1 ≤ A.card := card_pos.mpr (hcomp_ne A hA)
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have heq_each : ∀ A ∈ compsOf X, ∑ e ∈ X ∩ inEdges A, x e = (A.card : ℝ) - 1 := by
      intro A hA
      by_contra hne
      have hlt : ∑ e ∈ X ∩ inEdges A, x e < (A.card : ℝ) - 1 :=
        lt_of_le_of_ne (hle_each A hA) hne
      have := sum_lt_sum hle_each ⟨A, hA, hlt⟩
      linarith
    intro A hA
    have h1 := heq_each A hA
    have h2 := hx.1.2.1 A (hcomp_ne A hA)
    have h3 : ∑ e ∈ X ∩ inEdges A, x e ≤ ∑ e ∈ inEdges A, x e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx.1.1 e
    refine ⟨by linarith, fun e heA hpos => ?_⟩
    by_contra hnotX
    have hsub : insert e (X ∩ inEdges A) ⊆ inEdges A := insert_subset heA inter_subset_right
    have hnot : e ∉ X ∩ inEdges A := fun h => hnotX (mem_inter.mp h).1
    have h4 : x e + ∑ f ∈ X ∩ inEdges A, x f ≤ ∑ f ∈ inEdges A, x f := by
      rw [← sum_insert hnot]
      exact sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hx.1.1 f
    linarith
  have hex_FA : ∀ A ∈ compsOf X, ∃ FA : Finset (Edge n),
      FA ⊆ inEdges A ∧ (∀ e ∈ FA, 0 < x e) ∧ GaoIndep C FA ∧ FA.card = A.card - 1 := fun A hA =>
    chainPoint_tight_gao_indep hn C hx (hcomp_ne A hA) (hA_tight A hA).1
  choose FA hFA_sub hFA_pos hFA_ind hFA_card using hex_FA
  have hno_two : ∀ A (hA : A ∈ compsOf X), ∀ B (hB : B ∈ compsOf X), A ≠ B →
      ∀ i : Fin (C.k + 1),
        (FA A hA ∩ gaoEdges C i).Nonempty → (FA B hB ∩ gaoEdges C i).Nonempty → False := by
    intro A hA B hB hAB i hAi hBi
    have hcross_ge : ∀ W (hW : W ∈ compsOf X), (FA W hW ∩ gaoEdges C i).Nonempty →
        1 ≤ ∑ e ∈ betweenEdges (W ∩ C.V i) (W ∩ (C.V i)ᶜ), x e := by
      intro W hW hWi
      rcases hWi with ⟨e, he⟩
      rcases mem_inter.mp he with ⟨heF, heg⟩
      have heW := (mem_filter.mp (hFA_sub W hW heF)).2
      have hecut := (mem_filter.mp (gaoEdges_subset_cutEdges C i heg)).2
      have hW1_ne : (W ∩ C.V i).Nonempty := by
        rcases hecut with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨e.1.1, mem_inter.mpr ⟨heW.1, h1⟩⟩
        · exact ⟨e.1.2, mem_inter.mpr ⟨heW.2, h1⟩⟩
      have hW2_ne : (W ∩ (C.V i)ᶜ).Nonempty := by
        rcases hecut with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨e.1.2, mem_inter.mpr ⟨heW.2, mem_compl.mpr h2⟩⟩
        · exact ⟨e.1.1, mem_inter.mpr ⟨heW.1, mem_compl.mpr h2⟩⟩
      have hdisj : Disjoint (W ∩ C.V i) (W ∩ (C.V i)ᶜ) :=
        disjoint_compl_right.mono inter_subset_right inter_subset_right
      have hun : W = (W ∩ C.V i) ∪ (W ∩ (C.V i)ᶜ) := by
        ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
      have hpart := inEdges_partition x hdisj
      rw [← hun, (hA_tight W hW).1] at hpart
      have hcard : (W.card : ℝ) = ((W ∩ C.V i).card : ℝ) + ((W ∩ (C.V i)ᶜ).card : ℝ) := by
        have h1 : W.card = (W ∩ C.V i).card + (W ∩ (C.V i)ᶜ).card := by
          conv_lhs => rw [hun]
          exact card_union_of_disjoint hdisj
        exact_mod_cast h1
      linarith [hx.1.2.1 _ hW1_ne, hx.1.2.1 _ hW2_ne]
    have hsubA : betweenEdges (A ∩ C.V i) (A ∩ (C.V i)ᶜ) ⊆ cutEdges (C.V i) := by
      intro e he
      simp only [betweenEdges, cutEdges, mem_filter, mem_univ, true_and, mem_inter,
        mem_compl] at he ⊢
      tauto
    have hsubB : betweenEdges (B ∩ C.V i) (B ∩ (C.V i)ᶜ) ⊆ cutEdges (C.V i) := by
      intro e he
      simp only [betweenEdges, cutEdges, mem_filter, mem_univ, true_and, mem_inter,
        mem_compl] at he ⊢
      tauto
    have hdisjAB : Disjoint (betweenEdges (A ∩ C.V i) (A ∩ (C.V i)ᶜ))
        (betweenEdges (B ∩ C.V i) (B ∩ (C.V i)ᶜ)) := by
      have hVdisj : Disjoint A B := hpw_V hA hB hAB
      rw [disjoint_left]
      intro e h1 h2
      simp only [betweenEdges, mem_filter, mem_univ, true_and, mem_inter] at h1 h2
      rcases h1 with ⟨⟨h1a, _⟩, _⟩ | ⟨⟨h1a, _⟩, _⟩
      · rcases h2 with ⟨⟨h2b, _⟩, _⟩ | ⟨_, ⟨h2b, _⟩⟩
        · exact Finset.disjoint_left.mp hVdisj h1a h2b
        · exact Finset.disjoint_left.mp hVdisj h1a h2b
      · rcases h2 with ⟨_, ⟨h2b, _⟩⟩ | ⟨⟨h2b, _⟩, _⟩
        · exact Finset.disjoint_left.mp hVdisj h1a h2b
        · exact Finset.disjoint_left.mp hVdisj h1a h2b
    have hsum_ge : 2 ≤ ∑ e ∈ cutEdges (C.V i), x e := by
      have hgeA := hcross_ge A hA hAi
      have hgeB := hcross_ge B hB hBi
      have hun_sub : betweenEdges (A ∩ C.V i) (A ∩ (C.V i)ᶜ) ∪
          betweenEdges (B ∩ C.V i) (B ∩ (C.V i)ᶜ) ⊆ cutEdges (C.V i) :=
        union_subset hsubA hsubB
      have hle := sum_le_sum_of_subset_of_nonneg hun_sub fun e _ _ => hx.1.1 e
      rw [sum_union hdisjAB] at hle
      linarith
    linarith [hx.2.2.2.1 i]
  let F : Finset (Edge n) := (compsOf X).attach.biUnion fun A => FA A.1 A.2
  have hF_sub : F ⊆ X := by
    intro e he
    rcases mem_biUnion.mp he with ⟨A, _, heA⟩
    exact (hA_tight A.1 A.2).2 e (hFA_sub A.1 A.2 heA) (hFA_pos A.1 A.2 e heA)
  have hpw_FA : ((compsOf X).attach : Set {A // A ∈ compsOf X}).PairwiseDisjoint
      (fun A => FA A.1 A.2) := by
    intro A _ B _ hne
    have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    exact (hpw_E A.2 B.2 hAB).mono (hFA_sub A.1 A.2) (hFA_sub B.1 B.2)
  have hF_ind : GaoIndep C F := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases mem_biUnion.mp he with ⟨A, _, heA⟩
      exact (hFA_ind A.1 A.2).1 e heA
    · intro r
      have haux : ∀ S : Finset {A // A ∈ compsOf X},
          IsForest (S.biUnion fun A => FA A.1 A.2 ∩ inEdges (levelSet C r.1)) ∧
          (S.biUnion fun A => FA A.1 A.2 ∩ inEdges (levelSet C r.1)) ⊆
            inEdges (S.biUnion fun A => A.1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨by simp [isForest_empty], by simp⟩
        | insert A S hAS ih =>
          rw [biUnion_insert, biUnion_insert]
          have hdisj : Disjoint A.1 (S.biUnion fun B => B.1) := by
            rw [disjoint_left]
            intro v hvA hvS
            rcases mem_biUnion.mp hvS with ⟨B, hBS, hvB⟩
            have hne : A.1 ≠ B.1 := fun h => hAS ((Subtype.ext h).symm ▸ hBS)
            exact Finset.disjoint_left.mp (hpw_V A.2 B.2 hne) hvA hvB
          have hA_sub : FA A.1 A.2 ∩ inEdges (levelSet C r.1) ⊆ inEdges A.1 :=
            inter_subset_left.trans (hFA_sub A.1 A.2)
          refine ⟨isForest_union_disjoint ((hFA_ind A.1 A.2).2.1 r) ih.1 hA_sub ih.2 hdisj, ?_⟩
          intro e he
          rcases mem_union.mp he with h1 | h2
          · have hm := (mem_filter.mp (hA_sub h1)).2
            exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ hm.1, mem_union_left _ hm.2⟩
          · have hm := (mem_filter.mp (ih.2 h2)).2
            exact mem_filter.mpr ⟨mem_univ _, mem_union_right _ hm.1, mem_union_right _ hm.2⟩
      have hEq : F ∩ inEdges (levelSet C r.1) =
          (compsOf X).attach.biUnion fun A => FA A.1 A.2 ∩ inEdges (levelSet C r.1) := by
        ext e; simp [F, mem_inter, mem_biUnion]
      rw [hEq]
      exact (haux (compsOf X).attach).1
    · intro i
      by_cases hex : ∃ A : {A // A ∈ compsOf X}, (FA A.1 A.2 ∩ gaoEdges C i).Nonempty
      · rcases hex with ⟨A, hAi⟩
        have hsub : F ∩ gaoEdges C i ⊆ FA A.1 A.2 ∩ gaoEdges C i := by
          intro e he
          rcases mem_inter.mp he with ⟨heF, hei⟩
          rcases mem_biUnion.mp heF with ⟨B, _, heB⟩
          by_cases hBA : B.1 = A.1
          · have hBA' : B = A := Subtype.ext hBA
            subst hBA'; exact mem_inter.mpr ⟨heB, hei⟩
          · exact absurd ⟨e, mem_inter.mpr ⟨heB, hei⟩⟩
              (fun hBi => hno_two A.1 A.2 B.1 B.2 (Ne.symm hBA) i hAi hBi)
        exact (card_le_card hsub).trans ((hFA_ind A.1 A.2).2.2 i)
      · push Not at hex
        have hemp : F ∩ gaoEdges C i = ∅ := by
          ext e
          simp only [F, mem_inter, mem_biUnion, notMem_empty, iff_false, not_and]
          rintro ⟨A, _, heA⟩ hei
          exact notMem_empty e ((hex A) ▸ mem_inter.mpr ⟨heA, hei⟩)
        rw [hemp]; simp
  have hF_card : F.card = (cycleMatroid n).rank X := by
    unfold F
    rw [card_biUnion hpw_FA]
    calc
      ∑ A ∈ (compsOf X).attach, (FA A.1 A.2).card
          = ∑ A ∈ (compsOf X).attach, (A.1.card - 1) := sum_congr rfl fun A _ => hFA_card A.1 A.2
      _ = ∑ A ∈ compsOf X, (A.card - 1) := sum_attach (compsOf X) (fun A => A.card - 1)
      _ = (cycleMatroid n).rank X := hcard_sum
  have hge_rank : (cycleMatroid n).rank X ≤ (gaoMatroid C).rank X := by
    rw [← hF_card]
    exact (gaoMatroid C).card_le_rank hF_ind hF_sub
  omega

private lemma chainPoint_peel_pos {n : ℕ} (hn : 0 < n) (C : Chain n) {x : Edge n → ℝ}
    (hx : IsChainPoint C x) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∃ y ∈ convexHull ℝ (indepVecSet (gaoMatroid C)),
      ∃ x' ∈ convexHull ℝ (indepVecSet (cycleMatroid n)),
        (∑ e : Edge n, y e = (n : ℝ) - 1) ∧
        (eps < 1 → IsSp x') ∧
        (∀ e : Edge n, x e = eps * y e + (1 - eps) * x' e) := by
  classical
  have htight_eq : ∀ X : Finset (Edge n),
      ∑ e ∈ X, x e = ((cycleMatroid n).rank X : ℝ) →
      (gaoMatroid C).rank X = (cycleMatroid n).rank X :=
    fun X hX => chainPoint_tight_rank_eq hn C hx X hX
  have hSp_le : ∀ X : Finset (Edge n), ∑ e ∈ X, x e ≤ ((cycleMatroid n).rank X : ℝ) := by
    intro X
    have hpoly : x ∈ polyP (fun S => ((cycleMatroid n).rank S : ℝ)) := by
      rw [(cycleMatroid n).polyP_eq_convexHull]
      obtain ⟨L, hLpos, hLsum, hLx⟩ := isSp_mem_convexHull_spanningTrees hn hx.1
      have hmem : ∀ p ∈ L, indVec p.2 ∈ convexHull ℝ (indepVecSet (cycleMatroid n)) := fun p hp =>
        subset_convexHull ℝ _ ⟨p.2, (hLpos p hp).2.1, rfl⟩
      have hconv : convexHull ℝ (indepVecSet (cycleMatroid n)) =
          convexHull ℝ (indepVecSet (cycleMatroid n)) := rfl
      have haux : ∀ M : List (ℝ × Finset (Edge n)),
          (∀ p ∈ M, 0 < p.1 ∧ IsSpanningTree p.2) →
          (M.map Prod.fst).sum = 1 →
          (fun e => (M.map fun p => p.1 * indVec p.2 e).sum) ∈
            convexHull ℝ (indepVecSet (cycleMatroid n)) := by
        intro M hMpos hMsum
        refine mem_convexHull_of_exists_fintype (ι := Fin M.length)
          (fun i => (M[i.1]'i.2).1) (fun i => indVec (M[i.1]'i.2).2)
          (fun i => le_of_lt (hMpos _ (List.getElem_mem i.2)).1) ?_
          (fun i => ⟨_, (hMpos _ (List.getElem_mem i.2)).2.1, rfl⟩) ?_
        · rw [← hMsum, ← List.sum_ofFn]
          congr 1; apply List.ext_getElem <;> simp
        · ext e
          rw [Finset.sum_apply, ← List.sum_ofFn]
          congr 1; apply List.ext_getElem <;> simp [Pi.smul_apply, smul_eq_mul]
      have hx_eq : x = fun e => (L.map fun p => p.1 * indVec p.2 e).sum := funext hLx
      rw [hx_eq]
      exact haux L hLpos hLsum
    exact hpoly.2 X
  let Bad : Finset (Finset (Edge n)) :=
    univ.filter fun X => (gaoMatroid C).rank X < (cycleMatroid n).rank X
  let ratio : Finset (Edge n) → ℝ := fun X =>
    (((cycleMatroid n).rank X : ℝ) - ∑ e ∈ X, x e) /
      (((cycleMatroid n).rank X : ℝ) - ((gaoMatroid C).rank X : ℝ))
  have hratio_pos : ∀ X ∈ Bad, 0 < ratio X := by
    intro X hX
    have hlt_r : (gaoMatroid C).rank X < (cycleMatroid n).rank X := (mem_filter.mp hX).2
    have hlt_x : ∑ e ∈ X, x e < ((cycleMatroid n).rank X : ℝ) := by
      refine lt_of_le_of_ne (hSp_le X) fun heq => ?_
      exact ne_of_lt hlt_r (htight_eq X heq)
    have hden : (0 : ℝ) < ((cycleMatroid n).rank X : ℝ) - ((gaoMatroid C).rank X : ℝ) := by
      have : ((gaoMatroid C).rank X : ℝ) < ((cycleMatroid n).rank X : ℝ) := by exact_mod_cast hlt_r
      linarith
    exact div_pos (by linarith) hden
  let eps : ℝ := if h : Bad.Nonempty then min 1 ((Bad.image ratio).min' (h.image _)) else 1
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      have hm := min'_mem (Bad.image ratio) (h.image _)
      rcases mem_image.mp hm with ⟨X, hX, heq⟩
      rw [← heq]; exact hratio_pos X hX
    · exact zero_lt_one
  have heps_le : eps ≤ 1 := by
    dsimp only [eps]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hpart_cond : ∀ X : Finset (Edge n),
      ∑ e ∈ X, x e ≤
        eps * ((gaoMatroid C).rank X : ℝ) + (1 - eps) * ((cycleMatroid n).rank X : ℝ) := by
    intro X
    have hle_r : (gaoMatroid C).rank X ≤ (cycleMatroid n).rank X := by
      obtain ⟨I, hIX, hIg, hIcard⟩ := (gaoMatroid C).exists_indep_card_eq_rank X
      rw [← hIcard]; exact (cycleMatroid n).card_le_rank (gaoIndep_isForest C hIg) hIX
    by_cases hX : X ∈ Bad
    · have hne : Bad.Nonempty := ⟨X, hX⟩
      have heps_le_r : eps ≤ ratio X := by
        dsimp only [eps]
        simp only [hne, dite_true]
        exact (min_le_right _ _).trans (min'_le _ _ (mem_image_of_mem _ hX))
      have hlt_r : (gaoMatroid C).rank X < (cycleMatroid n).rank X := (mem_filter.mp hX).2
      have hden : (0 : ℝ) < ((cycleMatroid n).rank X : ℝ) - ((gaoMatroid C).rank X : ℝ) := by
        have : ((gaoMatroid C).rank X : ℝ) < ((cycleMatroid n).rank X : ℝ) := by
          exact_mod_cast hlt_r
        linarith
      have hmul := (le_div_iff₀ hden).mp heps_le_r
      linarith
    · have heq_r : (gaoMatroid C).rank X = (cycleMatroid n).rank X := by
        have hnot : ¬ (gaoMatroid C).rank X < (cycleMatroid n).rank X := fun h =>
          hX (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      rw [heq_r]
      linarith [hSp_le X]
  obtain ⟨y, hy, x', hx', hw⟩ := matroid_partition_fractional (gaoMatroid C) (cycleMatroid n)
    (le_of_lt heps_pos) (by linarith) hx.1.1 hpart_cond
  have hy_le : ∑ e : Edge n, y e ≤ (n : ℝ) - 1 := by
    have hyP : y ∈ polyP (fun S => ((gaoMatroid C).rank S : ℝ)) := by
      rwa [(gaoMatroid C).polyP_eq_convexHull]
    have hle := hyP.2 univ
    obtain ⟨I, _, hIg, hIcard⟩ := (gaoMatroid C).exists_indep_card_eq_rank univ
    have hIf : IsForest I := gaoIndep_isForest C hIg
    have hIc := forest_card_inEdges_le hIf (U := univ) ⟨⟨0, hn⟩, mem_univ _⟩
    rw [inEdges_univ, inter_univ, card_univ, Fintype.card_fin] at hIc
    have hrc : ((gaoMatroid C).rank univ : ℝ) ≤ (n : ℝ) - 1 := by
      have : (I.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hIc
      rw [Nat.cast_sub hn, Nat.cast_one] at this
      rwa [← hIcard]
    exact hle.trans hrc
  have hx'_poly : x' ∈ polyP (fun S => ((cycleMatroid n).rank S : ℝ)) := by
    rwa [(cycleMatroid n).polyP_eq_convexHull]
  have hx'_in : ∀ U : Finset (Fin n), U.Nonempty → ∑ e ∈ inEdges U, x' e ≤ (U.card : ℝ) - 1 := by
    intro U hU
    have hle := hx'_poly.2 (inEdges U)
    obtain ⟨I, hIsub, hIf, hIcard⟩ := (cycleMatroid n).exists_indep_card_eq_rank (inEdges U)
    have hIc := forest_card_inEdges_le hIf hU
    rw [inter_eq_left.mpr hIsub] at hIc
    have hUpos : 1 ≤ U.card := card_pos.mpr hU
    have hrc : ((cycleMatroid n).rank (inEdges U) : ℝ) ≤ (U.card : ℝ) - 1 := by
      have : (I.card : ℝ) ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hIc
      rw [Nat.cast_sub hUpos, Nat.cast_one] at this
      rwa [← hIcard]
    exact hle.trans hrc
  have hx'_le : ∑ e : Edge n, x' e ≤ (n : ℝ) - 1 := by
    have := hx'_in univ ⟨⟨0, hn⟩, mem_univ _⟩
    rwa [inEdges_univ, card_univ, Fintype.card_fin] at this
  have hcomb : ∀ e : Edge n, x e = eps * y e + (1 - eps) * x' e := fun e => by
    have := congrFun hw e
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have hsum_comb : (n : ℝ) - 1 = eps * (∑ e : Edge n, y e) + (1 - eps) * (∑ e : Edge n, x' e) := by
    rw [← hx.1.2.2]
    simp_rw [hcomb, sum_add_distrib, ← mul_sum]
  have hysum : ∑ e : Edge n, y e = (n : ℝ) - 1 := by
    have h1 := mul_le_mul_of_nonneg_left hx'_le (by linarith : 0 ≤ 1 - eps)
    have h2 : eps * (∑ e : Edge n, y e) ≥ eps * ((n : ℝ) - 1) := by linarith
    have h3 : (n : ℝ) - 1 ≤ ∑ e : Edge n, y e := le_of_mul_le_mul_left h2 heps_pos
    linarith
  refine ⟨eps, heps_pos, heps_le, y, hy, x', hx', hysum, fun hlt => ?_, hcomb⟩
  have hx'sum : ∑ e : Edge n, x' e = (n : ℝ) - 1 := by
    have h1 : (1 - eps) * (∑ e : Edge n, x' e) = (1 - eps) * ((n : ℝ) - 1) := by
      rw [hysum] at hsum_comb; linarith
    exact mul_left_cancel₀ (by linarith : (1 - eps : ℝ) ≠ 0) h1
  exact ⟨hx'_poly.1, hx'_in, hx'sum⟩

private lemma chainPoint_peel_layer {n : ℕ} (hn : 0 < n) (C : Chain n) {x : Edge n → ℝ}
    (hx : IsChainPoint C x) :
    let vals : Finset ℝ := univ.image fun i : Fin (C.k + 1) => ∑ e ∈ cutEdges (C.V i), x e
    let lam : ℝ := 2 - vals.max' (univ_nonempty.image _)
    0 < lam ∧ lam ≤ 1 ∧
      ∃ y ∈ convexHull ℝ (indepVecSet (gaoMatroid C)),
        (∑ e : Edge n, y e = (n : ℝ) - 1) ∧
        (lam = 1 → x = y) ∧
        (lam < 1 → ∃ x', IsSp x' ∧ ∀ e, x e = lam * y e + (1 - lam) * x' e) := by
  classical
  let vals : Finset ℝ := univ.image fun i : Fin (C.k + 1) => ∑ e ∈ cutEdges (C.V i), x e
  have hvals_ne : vals.Nonempty := univ_nonempty.image _
  let vmax : ℝ := vals.max' hvals_ne
  let lam : ℝ := 2 - vmax
  have hvmax_ge : 1 ≤ vmax := by
    rw [← hx.2.1]
    exact le_max' vals _ (mem_image_of_mem _ (mem_univ 0))
  have hvmax_lt : vmax < 2 := by
    rcases mem_image.mp (max'_mem vals hvals_ne) with ⟨i, _, hi⟩
    dsimp only [vmax]
    rw [← hi]; exact hx.2.2.2.1 i
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_le : lam ≤ 1 := by dsimp only [lam]; linarith
  let SpC : Set (Edge n → ℝ) :=
    {y | y ∈ convexHull ℝ (indepVecSet (gaoMatroid C)) ∧ ∑ e : Edge n, y e = (n : ℝ) - 1}
  have hSpC_fin : (indepVecSet (gaoMatroid C)).Finite := by
    refine Set.Finite.subset ((Set.toFinite (Set.univ : Set (Finset (Edge n)))).image indVec) ?_
    rintro v ⟨I, _, rfl⟩; exact ⟨I, Set.mem_univ _, rfl⟩
  have hSpC_comp : IsCompact SpC := by
    have hcl : IsClosed {y : Edge n → ℝ | ∑ e : Edge n, y e = (n : ℝ) - 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact (hSpC_fin.isCompact_convexHull ℝ).inter_right hcl
  have hSpC_conv : Convex ℝ SpC := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hy1.1 hy2.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hy1.2, hy2.2]
    nlinarith
  have hSpC_inSp : ∀ y ∈ SpC, IsSp y := by
    intro y hy
    have hyP : y ∈ polyP (fun S => ((gaoMatroid C).rank S : ℝ)) := by
      rw [(gaoMatroid C).polyP_eq_convexHull]; exact hy.1
    refine ⟨hyP.1, fun U hU => ?_, hy.2⟩
    have hle := hyP.2 (inEdges U)
    obtain ⟨I, hIsub, hIg, hIcard⟩ := (gaoMatroid C).exists_indep_card_eq_rank (inEdges U)
    have hIc := forest_card_inEdges_le (gaoIndep_isForest C hIg) hU
    rw [inter_eq_left.mpr hIsub] at hIc
    have hUpos : 1 ≤ U.card := card_pos.mpr hU
    have hrc : ((gaoMatroid C).rank (inEdges U) : ℝ) ≤ (U.card : ℝ) - 1 := by
      have : (I.card : ℝ) ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hIc
      rw [Nat.cast_sub hUpos, Nat.cast_one] at this
      rwa [← hIcard]
    exact hle.trans hrc
  obtain ⟨_, _, _, y0, hy0, _, _, hy0sum, _, _⟩ := chainPoint_peel_pos hn C hx
  let Feas : Set (ℝ × (Edge n → ℝ)) :=
    {p | p.1 ∈ Set.Icc 0 lam ∧ p.2 ∈ SpC ∧
      (∀ e : Edge n, 0 ≤ x e - p.1 * p.2 e) ∧
      (∀ U : Finset (Fin n), U.Nonempty →
        ∑ e ∈ inEdges U, (x e - p.1 * p.2 e) ≤ (1 - p.1) * ((U.card : ℝ) - 1))}
  have hFeas_cl : IsClosed Feas := by
    have h1 : IsClosed {p : ℝ × (Edge n → ℝ) | p.1 ∈ Set.Icc 0 lam} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × (Edge n → ℝ) | p.2 ∈ SpC} :=
      hSpC_comp.isClosed.preimage continuous_snd
    have h3 : IsClosed {p : ℝ × (Edge n → ℝ) | ∀ e : Edge n, 0 ≤ x e - p.1 * p.2 e} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {p : ℝ × (Edge n → ℝ) | ∀ U : Finset (Fin n), U.Nonempty →
        ∑ e ∈ inEdges U, (x e - p.1 * p.2 e) ≤ (1 - p.1) * ((U.card : ℝ) - 1)} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun U => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  have hFeas_comp : IsCompact Feas := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := lam)).prod hSpC_comp).of_isClosed_subset hFeas_cl ?_
    rintro p ⟨hp1, hp2, _, _⟩
    exact ⟨hp1, hp2⟩
  have hFeas_ne : Feas.Nonempty := by
    refine ⟨(0, y0), ⟨le_rfl, le_of_lt hlam_pos⟩, ⟨hy0, hy0sum⟩, fun e => by simpa using hx.1.1 e,
      fun U hU => by simpa using hx.1.2.1 U hU⟩
  obtain ⟨⟨emax, ymax⟩, hmax_mem, hmax_isMax⟩ :=
    hFeas_comp.exists_isMaxOn hFeas_ne continuous_fst.continuousOn
  have hemax_eq : emax = lam := by
    by_contra hne
    have hlt : emax < lam := lt_of_le_of_ne hmax_mem.1.2 hne
    have hlt1 : emax < 1 := lt_of_lt_of_le hlt hlam_le
    have h1me : 0 < 1 - emax := by linarith
    let x' : Edge n → ℝ := fun e => (x e - emax * ymax e) / (1 - emax)
    have hcomb1 : ∀ e, x e = emax * ymax e + (1 - emax) * x' e := fun e => by
      dsimp only [x']; field_simp; ring
    have hx'_sp : IsSp x' := by
      refine ⟨fun e => div_nonneg (hmax_mem.2.2.1 e) (le_of_lt h1me), fun U hU => ?_, ?_⟩
      · dsimp only [x']
        rw [← sum_div, div_le_iff₀ h1me]
        have := hmax_mem.2.2.2 U hU
        linarith
      · dsimp only [x']
        rw [← sum_div, sum_sub_distrib, ← mul_sum, hx.1.2.2, hmax_mem.2.1.2]
        field_simp
    have hx'_cp : IsChainPoint C x' := by
      have hlem2 := (chainPoint_peel_lemma2 hn C hmax_mem.1.1 hlt1 hx hmax_mem.2.1.1
        hmax_mem.2.1.2 hx'_sp hcomb1).2.2
      refine hlem2 fun i => ?_
      have hle_v : ∑ e ∈ cutEdges (C.V i), x e ≤ vmax :=
        le_max' vals _ (mem_image_of_mem _ (mem_univ i))
      dsimp only [lam] at hlt
      linarith
    obtain ⟨eps', heps'0, heps'1, y', hy', x'', hx'', hy'sum, hx''_sp, hcomb'⟩ :=
      chainPoint_peel_pos hn C hx'_cp
    let t : ℝ := min eps' ((lam - emax) / (1 - emax))
    have ht_pos : 0 < t := lt_min heps'0 (div_pos (by linarith) h1me)
    have ht_le_e : t ≤ eps' := min_le_left _ _
    have ht_le_l : t ≤ (lam - emax) / (1 - emax) := min_le_right _ _
    have ht_le1 : t ≤ 1 := ht_le_e.trans heps'1
    let enew : ℝ := emax + (1 - emax) * t
    have henew_gt : emax < enew := by dsimp only [enew]; nlinarith
    have henew_pos : 0 < enew := lt_of_le_of_lt hmax_mem.1.1 henew_gt
    have henew_le : enew ≤ lam := by
      have := (le_div_iff₀ h1me).mp ht_le_l
      dsimp only [enew]; linarith
    let ynew : Edge n → ℝ := (emax / enew) • ymax + (((1 - emax) * t) / enew) • y'
    have hynew_SpC : ynew ∈ SpC := by
      refine hSpC_conv hmax_mem.2.1 ⟨hy', hy'sum⟩
        (div_nonneg hmax_mem.1.1 (le_of_lt henew_pos))
        (div_nonneg (mul_nonneg (le_of_lt h1me) (le_of_lt ht_pos)) (le_of_lt henew_pos)) ?_
      rw [← add_div, div_self (ne_of_gt henew_pos)]
    have hsub_eq : ∀ e : Edge n, x e - enew * ynew e =
        (1 - emax) * ((eps' - t) * y' e + (1 - eps') * x'' e) := by
      intro e
      have h1 : enew * ynew e = emax * ymax e + (1 - emax) * t * y' e := by
        dsimp only [ynew]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hne0 : enew ≠ 0 := ne_of_gt henew_pos
        field_simp
      rw [h1, hcomb1 e, hcomb' e]
      ring
    have hx''_poly : x'' ∈ polyP (fun S => ((cycleMatroid n).rank S : ℝ)) := by
      rwa [(cycleMatroid n).polyP_eq_convexHull]
    have hx''_in : ∀ U : Finset (Fin n), U.Nonempty →
        ∑ e ∈ inEdges U, x'' e ≤ (U.card : ℝ) - 1 := by
      intro U hU
      have hle := hx''_poly.2 (inEdges U)
      obtain ⟨I, hIsub, hIf, hIcard⟩ := (cycleMatroid n).exists_indep_card_eq_rank (inEdges U)
      have hIc := forest_card_inEdges_le hIf hU
      rw [inter_eq_left.mpr hIsub] at hIc
      have hUpos : 1 ≤ U.card := card_pos.mpr hU
      have hrc : ((cycleMatroid n).rank (inEdges U) : ℝ) ≤ (U.card : ℝ) - 1 := by
        have : (I.card : ℝ) ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hIc
        rw [Nat.cast_sub hUpos, Nat.cast_one] at this
        rwa [← hIcard]
      exact hle.trans hrc
    have hy'_sp : IsSp y' := hSpC_inSp y' ⟨hy', hy'sum⟩
    have hnew_mem : (enew, ynew) ∈ Feas := by
      refine ⟨⟨le_of_lt henew_pos, henew_le⟩, hynew_SpC, fun e => ?_, fun U hU => ?_⟩
      · rw [hsub_eq e]
        exact mul_nonneg (le_of_lt h1me)
          (add_nonneg (mul_nonneg (by linarith) (hy'_sp.1 e))
            (mul_nonneg (by linarith) (hx''_poly.1 e)))
      · simp_rw [hsub_eq, ← mul_sum, sum_add_distrib, ← mul_sum]
        have h1 := hy'_sp.2.1 U hU
        have h2 := hx''_in U hU
        have h3 : (eps' - t) * (∑ e ∈ inEdges U, y' e) +
            (1 - eps') * (∑ e ∈ inEdges U, x'' e) ≤ (1 - t) * ((U.card : ℝ) - 1) := by
          have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ eps' - t)
          have hb := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - eps')
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt h1me)
        dsimp only [enew]
        linarith
    have hle_max : enew ≤ emax := hmax_isMax hnew_mem
    linarith
  refine ⟨hlam_pos, hlam_le, ymax, hmax_mem.2.1.1, hmax_mem.2.1.2,
    fun hlam1 => ?_, fun hlamlt => ?_⟩
  · ext e
    have hge_all : ∀ f : Edge n, 0 ≤ x f - ymax f := fun f => by
      have h1 : 0 ≤ x f - emax * ymax f := hmax_mem.2.2.1 f
      rw [hemax_eq] at h1
      change 0 ≤ x f - lam * ymax f at h1
      rw [show lam = 1 from hlam1, one_mul] at h1
      exact h1
    have hge : 0 ≤ x e - ymax e := hge_all e
    have hsum0 : ∑ f : Edge n, (x f - ymax f) = 0 := by
      rw [sum_sub_distrib, hx.1.2.2, hmax_mem.2.1.2, sub_self]
    have hzero : x e - ymax e = 0 := by
      by_contra hne
      have hpos : 0 < x e - ymax e := lt_of_le_of_ne hge (Ne.symm hne)
      have hrest : 0 ≤ ∑ f ∈ univ.erase e, (x f - ymax f) := sum_nonneg fun f _ => hge_all f
      have hsplit := add_sum_erase univ (fun f => x f - ymax f) (mem_univ e)
      linarith
    linarith
  · have h1ml : 0 < 1 - lam := by linarith
    refine ⟨fun e => (x e - lam * ymax e) / (1 - lam), ⟨?_, ?_, ?_⟩, fun e => ?_⟩
    · intro e
      have := hmax_mem.2.2.1 e
      rw [hemax_eq] at this
      exact div_nonneg this (le_of_lt h1ml)
    · intro U hU
      rw [← sum_div, div_le_iff₀ h1ml]
      have := hmax_mem.2.2.2 U hU
      rw [hemax_eq] at this
      linarith
    · rw [← sum_div, sum_sub_distrib, ← mul_sum, hx.1.2.2, hmax_mem.2.1.2]
      field_simp
    · field_simp; ring

private lemma layered_gao_decomposition {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ, ∀ (C : Chain n) (x : Edge n → ℝ),
      IsChainPoint C x →
      (univ.image fun i : Fin (C.k + 1) => ∑ e ∈ cutEdges (C.V i), x e).card ≤ m →
      ∃ L : List (ℝ × Finset (Edge n)),
        (∀ p ∈ L, 0 < p.1 ∧ IsSpanningTree p.2) ∧
        (L.map Prod.fst).sum = 1 ∧
        (∀ e : Edge n, x e = (L.map fun p => p.1 * indVec p.2 e).sum) ∧
        (∀ i : Fin (C.k + 1),
          ∃ r ≤ L.length, ((L.take r).map Prod.fst).sum = 2 - ∑ e ∈ cutEdges (C.V i), x e) ∧
        (∀ j : ℕ, ∀ hj : j < L.length, ∀ i : Fin (C.k + 1),
          ((L.take (j + 1)).map Prod.fst).sum ≤ 2 - ∑ e ∈ cutEdges (C.V i), x e →
          ((L[j]'hj).2 ∩ cutEdges (C.V i)).card = 1) ∧
        (∀ j : ℕ, ∀ hj : j < L.length, ∀ i₁ i₂ : Fin (C.k + 1), i₁ ≠ i₂ →
          ((L.take (j + 1)).map Prod.fst).sum ≤ 2 - ∑ e ∈ cutEdges (C.V i₁), x e →
          ((L.take (j + 1)).map Prod.fst).sum ≤ 2 - ∑ e ∈ cutEdges (C.V i₂), x e →
          Disjoint ((L[j]'hj).2 ∩ cutEdges (C.V i₁)) ((L[j]'hj).2 ∩ cutEdges (C.V i₂))) := by
  classical
  intro m
  induction m with
  | zero =>
    intro C x _ hcard
    have hpos : 0 < (univ.image fun i : Fin (C.k + 1) => ∑ e ∈ cutEdges (C.V i), x e).card :=
      card_pos.mpr (univ_nonempty.image _)
    omega
  | succ m ih =>
    intro C x hx hcard
    let vals : Finset ℝ := univ.image fun i : Fin (C.k + 1) => ∑ e ∈ cutEdges (C.V i), x e
    let vmax : ℝ := vals.max' (univ_nonempty.image _)
    let lam : ℝ := 2 - vmax
    obtain ⟨hlam_pos, hlam_le, y, hy, hysum, hlam1, hlamlt⟩ := chainPoint_peel_layer hn C hx
    obtain ⟨L1, hL1pos, hL1sum, hL1y⟩ := convexHull_gaoIndep_eq_gaoTrees hn C hy hysum
    by_cases h1 : lam = 1
    · have hxy : x = y := hlam1 h1
      have hvmax1 : vmax = 1 := by dsimp only [lam] at h1; linarith
      have hcut1 : ∀ i : Fin (C.k + 1), ∑ e ∈ cutEdges (C.V i), x e = 1 := by
        intro i
        have hle : ∑ e ∈ cutEdges (C.V i), x e ≤ 1 := by
          rw [← hvmax1]; exact le_max' vals _ (mem_image_of_mem _ (mem_univ i))
        have hge : 1 ≤ ∑ e ∈ cutEdges (C.V i), x e := by
          have h1' : ∑ e ∈ cutEdges (C.V i), y e = 1 := by
            have := (chainPoint_peel_lemma2 hn C (le_of_lt (show (0 : ℝ) < 1 / 2 by norm_num))
              (show (1 / 2 : ℝ) < 1 by norm_num) hx hy hysum hx.1
              (fun e => by rw [hxy]; ring)).1 i
            have hsum_L : ∑ e ∈ cutEdges (C.V i), y e =
                (L1.map fun p => p.1 * ∑ e ∈ cutEdges (C.V i), indVec p.2 e).sum := by
              simp_rw [hL1y]
              clear hL1y hL1pos hL1sum hxy hle this
              induction L1 with
              | nil => simp
              | cons a tl ih' =>
                simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih', mul_sum]
            rw [hsum_L]
            have hmap : L1.map (fun p => p.1 * ∑ e ∈ cutEdges (C.V i), indVec p.2 e) =
                L1.map Prod.fst := by
              refine List.map_congr_left fun p hp => ?_
              have hc := (isGaoTree_props hn C (hL1pos p hp).2).2.1 i
              have hi : ∑ e ∈ cutEdges (C.V i), indVec p.2 e =
                  ((p.2 ∩ cutEdges (C.V i)).card : ℝ) := by
                unfold indVec; rw [sum_boole]; norm_cast; rw [filter_mem_eq_inter, inter_comm]
              rw [hi, hc, Nat.cast_one, mul_one]
            rw [hmap, hL1sum]
          rw [hxy, h1']
        linarith
      refine ⟨L1, fun p hp => ⟨(hL1pos p hp).1, (isGaoTree_props hn C (hL1pos p hp).2).1⟩,
        hL1sum, fun e => hxy.symm ▸ hL1y e, fun i => ⟨L1.length, le_rfl, ?_⟩,
        fun j hj i _ => (isGaoTree_props hn C (hL1pos _ (List.getElem_mem hj)).2).2.1 i,
        fun j hj i1 i2 hne _ _ =>
          (isGaoTree_props hn C (hL1pos _ (List.getElem_mem hj)).2).2.2 i1 i2 hne⟩
      rw [List.take_length, hL1sum, hcut1 i]; norm_num
    · have hlt1 : lam < 1 := lt_of_le_of_ne hlam_le h1
      obtain ⟨x', hx'_sp, hcomb⟩ := hlamlt hlt1
      have hlem2 := chainPoint_peel_lemma2 hn C (le_of_lt hlam_pos) hlt1 hx hy hysum hx'_sp hcomb
      let P : Fin (C.k + 1) → Prop := fun i => ∑ e ∈ cutEdges (C.V i), x e < 2 - lam
      obtain ⟨h0, hlast, hx'_cp⟩ := hlem2.2.1 P (fun _ => Iff.rfl)
      let C' := subchain C P h0 hlast
      obtain ⟨emb, hembV, _, _, hembP⟩ := subchain_emb_props C P h0 hlast
      have hcard' : (univ.image fun i : Fin (C'.k + 1) =>
          ∑ e ∈ cutEdges (C'.V i), x' e).card ≤ m := by
        let vals' := univ.image fun i : Fin (C'.k + 1) => ∑ e ∈ cutEdges (C'.V i), x' e
        let f : ℝ → ℝ := fun v => lam + (1 - lam) * v
        have hfinj : Function.Injective f := by
          intro a b hab
          dsimp only [f] at hab
          have hne : (1 - lam : ℝ) ≠ 0 := by linarith
          apply mul_left_cancel₀ hne
          linarith
        have hsub : vals'.image f ⊆ vals.erase vmax := by
          intro w hw
          rcases mem_image.mp hw with ⟨v, hv, rfl⟩
          rcases mem_image.mp hv with ⟨i, _, rfl⟩
          have hcut_eq : f (∑ e ∈ cutEdges (C'.V i), x' e) = ∑ e ∈ cutEdges (C.V (emb i)), x e := by
            rw [hembV i]
            have hcuti : ∑ e ∈ cutEdges (C.V (emb i)), x' e =
                ((∑ e ∈ cutEdges (C.V (emb i)), x e) - lam) / (1 - lam) := hlem2.1 (emb i)
            rw [hcuti]
            dsimp only [f]
            have hne : (1 - lam : ℝ) ≠ 0 := by linarith
            field_simp
            ring
          rw [hcut_eq]
          have hlt_v : ∑ e ∈ cutEdges (C.V (emb i)), x e < vmax := by
            have hPi : P (emb i) := (hembP (emb i)).mpr ⟨i, rfl⟩
            dsimp only [P, lam] at hPi
            linarith
          exact mem_erase.mpr ⟨ne_of_lt hlt_v, mem_image_of_mem _ (mem_univ (emb i))⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ hfinj, card_erase_of_mem (max'_mem vals _)] at hle
        change vals'.card ≤ m
        have hvc : vals.card ≤ m + 1 := hcard
        omega
      obtain ⟨L2, hL2pos, hL2sum, hL2x', hL2pref, hL2card, hL2disj⟩ := ih C' x' hx'_cp hcard'
      let L1s := L1.map fun p => (lam * p.1, p.2)
      let L2s := L2.map fun p => ((1 - lam) * p.1, p.2)
      let L := L1s ++ L2s
      have hscale_sum : ∀ (M : List (ℝ × Finset (Edge n))) (a : ℝ),
          ((M.map fun p => (a * p.1, p.2)).map Prod.fst).sum = a * (M.map Prod.fst).sum := by
        intro M a
        induction M with
        | nil => simp
        | cons p tl ih' =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih', mul_add]
      have hscale_eval : ∀ (M : List (ℝ × Finset (Edge n))) (a : ℝ) (e : Edge n),
          ((M.map fun p => (a * p.1, p.2)).map fun p => p.1 * indVec p.2 e).sum =
            a * (M.map fun p => p.1 * indVec p.2 e).sum := by
        intro M a e
        induction M with
        | nil => simp
        | cons p tl ih' =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih', mul_add, mul_assoc]
      have hL1s_sum : (L1s.map Prod.fst).sum = lam := by
        rw [hscale_sum, hL1sum, mul_one]
      have hL2s_sum : (L2s.map Prod.fst).sum = 1 - lam := by
        rw [hscale_sum, hL2sum, mul_one]
      have htake_ge : ∀ r : ℕ, L1s.length ≤ r →
          ((L.take r).map Prod.fst).sum =
            lam + (1 - lam) * ((L2.take (r - L1s.length)).map Prod.fst).sum := by
        intro r hr
        have h1 : L.take r = L1s ++ L2s.take (r - L1s.length) := by
          dsimp only [L]
          rw [List.take_append, List.take_of_length_le hr]
        rw [h1, List.map_append, List.sum_append, hL1s_sum]
        congr 1
        dsimp only [L2s]
        rw [← List.map_take, hscale_sum]
      refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1p | h2p
        · rcases List.mem_map.mp h1p with ⟨q, hq, rfl⟩
          exact ⟨mul_pos hlam_pos (hL1pos q hq).1, (isGaoTree_props hn C (hL1pos q hq).2).1⟩
        · rcases List.mem_map.mp h2p with ⟨q, hq, rfl⟩
          exact ⟨mul_pos (by linarith) (hL2pos q hq).1, (hL2pos q hq).2⟩
      · simp only [L, List.map_append, List.sum_append, hL1s_sum, hL2s_sum]; ring
      · intro e
        simp only [L, List.map_append, List.sum_append, L1s, L2s, hscale_eval, ← hL1y e, ← hL2x' e]
        exact hcomb e
      · intro i
        by_cases hPi : P i
        · obtain ⟨i', hi'⟩ := (hembP i).mp hPi
          obtain ⟨r2, hr2le, hr2sum⟩ := hL2pref i'
          refine ⟨L1s.length + r2, by simp [L, L1s, L2s]; omega, ?_⟩
          have hcuti : ∑ e ∈ cutEdges (C.V i), x' e =
              ((∑ e ∈ cutEdges (C.V i), x e) - lam) / (1 - lam) := hlem2.1 i
          rw [htake_ge _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hr2sum, hembV i', hi',
            hcuti]
          have hne : (1 - lam : ℝ) ≠ 0 := by linarith
          field_simp
          ring
        · have hv_eq : ∑ e ∈ cutEdges (C.V i), x e = 2 - lam := by
            have hle : ∑ e ∈ cutEdges (C.V i), x e ≤ vmax :=
              le_max' vals _ (mem_image_of_mem _ (mem_univ i))
            dsimp only [P, lam] at hPi ⊢
            linarith
          refine ⟨L1s.length, by simp [L], ?_⟩
          rw [htake_ge _ le_rfl, Nat.sub_self, List.take_zero, List.map_nil, List.sum_nil,
            mul_zero, add_zero, hv_eq]
          ring
      · intro j hj i hQ
        by_cases hj1 : j < L1s.length
        · have heq : L[j]'hj = L1s[j]'hj1 := List.getElem_append_left hj1
          rw [heq]
          have hj1' : j < L1.length := by simpa [L1s] using hj1
          have hget : (L1s[j]'hj1).2 = (L1[j]'hj1').2 := by simp [L1s]
          rw [hget]
          exact (isGaoTree_props hn C (hL1pos _ (List.getElem_mem hj1')).2).2.1 i
        · have hjge : L1s.length ≤ j := not_lt.mp hj1
          have hj2 : j - L1s.length < L2.length := by
            simp only [L, L1s, L2s, List.length_append, List.length_map] at hj hj1 ⊢; omega
          have hQ' := htake_ge (j + 1) (by omega)
          have hsub_eq : j + 1 - L1s.length = (j - L1s.length) + 1 := by omega
          rw [hsub_eq] at hQ'
          have hpos_take : 0 < ((L2.take ((j - L1s.length) + 1)).map Prod.fst).sum := by
            have hmem0 : L2[0]'(by omega) ∈ L2.take ((j - L1s.length) + 1) := by
              have h0 : 0 < (L2.take ((j - L1s.length) + 1)).length := by simp; omega
              have hget0 : (L2.take ((j - L1s.length) + 1))[0]'h0 = L2[0]'(by omega) :=
                List.getElem_take
              rw [← hget0]
              exact List.getElem_mem h0
            have hnon : ∀ q ∈ L2.take ((j - L1s.length) + 1), 0 ≤ q.1 := fun q hq =>
              le_of_lt (hL2pos q (List.mem_of_mem_take hq)).1
            have hpos0 : 0 < (L2[0]'(by omega)).1 := (hL2pos _ (List.getElem_mem _)).1
            have haux : ∀ M : List (ℝ × Finset (Edge n)), (∀ q ∈ M, 0 ≤ q.1) →
                (∃ q ∈ M, 0 < q.1) → 0 < (M.map Prod.fst).sum := by
              intro M
              induction M with
              | nil => rintro _ ⟨q, hq, _⟩; simp at hq
              | cons a tl ih' =>
                intro hnn ⟨q, hq, hqp⟩
                simp only [List.map_cons, List.sum_cons]
                have htl0 : 0 ≤ (tl.map Prod.fst).sum := List.sum_nonneg fun r hr => by
                  rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
                  exact hnn b (List.mem_cons_of_mem a hb)
                rcases List.mem_cons.mp hq with rfl | hqtl
                · linarith
                · linarith [hnn a List.mem_cons_self,
                    ih' (fun b hb => hnn b (List.mem_cons_of_mem a hb)) ⟨q, hqtl, hqp⟩]
            exact haux _ hnon ⟨_, hmem0, hpos0⟩
          have hPi : P i := by
            dsimp only [P]
            have h1ml : 0 < 1 - lam := by linarith
            nlinarith
          obtain ⟨i', hi'⟩ := (hembP i).mp hPi
          have hQ2 : ((L2.take ((j - L1s.length) + 1)).map Prod.fst).sum ≤
              2 - ∑ e ∈ cutEdges (C'.V i'), x' e := by
            rw [hembV i', hi', hlem2.1 i]
            have h1ml : 0 < 1 - lam := by linarith
            rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ h1ml]
            linarith
          have heq : L[j]'hj = L2s[j - L1s.length]'(by simpa [L2s] using hj2) :=
            List.getElem_append_right hjge
          rw [heq]
          have hget : (L2s[j - L1s.length]'(by simpa [L2s] using hj2)).2 =
              (L2[j - L1s.length]'hj2).2 := by
            simp [L2s]
          rw [hget, ← hi', ← hembV i']
          exact hL2card (j - L1s.length) hj2 i' hQ2
      · intro j hj i1 i2 hne hQ1 hQ2
        by_cases hj1 : j < L1s.length
        · have heq : L[j]'hj = L1s[j]'hj1 := List.getElem_append_left hj1
          rw [heq]
          have hj1' : j < L1.length := by simpa [L1s] using hj1
          have hget : (L1s[j]'hj1).2 = (L1[j]'hj1').2 := by simp [L1s]
          rw [hget]
          exact (isGaoTree_props hn C (hL1pos _ (List.getElem_mem hj1')).2).2.2 i1 i2 hne
        · have hjge : L1s.length ≤ j := not_lt.mp hj1
          have hj2 : j - L1s.length < L2.length := by
            simp only [L, L1s, L2s, List.length_append, List.length_map] at hj hj1 ⊢; omega
          have hQ' := htake_ge (j + 1) (by omega)
          have hsub_eq : j + 1 - L1s.length = (j - L1s.length) + 1 := by omega
          rw [hsub_eq] at hQ'
          have hpos_take : 0 < ((L2.take ((j - L1s.length) + 1)).map Prod.fst).sum := by
            have hmem0 : L2[0]'(by omega) ∈ L2.take ((j - L1s.length) + 1) := by
              have h0 : 0 < (L2.take ((j - L1s.length) + 1)).length := by simp; omega
              have hget0 : (L2.take ((j - L1s.length) + 1))[0]'h0 = L2[0]'(by omega) :=
                List.getElem_take
              rw [← hget0]
              exact List.getElem_mem h0
            have hnon : ∀ q ∈ L2.take ((j - L1s.length) + 1), 0 ≤ q.1 := fun q hq =>
              le_of_lt (hL2pos q (List.mem_of_mem_take hq)).1
            have hpos0 : 0 < (L2[0]'(by omega)).1 := (hL2pos _ (List.getElem_mem _)).1
            have haux : ∀ M : List (ℝ × Finset (Edge n)), (∀ q ∈ M, 0 ≤ q.1) →
                (∃ q ∈ M, 0 < q.1) → 0 < (M.map Prod.fst).sum := by
              intro M
              induction M with
              | nil => rintro _ ⟨q, hq, _⟩; simp at hq
              | cons a tl ih' =>
                intro hnn ⟨q, hq, hqp⟩
                simp only [List.map_cons, List.sum_cons]
                have htl0 : 0 ≤ (tl.map Prod.fst).sum := List.sum_nonneg fun r hr => by
                  rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
                  exact hnn b (List.mem_cons_of_mem a hb)
                rcases List.mem_cons.mp hq with rfl | hqtl
                · linarith
                · linarith [hnn a List.mem_cons_self,
                    ih' (fun b hb => hnn b (List.mem_cons_of_mem a hb)) ⟨q, hqtl, hqp⟩]
            exact haux _ hnon ⟨_, hmem0, hpos0⟩
          have h1ml : 0 < 1 - lam := by linarith
          have hPi1 : P i1 := by dsimp only [P]; nlinarith
          have hPi2 : P i2 := by dsimp only [P]; nlinarith
          obtain ⟨i1', hi1'⟩ := (hembP i1).mp hPi1
          obtain ⟨i2', hi2'⟩ := (hembP i2).mp hPi2
          have hne' : i1' ≠ i2' := fun h => hne (hi1'.symm.trans (congrArg emb h |>.trans hi2'))
          have hQ1' : ((L2.take ((j - L1s.length) + 1)).map Prod.fst).sum ≤
              2 - ∑ e ∈ cutEdges (C'.V i1'), x' e := by
            rw [hembV i1', hi1', hlem2.1 i1]
            rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ h1ml]
            linarith
          have hQ2' : ((L2.take ((j - L1s.length) + 1)).map Prod.fst).sum ≤
              2 - ∑ e ∈ cutEdges (C'.V i2'), x' e := by
            rw [hembV i2', hi2', hlem2.1 i2]
            rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ h1ml]
            linarith
          have heq : L[j]'hj = L2s[j - L1s.length]'(by simpa [L2s] using hj2) :=
            List.getElem_append_right hjge
          rw [heq]
          have hget : (L2s[j - L1s.length]'(by simpa [L2s] using hj2)).2 =
              (L2[j - L1s.length]'hj2).2 := by
            simp [L2s]
          rw [hget, ← hi1', ← hi2', ← hembV i1', ← hembV i2']
          exact hL2disj (j - L1s.length) hj2 i1' i2' hne' hQ1' hQ2'

end LayeredGao

section TJoinPolyhedron

private def oddVerts {n : ℕ} (J : Finset (Edge n)) : Finset (Fin n) :=
  univ.filter fun v => Odd (J ∩ incEdges v).card

private def xor2 {n : ℕ} (u v : Fin n) : Finset (Fin n) :=
  symmDiff ({u} : Finset (Fin n)) ({v} : Finset (Fin n))

private lemma odd_card_symmDiff {α : Type*} [DecidableEq α] (P Q : Finset α) :
    Odd (symmDiff P Q).card ↔ (Odd P.card ↔ ¬ Odd Q.card) := by
  have h1 : (symmDiff P Q).card = (P \ Q).card + (Q \ P).card := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 : P.card = (P \ Q).card + (P ∩ Q).card := by
    rw [← card_sdiff_add_card_inter P Q]
  have h3 : Q.card = (Q \ P).card + (P ∩ Q).card := by
    rw [inter_comm, ← card_sdiff_add_card_inter Q P]
  simp only [Nat.odd_iff]
  omega

private lemma oddVerts_empty (n : ℕ) : oddVerts (∅ : Finset (Edge n)) = ∅ := by
  ext v; simp [oddVerts]

private lemma oddVerts_singleton {n : ℕ} (e : Edge n) :
    oddVerts ({e} : Finset (Edge n)) = xor2 e.1.1 e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  ext v
  simp only [oddVerts, xor2, mem_filter, mem_univ, true_and, mem_symmDiff, mem_singleton]
  by_cases h1 : e.1.1 = v
  · subst h1
    have him : ({e} ∩ incEdges e.1.1 : Finset (Edge n)) = {e} := by
      ext f; simp only [mem_inter, mem_singleton, incEdges, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (by rw [h])⟩⟩
    rw [him, card_singleton]
    simp [hne]
  · by_cases h2 : e.1.2 = v
    · subst h2
      have him : ({e} ∩ incEdges e.1.2 : Finset (Edge n)) = {e} := by
        ext f; simp only [mem_inter, mem_singleton, incEdges, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (by rw [h])⟩⟩
      rw [him, card_singleton]
      simp [hne.symm]
    · have him : ({e} ∩ incEdges v : Finset (Edge n)) = ∅ := by
        ext f; simp only [mem_inter, mem_singleton, incEdges, mem_filter, mem_univ, true_and,
          notMem_empty, iff_false, not_and]
        intro hf; rw [hf]; tauto
      rw [him, card_empty]
      have h1' : v ≠ e.1.1 := Ne.symm h1
      have h2' : v ≠ e.1.2 := Ne.symm h2
      simp [h1', h2']

private lemma oddVerts_symmDiff {n : ℕ} (A B : Finset (Edge n)) :
    oddVerts (symmDiff A B) = symmDiff (oddVerts A) (oddVerts B) := by
  ext v
  simp only [oddVerts, mem_filter, mem_univ, true_and, mem_symmDiff]
  have hint : symmDiff A B ∩ incEdges v = symmDiff (A ∩ incEdges v) (B ∩ incEdges v) := by
    ext e; simp only [mem_inter, mem_symmDiff]; tauto
  rw [hint, odd_card_symmDiff]
  tauto

private lemma odd_sum_iff_card_filter {α : Type*} (S : Finset α) (f : α → ℕ) :
    Odd (∑ a ∈ S, f a) ↔ Odd (S.filter fun a => Odd (f a)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases hfa : Odd (f a)
    · simp only [hfa, ite_true]
      rw [card_insert_of_notMem (by simp [ha])]
      simp only [Nat.odd_iff] at hfa ih ⊢
      omega
    · simp only [hfa, ite_false]
      simp only [Nat.odd_iff] at hfa ih ⊢
      omega

private lemma sum_card_inter_incEdges_eq {n : ℕ} (J : Finset (Edge n)) (U : Finset (Fin n)) :
    ∑ v ∈ U, (J ∩ incEdges v).card = 2 * (J ∩ inEdges U).card + (J ∩ cutEdges U).card := by
  have hr := sum_incEdges_eq (indVec J) U
  have hind : ∀ S : Finset (Edge n), ∑ e ∈ S, indVec J e = ((J ∩ S).card : ℝ) := by
    intro S
    unfold indVec
    rw [sum_boole]
    norm_cast
    rw [filter_mem_eq_inter, inter_comm]
  simp_rw [hind] at hr
  exact_mod_cast hr

private lemma odd_inter_oddVerts_iff {n : ℕ} (J : Finset (Edge n)) (U : Finset (Fin n)) :
    Odd (U ∩ oddVerts J).card ↔ Odd (J ∩ cutEdges U).card := by
  have hflt : U ∩ oddVerts J = U.filter fun v => Odd (J ∩ incEdges v).card := by
    ext v; simp [oddVerts, mem_inter, mem_filter]
  rw [hflt, ← odd_sum_iff_card_filter, sum_card_inter_incEdges_eq]
  simp only [Nat.odd_iff]
  omega

private lemma even_card_symmDiff_xor2 {n : ℕ} (T : Finset (Fin n)) (hT : Even T.card)
    (u v : Fin n) : Even (symmDiff T (xor2 u v)).card := by
  have hxor : Even (xor2 u v).card := by
    by_cases huv : u = v
    · subst huv
      have : xor2 u u = ∅ := symmDiff_self _
      rw [this, card_empty]; exact ⟨0, rfl⟩
    · have : xor2 u v = {u, v} := by
        ext w; simp only [xor2, mem_symmDiff, mem_singleton, mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, huv⟩
          · exact Or.inr ⟨rfl, Ne.symm huv⟩
      rw [this, card_pair huv]; exact ⟨1, rfl⟩
  have hodd := odd_card_symmDiff T (xor2 u v)
  rw [← Nat.not_odd_iff_even] at hT hxor ⊢
  tauto

private lemma exists_tjoin {n : ℕ} :
    ∀ k : ℕ, ∀ T : Finset (Fin n), T.card = 2 * k →
      ∃ J : Finset (Edge n), oddVerts J = T := by
  intro k
  induction k with
  | zero =>
    intro T hT
    have hemp : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by rw [hemp, oddVerts_empty]⟩
  | succ k ih =>
    intro T hT
    have hne1 : T.Nonempty := card_pos.mp (by omega)
    rcases hne1 with ⟨u, hu⟩
    have hne2 : (T.erase u).Nonempty := by
      have : (T.erase u).card = 2 * k + 1 := by rw [card_erase_of_mem hu]; omega
      exact card_pos.mp (by omega)
    rcases hne2 with ⟨v, hv⟩
    have huv : u ≠ v := Ne.symm (mem_erase.mp hv).1
    have hvT : v ∈ T := (mem_erase.mp hv).2
    let T' := (T.erase u).erase v
    have hT'card : T'.card = 2 * k := by
      dsimp only [T']
      rw [card_erase_of_mem hv, card_erase_of_mem hu]; omega
    obtain ⟨J', hJ'⟩ := ih T' hT'card
    let e := mkEdge huv
    refine ⟨symmDiff J' {e}, ?_⟩
    rw [oddVerts_symmDiff, hJ', oddVerts_singleton]
    have hxe : xor2 e.1.1 e.1.2 = {u, v} := by
      have hend := mkEdge_ends huv
      ext w
      simp only [xor2, mem_symmDiff, mem_singleton, mem_insert]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change e.1.1 = u at h1; change e.1.2 = v at h2
        rw [h1, h2]; constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, huv⟩
          · exact Or.inr ⟨rfl, huv.symm⟩
      · change e.1.1 = v at h1; change e.1.2 = u at h2
        rw [h1, h2]; constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inr ⟨rfl, huv⟩
          · exact Or.inl ⟨rfl, huv.symm⟩
    rw [hxe]
    ext w
    simp only [T', mem_symmDiff, mem_erase, mem_insert, mem_singleton]
    by_cases hwu : w = u
    · subst hwu; simp [hu, huv]
    · by_cases hwv : w = v
      · subst hwv; simp [hvT, huv.symm]
      · simp [hwu, hwv]

private lemma exists_tjoin_of_even {n : ℕ} {T : Finset (Fin n)} (hT : Even T.card) :
    ∃ J : Finset (Edge n), oddVerts J = T := by
  rcases hT with ⟨k, hk⟩
  exact exists_tjoin k T (by omega)

private lemma exists_path_oddVerts {n : ℕ} {F : Finset (Edge n)} {u v : Fin n}
    (h : reachOf F u v) : ∃ P ⊆ F, oddVerts P = xor2 u v := by
  induction h with
  | refl =>
    refine ⟨∅, empty_subset F, ?_⟩
    rw [oddVerts_empty]
    exact (symmDiff_self _).symm
  | @tail b c _ hab ih =>
    rcases ih with ⟨P, hPF, hPodd⟩
    rcases hab with ⟨e, heF, hend⟩
    refine ⟨symmDiff P {e}, ?_, ?_⟩
    · intro f hf
      rcases mem_symmDiff.mp hf with ⟨hfP, _⟩ | ⟨hfe, _⟩
      · exact hPF hfP
      · rw [mem_singleton.mp hfe]; exact heF
    · rw [oddVerts_symmDiff, hPodd, oddVerts_singleton]
      have hxe : xor2 e.1.1 e.1.2 = xor2 b c := by
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · unfold xor2; rw [symmDiff_comm]
      rw [hxe]
      unfold xor2
      ext w
      simp only [mem_symmDiff, mem_singleton]
      tauto

private lemma parity_even_cycle {n : ℕ} (w : Edge n → ℕ) (col : Fin n → Bool)
    (hpar : ∀ e : Edge n, Odd (w e) ↔ col e.1.1 ≠ col e.1.2)
    {C : Finset (Edge n)} (hC : oddVerts C = ∅) :
    Even (∑ e ∈ C, w e) := by
  rw [← Nat.not_odd_iff_even, odd_sum_iff_card_filter]
  let A : Finset (Fin n) := univ.filter fun v => col v = true
  have hflt : C.filter (fun e => Odd (w e)) = C ∩ cutEdges A := by
    ext e
    simp only [mem_filter, mem_inter, cutEdges, A, mem_univ, true_and, hpar]
    constructor
    · rintro ⟨heC, hne⟩
      refine ⟨heC, ?_⟩
      cases h1 : col e.1.1 <;> cases h2 : col e.1.2 <;> simp [h1, h2] at hne ⊢
    · rintro ⟨heC, hcut⟩
      refine ⟨heC, ?_⟩
      cases h1 : col e.1.1 <;> cases h2 : col e.1.2 <;> simp [h1, h2] at hcut ⊢
  rw [hflt, ← odd_inter_oddVerts_iff, hC, inter_empty, card_empty]
  simp

private lemma wsum_symmDiff_zero {n : ℕ} (w : Edge n → ℕ) {A R : Finset (Edge n)}
    (hR : ∀ e ∈ R, w e = 0) :
    ∑ e ∈ symmDiff A R, w e = ∑ e ∈ A, w e := by
  have h1 : ∑ e ∈ symmDiff A R, w e = (∑ e ∈ A \ R, w e) + (∑ e ∈ R \ A, w e) := by
    rw [symmDiff_def, sum_union disjoint_sdiff_sdiff]
  have h2 : ∑ e ∈ A, w e = (∑ e ∈ A \ R, w e) + (∑ e ∈ A ∩ R, w e) := by
    conv_lhs => rw [← sdiff_union_inter A R]
    rw [sum_union (disjoint_sdiff_inter A R)]
  have h3 : ∑ e ∈ R \ A, w e = 0 := sum_eq_zero fun e he => hR e (mem_sdiff.mp he).1
  have h4 : ∑ e ∈ A ∩ R, w e = 0 := sum_eq_zero fun e he => hR e (mem_inter.mp he).2
  omega

private lemma wsum_symmDiff_eq {n : ℕ} (w : Edge n → ℕ) (A Q : Finset (Edge n)) :
    (∑ e ∈ symmDiff A Q, w e) + (∑ e ∈ Q ∩ A, w e) = (∑ e ∈ A, w e) + (∑ e ∈ Q \ A, w e) := by
  have h1 : ∑ e ∈ symmDiff A Q, w e = (∑ e ∈ A \ Q, w e) + (∑ e ∈ Q \ A, w e) := by
    rw [symmDiff_def, sum_union disjoint_sdiff_sdiff]
  have h2 : ∑ e ∈ A, w e = (∑ e ∈ A \ Q, w e) + (∑ e ∈ Q ∩ A, w e) := by
    conv_lhs => rw [← sdiff_union_inter A Q]
    rw [sum_union (disjoint_sdiff_inter A Q), inter_comm]
  omega

private lemma xor2_symmDiff_cancel {n : ℕ} (a b c : Fin n) :
    symmDiff (xor2 a b) (xor2 b c) = xor2 a c := by
  unfold xor2
  rw [symmDiff_assoc, ← symmDiff_assoc ({b} : Finset (Fin n)), symmDiff_self, bot_symmDiff]

private lemma minJoinWeight_exists_aux {n : ℕ} {T : Finset (Fin n)} (hT : Even T.card)
    (w : Edge n → ℕ) :
    ∃ m : ℕ, ∃ J : Finset (Edge n), oddVerts J = T ∧ ∑ e ∈ J, w e = m := by
  obtain ⟨J, hJ⟩ := exists_tjoin_of_even hT
  exact ⟨∑ e ∈ J, w e, J, hJ, rfl⟩

private noncomputable def minJoinWeight {n : ℕ} (T : Finset (Fin n)) (hT : Even T.card)
    (w : Edge n → ℕ) : ℕ := by
  classical
  exact Nat.find (minJoinWeight_exists_aux hT w)

private lemma minJoinWeight_le {n : ℕ} {T : Finset (Fin n)} (hT : Even T.card)
    (w : Edge n → ℕ) {J : Finset (Edge n)} (hJ : oddVerts J = T) :
    minJoinWeight T hT w ≤ ∑ e ∈ J, w e := by
  classical
  unfold minJoinWeight
  exact Nat.find_min' (minJoinWeight_exists_aux hT w) ⟨J, hJ, rfl⟩

private lemma exists_minJoinWeight {n : ℕ} {T : Finset (Fin n)} (hT : Even T.card)
    (w : Edge n → ℕ) :
    ∃ J : Finset (Edge n), oddVerts J = T ∧ ∑ e ∈ J, w e = minJoinWeight T hT w := by
  classical
  unfold minJoinWeight
  exact Nat.find_spec (minJoinWeight_exists_aux hT w)

private lemma lovasz_step_lower {n : ℕ} {T : Finset (Fin n)} {w : Edge n → ℕ} {col : Fin n → Bool}
    (hpar : ∀ e : Edge n, Odd (w e) ↔ col e.1.1 ≠ col e.1.2)
    {τmin : ℕ} (hτpos : 1 ≤ τmin)
    (hτmin_le : ∀ J : Finset (Edge n), oddVerts J = T → τmin ≤ ∑ e ∈ J, w e)
    {r v0 : Fin n} {U : Finset (Fin n)} (hv0_U : v0 ∈ U) (hr_not_U : r ∉ U)
    (hU_zero_path : ∀ u1 ∈ U, ∀ u2 ∈ U,
      ∃ R : Finset (Edge n), R ⊆ inEdges U ∧ (∀ e ∈ R, w e = 0) ∧ oddVerts R = xor2 u1 u2)
    (hU_tcut : Odd (U ∩ T).card)
    {J0 : Finset (Edge n)} (hJ0_odd : oddVerts J0 = symmDiff T (xor2 r v0))
    (hJ0_cut : J0 ∩ cutEdges U = ∅)
    (hmin_disj_cut : ∀ J : Finset (Edge n),
      oddVerts J = symmDiff T (xor2 r v0) → (J ∩ cutEdges U).Nonempty →
      ∑ e ∈ J0, w e < ∑ e ∈ J, w e) :
    ∀ d : ℕ, ∀ K : Finset (Edge n),
      oddVerts K = T → (K ∩ cutEdges U).card = d →
      τmin - 1 + d ≤ ∑ e ∈ K, w e := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ihd =>
    intro K hKodd hKd
    have hd_odd : Odd d := by
      rw [← hKd, ← odd_inter_oddVerts_iff, hKodd]; exact hU_tcut
    by_cases hd1 : d = 1
    · subst hd1
      have := hτmin_le K hKodd
      omega
    · have hd3 : 3 ≤ d := by
        rcases hd_odd with ⟨m, hm⟩; omega
      let D := symmDiff K J0
      let Dout := D \ inEdges U
      have hD_odd : oddVerts D = xor2 r v0 := by
        dsimp only [D]
        rw [oddVerts_symmDiff, hKodd, hJ0_odd]
        ext x; simp only [mem_symmDiff]; tauto
      have hDout_cut : Dout ∩ cutEdges U = K ∩ cutEdges U := by
        ext e
        simp only [Dout, D, mem_inter, mem_sdiff, mem_symmDiff]
        constructor
        · rintro ⟨⟨(⟨heK, _⟩ | ⟨heJ0, _⟩), _⟩, hecut⟩
          · exact ⟨heK, hecut⟩
          · exact absurd (mem_inter.mpr ⟨heJ0, hecut⟩) (by rw [hJ0_cut]; simp)
        · rintro ⟨heK, hecut⟩
          have heJ0 : e ∉ J0 := fun h =>
            notMem_empty e (hJ0_cut ▸ mem_inter.mpr ⟨h, hecut⟩)
          have heIn : e ∉ inEdges U := fun h => by
            have h1 := (mem_filter.mp h).2
            rcases (mem_filter.mp hecut).2 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2 h1.2
            · exact h2 h1.1
          exact ⟨⟨Or.inl ⟨heK, heJ0⟩, heIn⟩, hecut⟩
      have hDout_odd_out : ∀ v : Fin n, v ∉ U → (v ∈ oddVerts Dout ↔ v = r) := by
        intro v hvU
        have hinc : Dout ∩ incEdges v = D ∩ incEdges v := by
          ext e
          simp only [Dout, mem_inter, mem_sdiff, incEdges, inEdges, mem_filter, mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨heD, _⟩, hv⟩; exact ⟨heD, hv⟩
          · rintro ⟨heD, hv⟩
            refine ⟨⟨heD, fun hIn => ?_⟩, hv⟩
            rcases hv with rfl | rfl
            · exact hvU hIn.1
            · exact hvU hIn.2
        have hv_ne : v ≠ v0 := fun h => hvU (h ▸ hv0_U)
        simp only [oddVerts, mem_filter, mem_univ, true_and, hinc]
        have hmem : Odd (D ∩ incEdges v).card ↔ v ∈ oddVerts D := by
          simp [oddVerts]
        rw [hmem, hD_odd]
        simp only [xor2, mem_symmDiff, mem_singleton, hv_ne]
        tauto
      let Dout0 := Dout \ cutEdges U
      let A := compOf Dout0 r
      have hA_out : ∀ v ∈ A, v ∉ U := by
        have haux : ∀ v, reachOf Dout0 r v → v ∉ U := by
          intro v hrA
          induction hrA with
          | refl => exact hr_not_U
          | tail _ hab ih =>
            rcases hab with ⟨e, he0, hend⟩
            have hncut : e ∉ cutEdges U := (mem_sdiff.mp he0).2
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h2; exact hncut (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2, ih⟩⟩)
            · intro h1; exact hncut (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1, ih⟩⟩)
        exact fun v hv => haux v (mem_compOf.mp hv)
      have hA_odd_inter : A ∩ oddVerts Dout = {r} := by
        ext v
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hvA, hvodd⟩; exact (hDout_odd_out v (hA_out v hvA)).mp hvodd
        · intro hv
          rw [hv]
          exact ⟨self_mem_compOf Dout0 r, (hDout_odd_out r hr_not_U).mpr rfl⟩
      have hDout_cutA_odd : Odd (Dout ∩ cutEdges A).card := by
        rw [← odd_inter_oddVerts_iff, hA_odd_inter, card_singleton]; exact odd_one
      have hex_er : (Dout ∩ cutEdges A).Nonempty := by
        rcases hDout_cutA_odd with ⟨m, hm⟩
        exact card_pos.mp (by omega)
      rcases hex_er with ⟨er, her⟩
      rcases mem_inter.mp her with ⟨herDout, hercutA⟩
      have her_cutU : er ∈ cutEdges U := by
        by_contra hnot
        have her0 : er ∈ Dout0 := mem_sdiff.mpr ⟨herDout, hnot⟩
        exact notMem_empty er ((compOf_cut_empty Dout0 r) ▸ mem_inter.mpr ⟨her0, hercutA⟩)
      have her_ends : ∃ a ∈ A, ∃ u0 ∈ U, xor2 er.1.1 er.1.2 = xor2 a u0 := by
        rcases (mem_filter.mp hercutA).2 with ⟨h1A, _⟩ | ⟨h2A, _⟩
        · have h1nU : er.1.1 ∉ U := hA_out er.1.1 h1A
          have h2U : er.1.2 ∈ U := by
            rcases (mem_filter.mp her_cutU).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact absurd h1 h1nU
            · exact h2
          exact ⟨er.1.1, h1A, er.1.2, h2U, rfl⟩
        · have h2nU : er.1.2 ∉ U := hA_out er.1.2 h2A
          have h1U : er.1.1 ∈ U := by
            rcases (mem_filter.mp her_cutU).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h1
            · exact absurd h2 h2nU
          exact ⟨er.1.2, h2A, er.1.1, h1U, by unfold xor2; rw [symmDiff_comm]⟩
      rcases her_ends with ⟨a, haA, u0, hu0U, her_xor⟩
      obtain ⟨PA, hPAsub, hPAodd⟩ := exists_path_oddVerts (mem_compOf.mp haA)
      have her_not_PA : er ∉ PA := fun h => (mem_sdiff.mp (hPAsub h)).2 her_cutU
      let Pr := insert er PA
      have hPr_sub : Pr ⊆ Dout := insert_subset herDout (hPAsub.trans sdiff_subset)
      have hPr_symm : Pr = symmDiff PA {er} := by
        ext f; simp only [Pr, mem_insert, mem_symmDiff, mem_singleton]
        constructor
        · rintro (rfl | hfPA)
          · exact Or.inr ⟨rfl, her_not_PA⟩
          · exact Or.inl ⟨hfPA, fun h => her_not_PA (h ▸ hfPA)⟩
        · rintro (⟨hfPA, _⟩ | ⟨rfl, _⟩)
          · exact Or.inr hfPA
          · exact Or.inl rfl
      have hPr_odd : oddVerts Pr = xor2 r u0 := by
        rw [hPr_symm, oddVerts_symmDiff, hPAodd, oddVerts_singleton, her_xor, xor2_symmDiff_cancel]
      have hPr_cutU : Pr ∩ cutEdges U = {er} := by
        ext f
        simp only [Pr, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hfPA, hfcut⟩
          · rfl
          · exact absurd hfcut (mem_sdiff.mp (hPAsub hfPA)).2
        · rintro rfl; exact ⟨Or.inl rfl, her_cutU⟩
      let D' := Dout \ Pr
      have hD'_symm : D' = symmDiff Dout Pr := by
        ext f; simp only [D', mem_sdiff, mem_symmDiff]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨hfPr, hnot⟩)
          · exact h
          · exact absurd (hPr_sub hfPr) hnot
      have hD'_even_out : ∀ v : Fin n, v ∉ U → v ∉ oddVerts D' := by
        intro v hvU hvodd
        rw [hD'_symm, oddVerts_symmDiff, mem_symmDiff, hPr_odd] at hvodd
        have hvu0 : v ≠ u0 := fun h => hvU (h ▸ hu0U)
        have hv_in : v ∈ oddVerts Dout ↔ v = r := hDout_odd_out v hvU
        have hv_xor : v ∈ xor2 r u0 ↔ v = r := by
          simp only [xor2, mem_symmDiff, mem_singleton, hvu0]; tauto
        tauto
      have hD'_cutU : D' ∩ cutEdges U = (K ∩ cutEdges U).erase er := by
        ext f
        simp only [D', mem_inter, mem_sdiff, mem_erase]
        have hfK : (f ∈ Dout ∧ f ∈ cutEdges U) ↔ (f ∈ K ∧ f ∈ cutEdges U) := by
          have := Finset.ext_iff.mp hDout_cut f
          simpa [mem_inter] using this
        have hfPr : f ∈ cutEdges U → (f ∈ Pr ↔ f = er) := fun hfcut => by
          have := Finset.ext_iff.mp hPr_cutU f
          simpa [mem_inter, hfcut, mem_singleton] using this
        constructor
        · rintro ⟨⟨hfD, hfnPr⟩, hfcut⟩
          exact ⟨fun h => hfnPr ((hfPr hfcut).mpr h), (hfK.mp ⟨hfD, hfcut⟩).1, hfcut⟩
        · rintro ⟨hne, hfK', hfcut⟩
          exact ⟨⟨(hfK.mpr ⟨hfK', hfcut⟩).1, fun h => hne ((hfPr hfcut).mp h)⟩, hfcut⟩
      have herK : er ∈ K ∩ cutEdges U := hDout_cut ▸ mem_inter.mpr ⟨herDout, her_cutU⟩
      have hD'_cutU_card : (D' ∩ cutEdges U).card = d - 1 := by
        rw [hD'_cutU, card_erase_of_mem herK, hKd]
      have hex_e1 : (D' ∩ cutEdges U).Nonempty := card_pos.mp (by omega)
      rcases hex_e1 with ⟨e1, he1⟩
      rcases mem_inter.mp he1 with ⟨he1D', he1cutU⟩
      have he1_ends : ∃ z1 ∉ U, ∃ u1 ∈ U, xor2 e1.1.1 e1.1.2 = xor2 z1 u1 := by
        rcases (mem_filter.mp he1cutU).2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact ⟨e1.1.2, h2, e1.1.1, h1, by unfold xor2; rw [symmDiff_comm]⟩
        · exact ⟨e1.1.1, h1, e1.1.2, h2, rfl⟩
      rcases he1_ends with ⟨z1, hz1nU, u1, hu1U, he1_xor⟩
      let D'0 := D' \ cutEdges U
      let B := compOf D'0 z1
      have hB_out : ∀ v ∈ B, v ∉ U := by
        have haux : ∀ v, reachOf D'0 z1 v → v ∉ U := by
          intro v hrB
          induction hrB with
          | refl => exact hz1nU
          | tail _ hab ih =>
            rcases hab with ⟨e, he0, hend⟩
            have hncut : e ∉ cutEdges U := (mem_sdiff.mp he0).2
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h2; exact hncut (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2, ih⟩⟩)
            · intro h1; exact hncut (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1, ih⟩⟩)
        exact fun v hv => haux v (mem_compOf.mp hv)
      have hB_odd_empty : B ∩ oddVerts D' = ∅ := by
        ext v
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hvB; exact hD'_even_out v (hB_out v hvB)
      have hD'_cutB_even : Even (D' ∩ cutEdges B).card := by
        rw [← Nat.not_odd_iff_even, ← odd_inter_oddVerts_iff, hB_odd_empty, card_empty]
        simp
      have he1_cutB : e1 ∈ D' ∩ cutEdges B := by
        refine mem_inter.mpr ⟨he1D', mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hz1B : z1 ∈ B := self_mem_compOf D'0 z1
        have hu1nB : u1 ∉ B := fun h => hB_out u1 h hu1U
        have hz1_mem : z1 ∈ xor2 e1.1.1 e1.1.2 := by
          rw [he1_xor]; simp [xor2, mem_symmDiff, mem_singleton,
            show z1 ≠ u1 from fun h => hz1nU (h ▸ hu1U)]
        have hu1_mem : u1 ∈ xor2 e1.1.1 e1.1.2 := by
          rw [he1_xor]; simp [xor2, mem_symmDiff, mem_singleton,
            show u1 ≠ z1 from fun h => hz1nU (h.symm ▸ hu1U)]
        simp only [xor2, mem_symmDiff, mem_singleton] at hz1_mem hu1_mem
        rcases hz1_mem with ⟨h1, _⟩ | ⟨h2, _⟩
        · rcases hu1_mem with ⟨h3, _⟩ | ⟨h4, _⟩
          · exact absurd (h1.trans h3.symm) (fun h => hz1nU (h ▸ hu1U))
          · exact Or.inl ⟨h1 ▸ hz1B, h4 ▸ hu1nB⟩
        · rcases hu1_mem with ⟨h3, _⟩ | ⟨h4, _⟩
          · exact Or.inr ⟨h2 ▸ hz1B, h3 ▸ hu1nB⟩
          · exact absurd (h2.trans h4.symm) (fun h => hz1nU (h ▸ hu1U))
      have hex_e2 : ∃ e2 ∈ D' ∩ cutEdges B, e2 ≠ e1 := by
        have hge2 : 2 ≤ (D' ∩ cutEdges B).card := by
          have hpos : 1 ≤ (D' ∩ cutEdges B).card := card_pos.mpr ⟨e1, he1_cutB⟩
          rcases hD'_cutB_even with ⟨m, hm⟩; omega
        have hne : ((D' ∩ cutEdges B).erase e1).Nonempty := by
          have : ((D' ∩ cutEdges B).erase e1).card = (D' ∩ cutEdges B).card - 1 :=
            card_erase_of_mem he1_cutB
          exact card_pos.mp (by omega)
        rcases hne with ⟨e2, he2⟩
        exact ⟨e2, (mem_erase.mp he2).2, (mem_erase.mp he2).1⟩
      rcases hex_e2 with ⟨e2, he2, he2ne1⟩
      rcases mem_inter.mp he2 with ⟨he2D', he2cutB⟩
      have he2_cutU : e2 ∈ cutEdges U := by
        by_contra hnot
        have he20 : e2 ∈ D'0 := mem_sdiff.mpr ⟨he2D', hnot⟩
        exact notMem_empty e2 ((compOf_cut_empty D'0 z1) ▸ mem_inter.mpr ⟨he20, he2cutB⟩)
      have he2_ends : ∃ z2 ∈ B, ∃ u2 ∈ U, xor2 e2.1.1 e2.1.2 = xor2 z2 u2 := by
        rcases (mem_filter.mp he2cutB).2 with ⟨h1B, _⟩ | ⟨h2B, _⟩
        · have h1nU : e2.1.1 ∉ U := hB_out e2.1.1 h1B
          have h2U : e2.1.2 ∈ U := by
            rcases (mem_filter.mp he2_cutU).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact absurd h1 h1nU
            · exact h2
          exact ⟨e2.1.1, h1B, e2.1.2, h2U, rfl⟩
        · have h2nU : e2.1.2 ∉ U := hB_out e2.1.2 h2B
          have h1U : e2.1.1 ∈ U := by
            rcases (mem_filter.mp he2_cutU).2 with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h1
            · exact absurd h2 h2nU
          exact ⟨e2.1.2, h2B, e2.1.1, h1U, by unfold xor2; rw [symmDiff_comm]⟩
      rcases he2_ends with ⟨z2, hz2B, u2, hu2U, he2_xor⟩
      obtain ⟨PB, hPBsub, hPBodd⟩ := exists_path_oddVerts (mem_compOf.mp hz2B)
      have he1_not_PB : e1 ∉ PB := fun h => (mem_sdiff.mp (hPBsub h)).2 he1cutU
      have he2_not_PB : e2 ∉ PB := fun h => (mem_sdiff.mp (hPBsub h)).2 he2_cutU
      let Q := insert e1 (insert e2 PB)
      have hQ_sub_Dout : Q ⊆ Dout :=
        insert_subset (mem_sdiff.mp he1D').1
          (insert_subset (mem_sdiff.mp he2D').1
            (hPBsub.trans (sdiff_subset.trans sdiff_subset)))
      have hQ_sub_D : Q ⊆ D := hQ_sub_Dout.trans sdiff_subset
      have hQ_disj_inU : Disjoint Q (inEdges U) := by
        rw [disjoint_left]
        intro e heQ
        exact (mem_sdiff.mp (hQ_sub_Dout heQ)).2
      have hQ_cutU : Q ∩ cutEdges U = {e1, e2} := by
        ext f
        simp only [Q, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hfPB, hfcut⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hfcut (mem_sdiff.mp (hPBsub hfPB)).2
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, he1cutU⟩
          · exact ⟨Or.inr (Or.inl rfl), he2_cutU⟩
      have hQ_symm : Q = symmDiff (symmDiff PB {e2}) {e1} := by
        ext f
        simp only [Q, mem_insert, mem_symmDiff, mem_singleton]
        by_cases hf1 : f = e1
        · subst hf1; simp [he2ne1.symm, he1_not_PB]
        · by_cases hf2 : f = e2
          · subst hf2; simp [he2ne1, he2_not_PB]
          · simp [hf1, hf2]
      have hQ_odd : oddVerts Q = xor2 u1 u2 := by
        rw [hQ_symm, oddVerts_symmDiff, oddVerts_symmDiff, hPBodd,
          oddVerts_singleton, oddVerts_singleton, he1_xor, he2_xor, xor2_symmDiff_cancel]
        rw [symmDiff_comm, show xor2 z1 u1 = xor2 u1 z1 from symmDiff_comm _ _,
          xor2_symmDiff_cancel]
      obtain ⟨R, hRsub, hRw0, hRodd⟩ := hU_zero_path u1 hu1U u2 hu2U
      let C := symmDiff Q R
      have hC_odd : oddVerts C = ∅ := by
        dsimp only [C]
        rw [oddVerts_symmDiff, hQ_odd, hRodd, symmDiff_self]; rfl
      have hC_even : Even (∑ e ∈ C, w e) := parity_even_cycle w col hpar hC_odd
      have hQ_even : Even (∑ e ∈ Q, w e) := by
        have hEq : ∑ e ∈ C, w e = ∑ e ∈ Q, w e := wsum_symmDiff_zero w hRw0
        rwa [← hEq]
      have hQJ0_sub : Q \ J0 = Q ∩ K := by
        ext e
        simp only [mem_sdiff, mem_inter]
        constructor
        · rintro ⟨heQ, henJ0⟩
          rcases mem_symmDiff.mp (hQ_sub_D heQ) with ⟨heK, _⟩ | ⟨heJ0, _⟩
          · exact ⟨heQ, heK⟩
          · exact absurd heJ0 henJ0
        · rintro ⟨heQ, heK⟩
          rcases mem_symmDiff.mp (hQ_sub_D heQ) with ⟨_, henJ0⟩ | ⟨_, henK⟩
          · exact ⟨heQ, henJ0⟩
          · exact absurd heK henK
      have hQK_sub : Q \ K = Q ∩ J0 := by
        ext e
        simp only [mem_sdiff, mem_inter]
        constructor
        · rintro ⟨heQ, henK⟩
          rcases mem_symmDiff.mp (hQ_sub_D heQ) with ⟨heK, _⟩ | ⟨heJ0, _⟩
          · exact absurd heK henK
          · exact ⟨heQ, heJ0⟩
        · rintro ⟨heQ, heJ0⟩
          rcases mem_symmDiff.mp (hQ_sub_D heQ) with ⟨_, henJ0⟩ | ⟨_, henK⟩
          · exact absurd heJ0 henJ0
          · exact ⟨heQ, henK⟩
      let J1 := symmDiff J0 C
      have hJ1_odd : oddVerts J1 = symmDiff T (xor2 r v0) := by
        dsimp only [J1]; rw [oddVerts_symmDiff, hJ0_odd, hC_odd]; simp
      have he1_J1 : e1 ∈ J1 ∩ cutEdges U := by
        have he1R : e1 ∉ R := fun h =>
          Finset.disjoint_left.mp hQ_disj_inU (mem_insert_self e1 _) (hRsub h)
        have he1C : e1 ∈ C := mem_symmDiff.mpr (Or.inl ⟨mem_insert_self e1 _, he1R⟩)
        have he1nJ0 : e1 ∉ J0 := fun h =>
          notMem_empty e1 (hJ0_cut ▸ mem_inter.mpr ⟨h, he1cutU⟩)
        exact mem_inter.mpr ⟨mem_symmDiff.mpr (Or.inr ⟨he1C, he1nJ0⟩), he1cutU⟩
      have hJ1_gt : ∑ e ∈ J0, w e < ∑ e ∈ J1, w e :=
        hmin_disj_cut J1 hJ1_odd ⟨e1, he1_J1⟩
      have hJ1_w : ∑ e ∈ J1, w e = ∑ e ∈ symmDiff J0 Q, w e := by
        have hEq : J1 = symmDiff (symmDiff J0 Q) R := by
          dsimp only [J1, C]; rw [symmDiff_assoc]
        rw [hEq, wsum_symmDiff_zero w hRw0]
      have hJ1_eq := wsum_symmDiff_eq w J0 Q
      rw [hQJ0_sub, ← hJ1_w] at hJ1_eq
      have hQ_part : (∑ e ∈ Q ∩ K, w e) + (∑ e ∈ Q ∩ J0, w e) = ∑ e ∈ Q, w e := by
        rw [← hQJ0_sub]
        conv_rhs => rw [← sdiff_union_inter Q J0]
        rw [sum_union (disjoint_sdiff_inter Q J0)]
      have hdiff2 : (∑ e ∈ Q ∩ J0, w e) + 2 ≤ ∑ e ∈ Q ∩ K, w e := by
        rcases hQ_even with ⟨m, hm⟩
        omega
      let K1 := symmDiff K C
      have hK1_odd : oddVerts K1 = T := by
        dsimp only [K1]; rw [oddVerts_symmDiff, hKodd, hC_odd]; simp
      have hK1_w : ∑ e ∈ K1, w e = ∑ e ∈ symmDiff K Q, w e := by
        have hEq : K1 = symmDiff (symmDiff K Q) R := by
          dsimp only [K1, C]; rw [symmDiff_assoc]
        rw [hEq, wsum_symmDiff_zero w hRw0]
      have hK1_eq := wsum_symmDiff_eq w K Q
      rw [hQK_sub, ← hK1_w] at hK1_eq
      have hK1_cutU : K1 ∩ cutEdges U = ((K ∩ cutEdges U).erase e1).erase e2 := by
        have hRdisj : Disjoint R (cutEdges U) := by
          rw [disjoint_left]
          intro e heR hecut
          have hIn := (mem_filter.mp (hRsub heR)).2
          rcases (mem_filter.mp hecut).2 with ⟨_, h2⟩ | ⟨_, h1⟩
          · exact h2 hIn.2
          · exact h1 hIn.1
        have he1K : e1 ∈ K ∩ cutEdges U :=
          hDout_cut ▸ mem_inter.mpr ⟨(mem_sdiff.mp he1D').1, he1cutU⟩
        have he2K : e2 ∈ K ∩ cutEdges U :=
          hDout_cut ▸ mem_inter.mpr ⟨(mem_sdiff.mp he2D').1, he2_cutU⟩
        ext f
        simp only [K1, C, mem_inter, mem_symmDiff, mem_erase]
        have hfQ : f ∈ cutEdges U → (f ∈ Q ↔ f = e1 ∨ f = e2) := fun hfcut => by
          have := Finset.ext_iff.mp hQ_cutU f
          simpa [mem_inter, hfcut, mem_insert, mem_singleton] using this
        constructor
        · rintro ⟨hmem, hfcut⟩
          have hfR : f ∉ R := fun h => Finset.disjoint_left.mp hRdisj h hfcut
          have hfQiff := hfQ hfcut
          rcases hmem with ⟨hfK, hfnC⟩ | ⟨hfC, hfnK⟩
          · have hfnQ : f ∉ Q := fun h => hfnC (Or.inl ⟨h, hfR⟩)
            have hne1 : f ≠ e1 := fun h => hfnQ (hfQiff.mpr (Or.inl h))
            have hne2 : f ≠ e2 := fun h => hfnQ (hfQiff.mpr (Or.inr h))
            exact ⟨hne2, hne1, hfK, hfcut⟩
          · rcases hfC with ⟨hfQ', _⟩ | ⟨hfR', _⟩
            · rcases hfQiff.mp hfQ' with rfl | rfl
              · exact absurd (mem_inter.mp he1K).1 hfnK
              · exact absurd (mem_inter.mp he2K).1 hfnK
            · exact absurd hfR' hfR
        · rintro ⟨hne2, hne1, hfK, hfcut⟩
          have hfR : f ∉ R := fun h => Finset.disjoint_left.mp hRdisj h hfcut
          have hfnQ : f ∉ Q := fun h => by
            rcases (hfQ hfcut).mp h with rfl | rfl
            · exact hne1 rfl
            · exact hne2 rfl
          refine ⟨Or.inl ⟨hfK, fun h => ?_⟩, hfcut⟩
          rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hfnQ h1
          · exact hfR h2
      have he1K : e1 ∈ K ∩ cutEdges U :=
        hDout_cut ▸ mem_inter.mpr ⟨(mem_sdiff.mp he1D').1, he1cutU⟩
      have he2K : e2 ∈ K ∩ cutEdges U :=
        hDout_cut ▸ mem_inter.mpr ⟨(mem_sdiff.mp he2D').1, he2_cutU⟩
      have hK1_d : (K1 ∩ cutEdges U).card = d - 2 := by
        rw [hK1_cutU, card_erase_of_mem (mem_erase.mpr ⟨he2ne1, he2K⟩),
          card_erase_of_mem he1K, hKd]; omega
      have hIH := ihd (d - 2) (by omega) K1 hK1_odd hK1_d
      omega

private lemma lovasz_tcut_packing {n : ℕ} :
    ∀ W : ℕ, ∀ (T : Finset (Fin n)), Even T.card →
      ∀ (w : Edge n → ℕ) (col : Fin n → Bool),
        (∑ e : Edge n, w e) ≤ W →
        (∀ e : Edge n, Odd (w e) ↔ col e.1.1 ≠ col e.1.2) →
        ∀ τ : ℕ, (∀ J : Finset (Edge n), oddVerts J = T → τ ≤ ∑ e ∈ J, w e) →
        ∃ L : List (Finset (Fin n)),
          L.length = τ ∧
          (∀ U ∈ L, Odd (U ∩ T).card) ∧
          (∀ e : Edge n, (L.countP fun U => decide (e ∈ cutEdges U)) ≤ w e) := by
  classical
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ihW =>
    intro T hT w col hW hpar τ hτ
    by_cases hτ0 : τ = 0
    · exact ⟨[], by simp [hτ0], by simp, fun _ => Nat.zero_le _⟩
    · have hτpos : 0 < τ := Nat.pos_of_ne_zero hτ0
      let τmin : ℕ := minJoinWeight T hT w
      obtain ⟨Jstar, hJstar_odd, hJstar_w0⟩ := exists_minJoinWeight hT w
      have hJstar_w : ∑ e ∈ Jstar, w e = τmin := hJstar_w0
      have hτ_le_min : τ ≤ τmin := hJstar_w ▸ hτ Jstar hJstar_odd
      have hτmin_le : ∀ J : Finset (Edge n), oddVerts J = T → τmin ≤ ∑ e ∈ J, w e :=
        fun J hJ => minJoinWeight_le hT w hJ
      have hex_e0 : ∃ e0 ∈ Jstar, 0 < w e0 := by
        by_contra hno
        push Not at hno
        have hz : ∑ e ∈ Jstar, w e = 0 := sum_eq_zero fun e he => Nat.le_zero.mp (hno e he)
        omega
      rcases hex_e0 with ⟨e0, he0J, he0pos⟩
      let r : Fin n := e0.1.1
      let b : Fin n := e0.1.2
      have hTv_even : ∀ v : Fin n, Even (symmDiff T (xor2 r v)).card :=
        fun v => even_card_symmDiff_xor2 T hT r v
      let dist (v : Fin n) : ℕ := minJoinWeight (symmDiff T (xor2 r v)) (hTv_even v) w
      have hdist_le : ∀ v J, oddVerts J = symmDiff T (xor2 r v) → dist v ≤ ∑ e ∈ J, w e :=
        fun v J hJ => minJoinWeight_le (hTv_even v) w hJ
      have hdist_ex : ∀ v, ∃ J, oddVerts J = symmDiff T (xor2 r v) ∧ ∑ e ∈ J, w e = dist v :=
        fun v => exists_minJoinWeight (hTv_even v) w
      have hdist_r : dist r = τmin := by
        have hxr : symmDiff T (xor2 r r) = T := by unfold xor2; simp
        obtain ⟨Jr, hJr_odd, hJr_w⟩ := hdist_ex r
        rw [hxr] at hJr_odd
        have h1 : τmin ≤ dist r := hJr_w ▸ hτmin_le Jr hJr_odd
        have h2 : dist r ≤ τmin := hJstar_w ▸ hdist_le r Jstar (by rw [hxr, hJstar_odd])
        omega
      have hdist_b_lt : dist b < τmin := by
        let Jb := Jstar.erase e0
        have hJb_eq : Jb = symmDiff Jstar {e0} := by
          ext e; simp only [Jb, mem_erase, mem_symmDiff, mem_singleton]
          constructor
          · rintro ⟨hne, heJ⟩; exact Or.inl ⟨heJ, hne⟩
          · rintro (⟨heJ, hne⟩ | ⟨rfl, hnot⟩)
            · exact ⟨hne, heJ⟩
            · exact absurd he0J hnot
        have hJb_odd : oddVerts Jb = symmDiff T (xor2 r b) := by
          rw [hJb_eq, oddVerts_symmDiff, hJstar_odd, oddVerts_singleton]
        have hJb_w : ∑ e ∈ Jb, w e + w e0 = τmin := by
          rw [← hJstar_w]; exact sum_erase_add Jstar w he0J
        have hle := hdist_le b Jb hJb_odd
        omega
      have huniv_ne : (univ : Finset (Fin n)).Nonempty := ⟨r, mem_univ r⟩
      obtain ⟨v0, _, hv0_min⟩ := exists_min_image univ dist huniv_ne
      have hv0_lt : dist v0 < τmin := lt_of_le_of_lt (hv0_min b (mem_univ b)) hdist_b_lt
      let zeroE : Finset (Edge n) := univ.filter fun e => w e = 0
      let U : Finset (Fin n) := compOf zeroE v0
      have hv0_U : v0 ∈ U := self_mem_compOf zeroE v0
      have hU_cut_pos : ∀ e ∈ cutEdges U, 1 ≤ w e := by
        intro e he
        by_contra hlt
        have hz : w e = 0 := by omega
        have hez : e ∈ zeroE := mem_filter.mpr ⟨mem_univ _, hz⟩
        exact notMem_empty e ((compOf_cut_empty zeroE v0) ▸ mem_inter.mpr ⟨hez, he⟩)
      have hU_zero_path' : ∀ u1 ∈ U, ∀ u2 ∈ U,
          ∃ R : Finset (Edge n), R ⊆ inEdges U ∧ (∀ e ∈ R, w e = 0) ∧ oddVerts R = xor2 u1 u2 := by
        intro u1 hu1 u2 hu2
        have hstay : ∀ x y, reachOf zeroE x y → x ∈ U → reachOf (zeroE ∩ inEdges U) x y := by
          intro x y hxy hxU
          induction hxy with
          | refl => exact reachOf_refl _ _
          | tail hprev hab ih =>
            have hprevU : ∀ z, reachOf zeroE x z → z ∈ U := fun z hxz =>
              mem_compOf.mpr (reachOf_trans (mem_compOf.mp hxU) hxz)
            rcases hab with ⟨e, hez, hend⟩
            have he1 : e.1.1 ∈ U := by
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hprevU _ hprev
              · exact hprevU _ (reachOf_trans hprev (reachOf_symm (reachOf_of_mem hez)))
            have he2 : e.1.2 ∈ U := by
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hprevU _ (reachOf_trans hprev (reachOf_of_mem hez))
              · exact hprevU _ hprev
            have heIn : e ∈ zeroE ∩ inEdges U :=
              mem_inter.mpr ⟨hez, mem_filter.mpr ⟨mem_univ _, he1, he2⟩⟩
            exact reachOf_trans ih (Relation.ReflTransGen.single ⟨e, heIn, hend⟩)
        have hr : reachOf (zeroE ∩ inEdges U) u1 u2 :=
          hstay u1 u2 (reachOf_trans (reachOf_symm (mem_compOf.mp hu1)) (mem_compOf.mp hu2)) hu1
        obtain ⟨R, hRsub, hRodd⟩ := exists_path_oddVerts hr
        exact ⟨R, hRsub.trans inter_subset_right,
          fun e he => (mem_filter.mp (mem_inter.mp (hRsub he)).1).2, hRodd⟩
      have hdist_U : ∀ u ∈ U, dist u = dist v0 := by
        intro u hu
        obtain ⟨J0, hJ0_odd, hJ0_w⟩ := hdist_ex v0
        obtain ⟨R, _, hRw0, hRodd⟩ := hU_zero_path' v0 hv0_U u hu
        have hodd : oddVerts (symmDiff J0 R) = symmDiff T (xor2 r u) := by
          rw [oddVerts_symmDiff, hJ0_odd, hRodd, symmDiff_assoc, xor2_symmDiff_cancel]
        have hle1 : dist u ≤ dist v0 := by
          have := hdist_le u (symmDiff J0 R) hodd
          rw [wsum_symmDiff_zero w hRw0, hJ0_w] at this
          exact this
        have hle2 : dist v0 ≤ dist u := hv0_min u (mem_univ u)
        omega
      have hr_not_U : r ∉ U := by
        intro hrU
        have := hdist_U r hrU
        omega
      have hmin_disj_cut : ∀ J : Finset (Edge n),
          oddVerts J = symmDiff T (xor2 r v0) → (J ∩ cutEdges U).Nonempty →
          dist v0 < ∑ e ∈ J, w e := by
        intro J hJodd ⟨e, he⟩
        rcases mem_inter.mp he with ⟨heJ, hecut⟩
        have hepos : 1 ≤ w e := hU_cut_pos e hecut
        have hend : (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.2 ∈ U ∧ e.1.1 ∉ U) := (mem_filter.mp hecut).2
        have hdrop : ∀ u z : Fin n, u ∈ U → z ∉ U → xor2 e.1.1 e.1.2 = xor2 u z →
            dist v0 < ∑ f ∈ J, w f := by
          intro u z huU _ hxe
          obtain ⟨R, hRsub, hRw0, hRodd⟩ := hU_zero_path' v0 hv0_U u huU
          have heR : e ∉ R := fun h => by
            have := (mem_filter.mp (hRsub h)).2
            rcases hend with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact h2 this.2
            · exact h1 this.1
          let J' := symmDiff (symmDiff J R) {e}
          have hJ'_odd : oddVerts J' = symmDiff T (xor2 r z) := by
            dsimp only [J']
            rw [oddVerts_symmDiff, oddVerts_symmDiff, hJodd, hRodd, oddVerts_singleton, hxe,
              symmDiff_assoc, xor2_symmDiff_cancel, symmDiff_assoc, xor2_symmDiff_cancel]
          have heJR : e ∈ symmDiff J R := mem_symmDiff.mpr (Or.inl ⟨heJ, heR⟩)
          have hJ'_eq : J' = (symmDiff J R).erase e := by
            ext f; simp only [J', mem_symmDiff, mem_singleton, mem_erase]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨rfl, hnot⟩)
              · exact ⟨h2, h1⟩
              · exact absurd (mem_symmDiff.mp heJR) hnot
            · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
          have hJ'_w : ∑ f ∈ J', w f + w e = ∑ f ∈ J, w f := by
            rw [hJ'_eq, sum_erase_add _ w heJR, wsum_symmDiff_zero w hRw0]
          have hle_z : dist z ≤ ∑ f ∈ J', w f := hdist_le z J' hJ'_odd
          have hle_v0 : dist v0 ≤ dist z := hv0_min z (mem_univ z)
          omega
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdrop e.1.1 e.1.2 h1 h2 rfl
        · exact hdrop e.1.2 e.1.1 h1 h2 (by unfold xor2; rw [symmDiff_comm])
      obtain ⟨J0, hJ0_odd, hJ0_w⟩ := hdist_ex v0
      have hJ0_cut : J0 ∩ cutEdges U = ∅ := by
        by_contra hne
        have hlt := hmin_disj_cut J0 hJ0_odd (nonempty_iff_ne_empty.mpr hne)
        omega
      have hU_tcut : Odd (U ∩ T).card := by
        have hev : ¬ Odd (U ∩ symmDiff T (xor2 r v0)).card := by
          rw [← hJ0_odd, odd_inter_oddVerts_iff, hJ0_cut, card_empty]; simp
        have hEq : U ∩ symmDiff T (xor2 r v0) = symmDiff (U ∩ T) {v0} := by
          ext x
          simp only [xor2, mem_inter, mem_symmDiff, mem_singleton]
          by_cases hxU : x ∈ U
          · have hxr : x ≠ r := fun h => hr_not_U (h ▸ hxU)
            simp [hxU, hxr]
          · have hxv0 : x ≠ v0 := fun h => hxU (h ▸ hv0_U)
            simp [hxU, hxv0]
        rw [hEq, odd_card_symmDiff] at hev
        simp only [card_singleton] at hev
        have h1 : Odd 1 := odd_one
        tauto
      have hlower : ∀ d : ℕ, ∀ K : Finset (Edge n),
          oddVerts K = T → (K ∩ cutEdges U).card = d →
          τmin - 1 + d ≤ ∑ e ∈ K, w e :=
        lovasz_step_lower hpar (by omega) hτmin_le hv0_U hr_not_U hU_zero_path' hU_tcut hJ0_odd
          hJ0_cut (fun J hJ hne => hJ0_w.symm ▸ hmin_disj_cut J hJ hne)
      let w' : Edge n → ℕ := fun e => if e ∈ cutEdges U then w e - 1 else w e
      let col' : Fin n → Bool := fun v => if v ∈ U then !col v else col v
      have hW'_lt : ∑ e : Edge n, w' e < W := by
        have hcut_ne : (cutEdges U).Nonempty := by
          have hne : r ≠ v0 := fun h => hr_not_U (h ▸ hv0_U)
          refine ⟨mkEdge hne, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rcases mkEdge_ends hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2.symm ▸ hv0_U, h1.symm ▸ hr_not_U⟩
          · exact Or.inl ⟨h1.symm ▸ hv0_U, h2.symm ▸ hr_not_U⟩
        rcases hcut_ne with ⟨ec, hec⟩
        have hle : ∀ e : Edge n, w' e ≤ w e := fun e => by
          dsimp only [w']; split_ifs <;> omega
        have hlt_ec : w' ec < w ec := by
          have hpos := hU_cut_pos ec hec
          dsimp only [w']; simp [hec]; omega
        have hsum_lt : ∑ e : Edge n, w' e < ∑ e : Edge n, w e :=
          sum_lt_sum (fun e _ => hle e) ⟨ec, mem_univ ec, hlt_ec⟩
        omega
      have hpar' : ∀ e : Edge n, Odd (w' e) ↔ col' e.1.1 ≠ col' e.1.2 := by
        intro e
        dsimp only [w', col']
        by_cases hec : e ∈ cutEdges U
        · simp only [hec, ite_true]
          have hpos := hU_cut_pos e hec
          have h1 : Odd (w e - 1) ↔ ¬ Odd (w e) := by simp only [Nat.odd_iff]; omega
          rw [h1, hpar e]
          rcases (mem_filter.mp hec).2 with ⟨h1U, h2U⟩ | ⟨h2U, h1U⟩
          · simp only [h1U, h2U, ite_true, ite_false]
            cases col e.1.1 <;> cases col e.1.2 <;> decide
          · simp only [h1U, h2U, ite_true, ite_false]
            cases col e.1.1 <;> cases col e.1.2 <;> decide
        · simp only [hec, ite_false, hpar e]
          have hsame : e.1.1 ∈ U ↔ e.1.2 ∈ U := by
            constructor
            · intro h1; by_contra h2
              exact hec (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1, h2⟩⟩)
            · intro h2; by_contra h1
              exact hec (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2, h1⟩⟩)
          by_cases h1U : e.1.1 ∈ U
          · have h2U : e.1.2 ∈ U := hsame.mp h1U
            simp only [h1U, h2U, ite_true]
            cases col e.1.1 <;> cases col e.1.2 <;> decide
          · have h2U : e.1.2 ∉ U := fun h => h1U (hsame.mpr h)
            simp only [h1U, h2U, ite_false]
      have hτ' : ∀ K : Finset (Edge n), oddVerts K = T → τ - 1 ≤ ∑ e ∈ K, w' e := by
        intro K hKodd
        have hlow := hlower (K ∩ cutEdges U).card K hKodd rfl
        have hsum_w' : (∑ e ∈ K, w' e) + (K ∩ cutEdges U).card = ∑ e ∈ K, w e := by
          have h1 : ∀ e ∈ K, w' e + (if e ∈ cutEdges U then 1 else 0) = w e := by
            intro e _
            dsimp only [w']
            by_cases hc : e ∈ cutEdges U
            · have := hU_cut_pos e hc
              simp [hc]; omega
            · simp [hc]
          have h2 := sum_congr rfl h1
          rw [sum_add_distrib, sum_boole] at h2
          simpa [filter_mem_eq_inter] using h2
        omega
      obtain ⟨L', hL'len, hL'tcut, hL'pack⟩ :=
        ihW (∑ e : Edge n, w' e) hW'_lt T hT w' col' le_rfl hpar' (τ - 1) hτ'
      refine ⟨U :: L', by simp [hL'len]; omega, ?_, ?_⟩
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hVL'
        · exact hU_tcut
        · exact hL'tcut V hVL'
      · intro e
        rw [List.countP_cons]
        by_cases hec : e ∈ cutEdges U
        · have h1 := hL'pack e
          have hpos := hU_cut_pos e hec
          dsimp only [w'] at h1
          simp only [hec, decide_true, ite_true] at h1 ⊢
          omega
        · have h1 := hL'pack e
          dsimp only [w'] at h1
          simp only [hec, decide_false, ite_false, Bool.false_eq_true, add_zero] at h1 ⊢
          omega

private theorem tjoin_polyhedron {n : ℕ} (T : Finset (Fin n)) (hT : Even T.card)
    (c y : Edge n → ℝ) (hc0 : ∀ e, 0 ≤ c e) (hy0 : ∀ e, 0 ≤ y e)
    (hy_cut : ∀ U : Finset (Fin n), Odd (U ∩ T).card → 1 ≤ ∑ e ∈ cutEdges U, y e) :
    ∃ J : Finset (Edge n), oddVerts J = T ∧ ∑ e ∈ J, c e ≤ ∑ e : Edge n, c e * y e := by
  classical
  let tjoins : Finset (Finset (Edge n)) := univ.filter fun J => oddVerts J = T
  have htjoins_ne : tjoins.Nonempty := by
    obtain ⟨J, hJ⟩ := exists_tjoin_of_even hT
    exact ⟨J, mem_filter.mpr ⟨mem_univ _, hJ⟩⟩
  obtain ⟨Jopt, hJopt_m, hJopt_min⟩ := exists_min_image tjoins (fun J => ∑ e ∈ J, c e) htjoins_ne
  refine ⟨Jopt, (mem_filter.mp hJopt_m).2, ?_⟩
  by_contra hgt
  push Not at hgt
  let M : ℝ := ∑ e ∈ Jopt, c e
  let δ : ℝ := M - ∑ e : Edge n, c e * y e
  have hδ : 0 < δ := by dsimp only [δ, M]; linarith
  obtain ⟨D, hD⟩ := exists_nat_gt ((∑ e : Edge n, y e) / δ)
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have h0 : 0 ≤ (∑ e : Edge n, y e) / δ := div_nonneg (sum_nonneg fun e _ => hy0 e) (le_of_lt hδ)
    linarith
  let w : Edge n → ℕ := fun e => 2 * Nat.ceil ((D : ℝ) * c e)
  have hpar : ∀ e : Edge n, Odd (w e) ↔ (false : Bool) ≠ false := by
    intro e
    simp only [ne_eq, not_true_eq_false, iff_false, Nat.not_odd_iff_even]
    exact even_two_mul _
  let wSet := tjoins.image fun J => ∑ e ∈ J, w e
  let τ : ℕ := wSet.min' (htjoins_ne.image _)
  have hτ_le : ∀ J : Finset (Edge n), oddVerts J = T → τ ≤ ∑ e ∈ J, w e := fun J hJ =>
    min'_le wSet _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hJ⟩))
  obtain ⟨Jw, hJw_m, hJw_eq⟩ := mem_image.mp (min'_mem wSet (htjoins_ne.image _))
  have hτ_ge_M : 2 * (D : ℝ) * M ≤ (τ : ℝ) := by
    have h1 : M ≤ ∑ e ∈ Jw, c e := hJopt_min Jw hJw_m
    have h2 : 2 * (D : ℝ) * ∑ e ∈ Jw, c e ≤ ∑ e ∈ Jw, (w e : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      dsimp only [w]
      push_cast
      have hceil : (D : ℝ) * c e ≤ (Nat.ceil ((D : ℝ) * c e) : ℝ) := Nat.le_ceil _
      linarith
    have h3 : (τ : ℝ) = ∑ e ∈ Jw, (w e : ℝ) := by
      dsimp only [τ]; rw [← hJw_eq, Nat.cast_sum]
    have h2D : 0 ≤ 2 * (D : ℝ) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h1 h2D
    linarith
  obtain ⟨L, hLlen, hLtcut, hLpack⟩ :=
    lovasz_tcut_packing (∑ e : Edge n, w e) T hT w (fun _ => false) le_rfl hpar τ hτ_le
  have hτ_le_wy : (τ : ℝ) ≤ ∑ e : Edge n, (w e : ℝ) * y e := by
    have hstep1 : (L.length : ℝ) ≤ (L.map fun U => ∑ e ∈ cutEdges U, y e).sum := by
      clear hLlen hLpack hτ_ge_M hτ_le
      induction L with
      | nil => simp
      | cons U tl ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have h1 := hy_cut U (hLtcut U List.mem_cons_self)
        have h2 := ih fun V hV => hLtcut V (List.mem_cons_of_mem U hV)
        linarith
    have hstep2 : (L.map fun U => ∑ e ∈ cutEdges U, y e).sum =
        ∑ e : Edge n, ((L.countP fun U => decide (e ∈ cutEdges U) : ℕ) : ℝ) * y e := by
      clear hstep1 hLlen hLtcut hLpack hτ_ge_M hτ_le
      induction L with
      | nil => simp
      | cons U tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hUsum : ∑ e ∈ cutEdges U, y e =
            ∑ e : Edge n, (if e ∈ cutEdges U then (1 : ℝ) else 0) * y e := by
          have hflt : (univ.filter fun e : Edge n => e ∈ cutEdges U) = cutEdges U := by
            ext e; simp
          conv_lhs => rw [← hflt]
          rw [sum_filter]
          refine sum_congr rfl fun e _ => ?_
          by_cases he : e ∈ cutEdges U <;> simp [he]
        rw [hUsum, ← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [List.countP_cons]
        by_cases he : e ∈ cutEdges U <;> simp [he]
        ring
    have hstep3 : ∑ e : Edge n, ((L.countP fun U => decide (e ∈ cutEdges U) : ℕ) : ℝ) * y e ≤
        ∑ e : Edge n, (w e : ℝ) * y e := by
      refine sum_le_sum fun e _ => ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLpack e) (hy0 e)
    rw [← hLlen]
    linarith
  have hwy_le : ∑ e : Edge n, (w e : ℝ) * y e ≤
      2 * (D : ℝ) * (∑ e : Edge n, c e * y e) + 2 * (∑ e : Edge n, y e) := by
    have h1 : ∀ e : Edge n, (w e : ℝ) * y e ≤ 2 * (D : ℝ) * (c e * y e) + 2 * y e := by
      intro e
      dsimp only [w]
      push_cast
      have hceil_lt : (Nat.ceil ((D : ℝ) * c e) : ℝ) < (D : ℝ) * c e + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hDpos) (hc0 e))
      have h2 : 2 * (Nat.ceil ((D : ℝ) * c e) : ℝ) ≤ 2 * ((D : ℝ) * c e + 1) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (hy0 e)
      linarith
    calc
      ∑ e : Edge n, (w e : ℝ) * y e
          ≤ ∑ e : Edge n, (2 * (D : ℝ) * (c e * y e) + 2 * y e) := sum_le_sum fun e _ => h1 e
      _ = 2 * (D : ℝ) * (∑ e : Edge n, c e * y e) + 2 * (∑ e : Edge n, y e) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hDmul : ∑ e : Edge n, y e < (D : ℝ) * δ := (div_lt_iff₀ hδ).mp hD
  dsimp only [δ] at hDmul
  linarith

end TJoinPolyhedron

section EulerianAndReconnection

open Boundless.Problems.Curated.PathTSPIntegralityRatio

private def walkEdges {n : ℕ} : List (Fin n) → Edge n → ℕ
  | [], _ => 0
  | [_], _ => 0
  | u :: v :: tl, e =>
    (if (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) then 1 else 0) +
      walkEdges (v :: tl) e

private def walkCost {n : ℕ} (c : Fin n → Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | u :: v :: tl => c u v + walkCost c (v :: tl)

private def isWalk {n : ℕ} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: tl => u ≠ v ∧ isWalk (v :: tl)

private lemma walkEdges_cons_cons {n : ℕ} {u v : Fin n} (huv : u ≠ v) (tl : List (Fin n))
    (e : Edge n) :
    walkEdges (u :: v :: tl) e = (if e = mkEdge huv then 1 else 0) + walkEdges (v :: tl) e := by
  change (if (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) then 1 else 0) +
      walkEdges (v :: tl) e =
    (if e = mkEdge huv then 1 else 0) + walkEdges (v :: tl) e
  congr 1
  have hiff : ((e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)) ↔ e = mkEdge huv := by
    constructor
    · intro h
      have h1 := mkEdge_ends huv
      apply Subtype.ext
      rcases h with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h1 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
      · have hlt1 : e.1.1 < e.1.2 := e.2
        have hlt2 : (mkEdge huv).1.1 < (mkEdge huv).1.2 := (mkEdge huv).2
        rw [h11, h12] at hlt1; rw [h21, h22] at hlt2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · have hlt1 : e.1.1 < e.1.2 := e.2
        have hlt2 : (mkEdge huv).1.1 < (mkEdge huv).1.2 := (mkEdge huv).2
        rw [h11, h12] at hlt1; rw [h21, h22] at hlt2
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
    · rintro rfl; exact mkEdge_ends huv
  simp only [hiff]

private lemma walkCost_eq_sum_walkEdges {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, c i j = c j i) :
    ∀ w : List (Fin n), isWalk w →
      walkCost c w = ∑ e : Edge n, (walkEdges w e : ℝ) * c e.1.1 e.1.2 := by
  intro w
  induction w with
  | nil => intro _; simp [walkCost, walkEdges]
  | cons u tl ih =>
    cases tl with
    | nil => intro _; simp [walkCost, walkEdges]
    | cons v tl' =>
      intro hch
      have huv : u ≠ v := hch.1
      have hch' : isWalk (v :: tl') := hch.2
      unfold walkCost
      rw [ih hch']
      have hterm : ∀ e : Edge n, (walkEdges (u :: v :: tl') e : ℝ) * c e.1.1 e.1.2 =
          (if e = mkEdge huv then c e.1.1 e.1.2 else 0) +
          (walkEdges (v :: tl') e : ℝ) * c e.1.1 e.1.2 := by
        intro e
        rw [walkEdges_cons_cons huv tl' e]
        by_cases he : e = mkEdge huv <;> simp [he]
        ring
      simp_rw [hterm]
      rw [sum_add_distrib, sum_ite_eq']
      simp only [mem_univ, ite_true]
      congr 1
      rcases mkEdge_ends huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, hsym]

private lemma sum_walkEdges_eq_length_sub_one {n : ℕ} :
    ∀ w : List (Fin n), w ≠ [] → isWalk w →
      ∑ e : Edge n, walkEdges w e = w.length - 1 := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons u tl ih =>
    cases tl with
    | nil => intro _ _; simp [walkEdges]
    | cons v tl' =>
      intro _ hch
      have huv : u ≠ v := hch.1
      have hch' : isWalk (v :: tl') := hch.2
      simp_rw [walkEdges_cons_cons huv tl']
      rw [sum_add_distrib, sum_ite_eq', ih (List.cons_ne_nil _ _) hch']
      simp; omega

private lemma xor2_step {n : ℕ} {a a' b v : Fin n} (haa' : a ≠ a') :
    v ∈ xor2 a' b ↔ ((v = a ∨ v = a') ↔ v ∉ xor2 a b) := by
  simp only [xor2, mem_symmDiff, mem_singleton]
  rcases eq_or_ne v a with rfl | hva
  · rcases eq_or_ne v b with rfl | hvb
    · simp [haa']
    · simp [haa', hvb]
  · rcases eq_or_ne v a' with rfl | hva'
    · rcases eq_or_ne v b with rfl | hvb
      · simp [hva]
      · simp [hva, hvb]
    · rcases eq_or_ne v b with rfl | hvb
      · simp [hva, hva']
      · simp [hva, hva', hvb]

private lemma walkEdges_deg_parity {n : ℕ} :
    ∀ w : List (Fin n), ∀ hw : w ≠ [], isWalk w →
      ∀ x : Fin n, Odd (∑ e ∈ incEdges x, walkEdges w e) ↔ x ∈ xor2 (w.head hw) (w.getLast hw) := by
  intro w
  induction w with
  | nil => intro hw; exact absurd rfl hw
  | cons u tl ih =>
    cases tl with
    | nil =>
      intro _ _ x
      simp [walkEdges, xor2]
    | cons v tl' =>
      intro _ hch x
      have huv : u ≠ v := hch.1
      have hch' : isWalk (v :: tl') := hch.2
      simp_rw [walkEdges_cons_cons huv tl']
      rw [sum_add_distrib]
      have hinc : ∑ e ∈ incEdges x, (if e = mkEdge huv then 1 else 0) =
          if x = u ∨ x = v then 1 else 0 := by
        rw [sum_ite_eq']
        have hmem : mkEdge huv ∈ incEdges x ↔ x = u ∨ x = v := by
          simp only [incEdges, mem_filter, mem_univ, true_and]
          rcases mkEdge_ends huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact ⟨fun h => by tauto, fun h => by tauto⟩
          · rw [h1, h2]; exact ⟨fun h => by tauto, fun h => by tauto⟩
        by_cases hx : x = u ∨ x = v
        · simp [hx, hmem.mpr hx]
        · simp [hx, mt hmem.mp hx]
      rw [hinc]
      have hih := ih (List.cons_ne_nil v tl') hch' x
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil v tl')] at hih ⊢
      have hxor : x ∈ xor2 u ((v :: tl').getLast (List.cons_ne_nil v tl')) ↔
          ((x = u ∨ x = v) ↔ x ∉ xor2 v ((v :: tl').getLast (List.cons_ne_nil v tl'))) := by
        have h := xor2_step (a := v) (a' := u)
          (b := (v :: tl').getLast (List.cons_ne_nil v tl')) (v := x) huv.symm
        simpa [or_comm] using h
      rw [hxor, ← hih]
      by_cases hx : x = u ∨ x = v
      · simp only [hx, ite_true, true_iff, Nat.odd_iff]; omega
      · simp only [hx, ite_false, zero_add, false_iff, not_not]

private lemma walkEdges_pos_endpoints_mem {n : ℕ} :
    ∀ w : List (Fin n), ∀ e : Edge n, 0 < walkEdges w e → e.1.1 ∈ w ∧ e.1.2 ∈ w := by
  intro w
  induction w with
  | nil => intro e h; simp [walkEdges] at h
  | cons u tl ih =>
    cases tl with
    | nil => intro e h; simp [walkEdges] at h
    | cons v tl' =>
      intro e h
      unfold walkEdges at h
      split_ifs at h with hend
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ List.mem_cons_self, h2 ▸ List.mem_cons_of_mem u List.mem_cons_self⟩
        · exact ⟨h1 ▸ List.mem_cons_of_mem u List.mem_cons_self, h2 ▸ List.mem_cons_self⟩
      · have h' : 0 < walkEdges (v :: tl') e := by omega
        rcases ih e h' with ⟨h1, h2⟩
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

private lemma isWalk_append {n : ℕ} {L1 L2 : List (Fin n)} (h1 : isWalk L1) (h2 : isWalk L2)
    (hjoin : ∀ h1ne : L1 ≠ [], ∀ h2ne : L2 ≠ [], L1.getLast h1ne ≠ L2.head h2ne) :
    isWalk (L1 ++ L2) := by
  induction L1 with
  | nil => simpa using h2
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases L2 with
      | nil => exact trivial
      | cons b tl2 =>
        exact ⟨hjoin (List.cons_ne_nil a []) (List.cons_ne_nil b tl2), h2⟩
    | cons b tl' =>
      refine ⟨h1.1, ih h1.2 fun _ h2ne => ?_⟩
      have := hjoin (List.cons_ne_nil a (b :: tl')) h2ne
      simpa using this

private lemma walk_splice {n : ℕ} (pref suff : List (Fin n)) (u : Fin n) (w2 : List (Fin n))
    (hw2 : w2 ≠ []) (hw1ch : isWalk (pref ++ u :: suff))
    (hw2ch : isWalk w2) (hw2h : w2.head hw2 = u) (hw2l : w2.getLast hw2 = u) :
    let wnew := pref ++ w2 ++ suff
    ∃ hnew : wnew ≠ [],
      isWalk wnew ∧
      wnew.head hnew = (pref ++ u :: suff).head (by simp) ∧
      wnew.getLast hnew = (pref ++ u :: suff).getLast (by simp) ∧
      wnew.length + 1 = (pref ++ u :: suff).length + w2.length ∧
      (∀ e : Edge n, walkEdges wnew e = walkEdges (pref ++ u :: suff) e + walkEdges w2 e) := by
  induction pref with
  | nil =>
    simp only [List.nil_append]
    have hnew : w2 ++ suff ≠ [] := List.append_ne_nil_of_left_ne_nil hw2 _
    refine ⟨hnew, ?_, ?_, ?_, by simp; omega, fun e => ?_⟩
    · cases suff with
      | nil => simpa using hw2ch
      | cons v tl =>
        exact isWalk_append hw2ch hw1ch.2 fun _ _ => hw2l.symm ▸ hw1ch.1
    · rw [List.head_append_of_ne_nil hw2, hw2h]; rfl
    · cases suff with
      | nil => simp [hw2l]
      | cons v tl =>
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v tl)]
        simp
    · cases w2 with
      | nil => exact absurd rfl hw2
      | cons a tl2 =>
        have hau : a = u := by simpa using hw2h
        subst hau
        have hwalk_app : ∀ L : List (Fin n), ∀ hL : L ≠ [],
            walkEdges (L ++ suff) e =
              walkEdges L e + walkEdges (L.getLast hL :: suff) e := by
          intro L
          induction L with
          | nil => intro h; exact absurd rfl h
          | cons x L' ihL =>
            cases L' with
            | nil => intro _; simp [walkEdges]
            | cons y L'' =>
              intro _
              have h1 : walkEdges ((x :: y :: L'') ++ suff) e =
                  (if (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) then 1 else 0) +
                    walkEdges ((y :: L'') ++ suff) e := rfl
              have h2 : walkEdges (x :: y :: L'') e =
                  (if (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) then 1 else 0) +
                    walkEdges (y :: L'') e := rfl
              rw [h1, h2, ihL (List.cons_ne_nil y L'')]
              simp only [List.getLast_cons (List.cons_ne_nil y L'')]
              omega
        rw [hwalk_app (a :: tl2) (List.cons_ne_nil a tl2), hw2l]
        omega
  | cons a pref' ih =>
    have hw1ch' : isWalk (pref' ++ u :: suff) := by
      cases pref' with
      | nil => exact hw1ch.2
      | cons _ _ => exact hw1ch.2
    obtain ⟨hnew', hch', hh', hl', hlen', he'⟩ := ih hw1ch'
    have hnew : (a :: pref') ++ w2 ++ suff ≠ [] := List.cons_ne_nil _ _
    have hhead_eq : ((pref' ++ w2) ++ suff).head hnew' = (pref' ++ u :: suff).head (by simp) := hh'
    refine ⟨hnew, ?_, ?_, ?_, by simp at hlen' ⊢; omega, fun e => ?_⟩
    · change isWalk (a :: (pref' ++ w2 ++ suff))
      have ha_ne : a ≠ (pref' ++ u :: suff).head (by simp) := by
        cases pref' with
        | nil => exact hw1ch.1
        | cons _ _ => exact hw1ch.1
      have hcons_walk : ∀ (x : Fin n) (L : List (Fin n)) (hL : L ≠ []),
          x ≠ L.head hL → isWalk L → isWalk (x :: L) := by
        intro x L hL hne hL'
        cases L with
        | nil => exact absurd rfl hL
        | cons y tl => exact ⟨hne, hL'⟩
      exact hcons_walk a _ hnew' (hhead_eq.symm ▸ ha_ne) hch'
    · simp
    · change (a :: (pref' ++ w2 ++ suff)).getLast hnew = (a :: (pref' ++ u :: suff)).getLast _
      rw [List.getLast_cons hnew', List.getLast_cons (by simp)]
      exact hl'
    · have hcons : ∀ (x : Fin n) (L : List (Fin n)) (hL : L ≠ []),
          walkEdges (x :: L) e =
            (if (e.1.1 = x ∧ e.1.2 = L.head hL) ∨ (e.1.1 = L.head hL ∧ e.1.2 = x) then 1 else 0) +
              walkEdges L e := by
        intro x L hL
        cases L with
        | nil => exact absurd rfl hL
        | cons y L' => rfl
      change walkEdges (a :: (pref' ++ w2 ++ suff)) e =
        walkEdges (a :: (pref' ++ u :: suff)) e + walkEdges w2 e
      rw [hcons a _ hnew', hcons a _ (by simp), hhead_eq, he' e]
      omega

private lemma exists_trail_of_parity {n : ℕ} :
    ∀ S : ℕ, ∀ (M : Edge n → ℕ) (a b : Fin n),
      (∑ e : Edge n, M e) ≤ S →
      (∀ v : Fin n, Odd (∑ e ∈ incEdges v, M e) ↔ v ∈ xor2 a b) →
      ∃ w : List (Fin n), ∃ hw : w ≠ [],
        isWalk w ∧ w.head hw = a ∧ w.getLast hw = b ∧
        (∀ e : Edge n, walkEdges w e ≤ M e) ∧
        (0 < ∑ e ∈ incEdges a, M e → 2 ≤ w.length) := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ihS =>
    intro M a b hS hpar
    by_cases hpos : 0 < ∑ e ∈ incEdges a, M e
    · have hex_e : ∃ e0 ∈ incEdges a, 0 < M e0 := by
        by_contra hno
        push Not at hno
        have hz : ∑ e ∈ incEdges a, M e = 0 := sum_eq_zero fun e he => Nat.le_zero.mp (hno e he)
        omega
      rcases hex_e with ⟨e0, he0inc, he0pos⟩
      let a' : Fin n := if e0.1.1 = a then e0.1.2 else e0.1.1
      have haa' : a ≠ a' := by
        have hne : e0.1.1 ≠ e0.1.2 := ne_of_lt e0.2
        have hor := (mem_filter.mp he0inc).2
        dsimp only [a']
        split_ifs with h1
        · exact h1 ▸ hne
        · rcases hor with h1' | h2'
          · exact absurd h1' h1
          · exact h2' ▸ hne.symm
      have he0_eq : e0 = mkEdge haa' := by
        have hmk := mkEdge_ends haa'
        have hor := (mem_filter.mp he0inc).2
        have h12 : (e0.1.1 = a ∧ e0.1.2 = a') ∨ (e0.1.1 = a' ∧ e0.1.2 = a) := by
          dsimp only [a']
          split_ifs with h1
          · exact Or.inl ⟨h1, rfl⟩
          · rcases hor with h1' | h2'
            · exact absurd h1' h1
            · exact Or.inr ⟨rfl, h2'⟩
        apply Subtype.ext
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmk with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
        · have hl1 := e0.2; have hl2 := (mkEdge haa').2
          rw [h1, h2] at hl1; rw [h3, h4] at hl2
          exact absurd (lt_trans hl1 hl2) (lt_irrefl _)
        · have hl1 := e0.2; have hl2 := (mkEdge haa').2
          rw [h1, h2] at hl1; rw [h3, h4] at hl2
          exact absurd (lt_trans hl1 hl2) (lt_irrefl _)
        · exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
      let M' : Edge n → ℕ := fun e => if e = e0 then M e - 1 else M e
      have hS' : ∑ e : Edge n, M' e < S := by
        have hlt : ∑ e : Edge n, M' e < ∑ e : Edge n, M e := by
          refine sum_lt_sum (fun e _ => ?_) ⟨e0, mem_univ e0, ?_⟩
          · dsimp only [M']; split_ifs <;> omega
          · dsimp only [M']; simp; omega
        omega
      have hpar' : ∀ v : Fin n, Odd (∑ e ∈ incEdges v, M' e) ↔ v ∈ xor2 a' b := by
        intro v
        have hdeg : ∑ e ∈ incEdges v, M' e + (if e0 ∈ incEdges v then 1 else 0) =
            ∑ e ∈ incEdges v, M e := by
          have h1 : ∀ e ∈ incEdges v, M' e + (if e = e0 then 1 else 0) = M e := by
            intro e _
            dsimp only [M']
            by_cases he : e = e0
            · subst he; simp; omega
            · simp [he]
          have h2 := sum_congr rfl h1
          rw [sum_add_distrib, sum_ite_eq'] at h2
          exact h2
        have hinc_iff : e0 ∈ incEdges v ↔ v = a ∨ v = a' := by
          simp only [incEdges, mem_filter, mem_univ, true_and]
          rw [he0_eq]
          rcases mkEdge_ends haa' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
        have hxor : v ∈ xor2 a' b ↔ ((v = a ∨ v = a') ↔ v ∉ xor2 a b) :=
          xor2_step haa'
        rw [hxor, ← hpar v]
        by_cases hv : v = a ∨ v = a'
        · have hm : e0 ∈ incEdges v := hinc_iff.mpr hv
          simp only [hm, ite_true] at hdeg
          simp only [hv, true_iff, Nat.odd_iff]
          omega
        · have hm : e0 ∉ incEdges v := mt hinc_iff.mp hv
          simp only [hm, ite_false, add_zero] at hdeg
          rw [hdeg]
          simp [hv]
      obtain ⟨w', hw', hw'ch, hw'h, hw'l, hw'le, _⟩ :=
        ihS (∑ e : Edge n, M' e) hS' M' a' b le_rfl hpar'
      refine ⟨a :: w', List.cons_ne_nil a w', ?_, rfl, ?_, ?_, ?_⟩
      · cases w' with
        | nil => exact absurd rfl hw'
        | cons x tl' =>
          have hxa' : x = a' := by simpa using hw'h
          subst hxa'
          exact ⟨haa', hw'ch⟩
      · rw [List.getLast_cons hw']; exact hw'l
      · intro e
        cases w' with
        | nil => exact absurd rfl hw'
        | cons x tl' =>
          have hxa' : x = a' := by simpa using hw'h
          subst hxa'
          rw [walkEdges_cons_cons haa' tl' e, ← he0_eq]
          have hle' := hw'le e
          dsimp only [M'] at hle'
          by_cases he : e = e0
          · subst he; simp at hle' ⊢; omega
          · simp [he] at hle' ⊢; exact hle'
      · intro _
        cases w' with
        | nil => exact absurd rfl hw'
        | cons _ _ => simp
    · have hab : a = b := by
        by_contra hne
        have hodd : Odd (∑ e ∈ incEdges a, M e) := (hpar a).mpr (by
          simp [xor2, mem_symmDiff, mem_singleton, hne])
        rcases hodd with ⟨k, hk⟩
        omega
      subst hab
      exact ⟨[a], List.cons_ne_nil _ _, trivial, rfl, rfl,
        fun _ => Nat.zero_le _, fun hp => absurd hp hpos⟩

private lemma exists_eulerian_walk {n : ℕ} (hn : 2 ≤ n) {s t : Fin n} (hst : s ≠ t)
    (mult : Edge n → ℕ) (hconn : Connected (univ.filter fun e => 0 < mult e))
    (hpar : ∀ v : Fin n, Odd (∑ e ∈ incEdges v, mult e) ↔ v = s ∨ v = t) :
    ∃ w : List (Fin n), ∃ hw : w ≠ [],
      isWalk w ∧ w.head hw = s ∧ w.getLast hw = t ∧
      (∀ v : Fin n, v ∈ w) ∧
      (∀ e : Edge n, walkEdges w e = mult e) := by
  classical
  have hpar_xor : ∀ v : Fin n, Odd (∑ e ∈ incEdges v, mult e) ↔ v ∈ xor2 s t := by
    intro v
    rw [hpar v]
    simp only [xor2, mem_symmDiff, mem_singleton]
    by_cases hvs : v = s
    · subst hvs; simp [hst]
    · by_cases hvt : v = t
      · subst hvt; simp [hvs]
      · simp [hvs, hvt]
  let Valid (w : List (Fin n)) : Prop :=
    ∃ hw : w ≠ [], isWalk w ∧ w.head hw = s ∧ w.getLast hw = t ∧
      ∀ e : Edge n, walkEdges w e ≤ mult e
  have hvalid_len : ∀ w, Valid w → w.length ≤ (∑ e : Edge n, mult e) + 1 := by
    rintro w ⟨hw, hch, _, _, hle⟩
    have hsum := sum_walkEdges_eq_length_sub_one w hw hch
    have hsum_le : ∑ e : Edge n, walkEdges w e ≤ ∑ e : Edge n, mult e :=
      sum_le_sum fun e _ => hle e
    have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
    omega
  let N := (∑ e : Edge n, mult e) + 1
  let lens : Finset ℕ := (range (N + 1)).filter fun k => ∃ w, Valid w ∧ w.length = k
  have hlens_ne : lens.Nonempty := by
    obtain ⟨w0, hw0, hw0ch, hw0h, hw0l, hw0le, _⟩ :=
      exists_trail_of_parity (∑ e : Edge n, mult e) mult s t le_rfl hpar_xor
    have hv0 : Valid w0 := ⟨hw0, hw0ch, hw0h, hw0l, hw0le⟩
    exact ⟨w0.length, mem_filter.mpr ⟨mem_range.mpr (by have := hvalid_len w0 hv0; omega),
      w0, hv0, rfl⟩⟩
  let lmax := lens.max' hlens_ne
  obtain ⟨w, hw_val, hw_len⟩ := (mem_filter.mp (max'_mem lens hlens_ne)).2
  rcases hw_val with ⟨hw, hwch, hwh, hwl, hwle⟩
  have hmax_len : ∀ w', Valid w' → w'.length ≤ w.length := fun w' hw' => by
    rw [hw_len]
    exact le_max' lens w'.length
      (mem_filter.mpr ⟨mem_range.mpr (by have := hvalid_len w' hw'; omega), w', hw', rfl⟩)
  have hweq : ∀ e : Edge n, walkEdges w e = mult e := by
    let rem : Edge n → ℕ := fun e => mult e - walkEdges w e
    have hrem_zero : ∀ e : Edge n, rem e = 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨e1, he1ne⟩
      have he1pos : 0 < rem e1 := Nat.pos_of_ne_zero he1ne
      have hex_u : ∃ u ∈ w, 0 < ∑ e ∈ incEdges u, rem e := by
        by_contra hno
        push Not at hno
        have hzero_on_w : ∀ u ∈ w, ∀ e ∈ incEdges u, rem e = 0 := by
          intro u hu e he
          have h0 : ∑ f ∈ incEdges u, rem f = 0 := Nat.le_zero.mp (hno u hu)
          exact (sum_eq_zero_iff.mp h0) e he
        have hv0_not : e1.1.1 ∉ w := fun hm =>
          Nat.ne_of_gt he1pos (hzero_on_w e1.1.1 hm e1 (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩))
        have hs_in : s ∈ w := hwh ▸ List.head_mem hw
        have hr := hconn s e1.1.1
        have hcross : ∀ x y, reachOf (univ.filter fun e => 0 < mult e) x y →
            x ∈ w → y ∉ w →
            ∃ e : Edge n, 0 < mult e ∧ ((e.1.1 ∈ w ∧ e.1.2 ∉ w) ∨ (e.1.2 ∈ w ∧ e.1.1 ∉ w)) := by
          intro x y hxy hx hy
          induction hxy with
          | refl => exact absurd hx hy
          | @tail y1 y2 _ hab ih =>
            by_cases hy1 : y1 ∈ w
            · rcases hab with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨e, (mem_filter.mp he).2, Or.inl ⟨hy1, hy⟩⟩
              · exact ⟨e, (mem_filter.mp he).2, Or.inr ⟨hy1, hy⟩⟩
            · exact ih hy1
        obtain ⟨e2, he2pos, he2ends⟩ := hcross s e1.1.1 hr hs_in hv0_not
        have he2w0 : walkEdges w e2 = 0 := by
          by_contra hne0
          have := walkEdges_pos_endpoints_mem w e2 (Nat.pos_of_ne_zero hne0)
          rcases he2ends with ⟨_, h2⟩ | ⟨_, h1⟩
          · exact h2 this.2
          · exact h1 this.1
        have he2rem : 0 < rem e2 := by dsimp only [rem]; omega
        rcases he2ends with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Nat.ne_of_gt he2rem
            (hzero_on_w e2.1.1 h1 e2 (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩))
        · exact Nat.ne_of_gt he2rem
            (hzero_on_w e2.1.2 h2 e2 (mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩))
      rcases hex_u with ⟨u, huw, hupos⟩
      have hrem_par : ∀ v : Fin n, Odd (∑ e ∈ incEdges v, rem e) ↔ v ∈ xor2 u u := by
        intro v
        have hsum_add : (∑ e ∈ incEdges v, rem e) + (∑ e ∈ incEdges v, walkEdges w e) =
            ∑ e ∈ incEdges v, mult e := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          dsimp only [rem]; have := hwle e; omega
        have hwp := walkEdges_deg_parity w hw hwch v
        rw [hwh, hwl] at hwp
        have hmp := hpar_xor v
        have hux : v ∉ xor2 u u := by simp [xor2]
        have hmod : (∑ e ∈ incEdges v, walkEdges w e) % 2 = (∑ e ∈ incEdges v, mult e) % 2 := by
          have hiff : (∑ e ∈ incEdges v, walkEdges w e) % 2 = 1 ↔
              (∑ e ∈ incEdges v, mult e) % 2 = 1 := by
            rw [← Nat.odd_iff, ← Nat.odd_iff, hwp, ← hmp]
          omega
        simp only [hux, iff_false, Nat.odd_iff]
        omega
      obtain ⟨w2, hw2, hw2ch, hw2h, hw2l, hw2le, hw2len⟩ :=
        exists_trail_of_parity (∑ e : Edge n, rem e) rem u u le_rfl hrem_par
      have hw2_ge2 : 2 ≤ w2.length := hw2len hupos
      obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem huw
      have hw1ch : isWalk (pref ++ u :: suff) := hsplit ▸ hwch
      obtain ⟨hnew, hnewch, hnewh, hnewl, hnewlen, hnewe⟩ :=
        walk_splice pref suff u w2 hw2 hw1ch hw2ch hw2h hw2l
      have hval_new : Valid (pref ++ w2 ++ suff) := by
        refine ⟨hnew, hnewch, ?_, ?_, fun e => ?_⟩
        · rw [hnewh]; simpa [← hsplit] using hwh
        · rw [hnewl]; simpa [← hsplit] using hwl
        · rw [hnewe e, ← hsplit]
          have h1 := hwle e
          have h2 := hw2le e
          dsimp only [rem] at h2
          omega
      have hle_max := hmax_len _ hval_new
      rw [← hsplit] at hnewlen
      omega
    intro e
    have h1 := hwle e
    have h2 := hrem_zero e
    dsimp only [rem] at h2
    omega
  refine ⟨w, hw, hwch, hwh, hwl, fun v => ?_, hweq⟩
  have hex_other : ∃ v' : Fin n, v' ≠ v := by
    by_cases hv0 : v = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val (h.trans hv0); simp at this
    · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
  rcases hex_other with ⟨v', hv'ne⟩
  have hr := hconn v' v
  cases hr with
  | refl => exact absurd rfl hv'ne
  | tail _ hab =>
    rcases hab with ⟨e, he, hend⟩
    have hpos : 0 < walkEdges w e := by rw [hweq e]; exact (mem_filter.mp he).2
    have hm := walkEdges_pos_endpoints_mem w e hpos
    rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hm.2
    · exact hm.1

private lemma walkCost_eraseIdx_le {n : ℕ} {c : Fin n → Fin n → ℝ} (hc : IsMetric c) :
    ∀ k : ℕ, ∀ w : List (Fin n), 0 < k → k + 1 < w.length →
      walkCost c (w.eraseIdx k) ≤ walkCost c w := by
  intro k
  induction k with
  | zero => intro _ h0; omega
  | succ k ih =>
    intro w _ hklt
    cases k with
    | zero =>
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, tl⟩⟩⟩ <;> simp at hklt
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons, walkCost]
      linarith [hc.2.2.2 a b d]
    | succ k' =>
      rcases w with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp at hklt
      simp only [List.eraseIdx_cons_succ]
      change c a b + walkCost c (b :: tl.eraseIdx k') ≤ c a b + walkCost c (b :: tl)
      have hih := ih (b :: tl) (Nat.succ_pos k') (by simp; omega)
      simp only [List.eraseIdx_cons_succ] at hih
      linarith

private lemma walk_shortcut_to_perm {m : ℕ} {c : Fin (m + 2) → Fin (m + 2) → ℝ} (hc : IsMetric c)
    {s t : Fin (m + 2)} (hst : s ≠ t) (w : List (Fin (m + 2))) (hw : w ≠ [])
    (hwh : w.head hw = s) (hwl : w.getLast hw = t) (hcov : ∀ v : Fin (m + 2), v ∈ w) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = s ∧ σ (Fin.last (m + 1)) = t ∧
      pathCost c σ ≤ walkCost c w := by
  have haux : ∀ L : ℕ, ∀ w : List (Fin (m + 2)), w.length ≤ L →
      ∀ hw : w ≠ [], w.head hw = s → w.getLast hw = t → (∀ v : Fin (m + 2), v ∈ w) →
      ∃ p : List (Fin (m + 2)), ∃ hp : p ≠ [],
        p.Nodup ∧ p.head hp = s ∧ p.getLast hp = t ∧ (∀ v, v ∈ p) ∧
        walkCost c p ≤ walkCost c w := by
    intro L
    induction L with
    | zero =>
      intro w hL hw
      exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)) hw
    | succ L ih =>
      intro w hL hw hwh hwl hcov
      by_cases hnd : w.Nodup
      · exact ⟨w, hw, hnd, hwh, hwl, hcov, le_rfl⟩
      · have hex_dup : ∃ i j : ℕ, ∃ hi : i < w.length, ∃ hj : j < w.length,
            i < j ∧ w[i]'hi = w[j]'hj := by
          rw [List.nodup_iff_injective_getElem] at hnd
          unfold Function.Injective at hnd
          push Not at hnd
          rcases hnd with ⟨i, j, heq, hne⟩
          have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact ⟨i.1, j.1, i.2, j.2, hlt, heq⟩
          · exact ⟨j.1, i.1, j.2, i.2, hgt, heq.symm⟩
        rcases hex_dup with ⟨i, j, hi, hj, hij, heq⟩
        let k := if 0 < i then i else j
        have hk_pos : 0 < k := by dsimp only [k]; split_ifs <;> omega
        have hk_lt : k + 1 < w.length := by
          dsimp only [k]
          split_ifs with hi0
          · omega
          · have hi_eq : i = 0 := by omega
            by_contra hge
            have hj_last : j = w.length - 1 := by omega
            have h0s : w[0]'(by omega) = s := by rw [← List.head_eq_getElem hw]; exact hwh
            have hlt_t : w[w.length - 1]'(by omega) = t := by
              rw [← List.getLast_eq_getElem hw]; exact hwl
            have : s = t := by
              rw [← h0s, ← hlt_t]
              have h1 : w[0]'(by omega) = w[i]'hi := by congr 1; exact hi_eq.symm
              have h2 : w[w.length - 1]'(by omega) = w[j]'hj := by congr 1; exact hj_last.symm
              rw [h1, h2, heq]
            exact hst this
        let w' := w.eraseIdx k
        have hw'_len : w'.length = w.length - 1 := List.length_eraseIdx_of_lt (by omega)
        have hlen_er : (w.eraseIdx k).length = w.length - 1 := hw'_len
        have hw'_ne : w' ≠ [] := by
          intro hemp; rw [hemp] at hw'_len; simp at hw'_len; omega
        have hw'_h : w'.head hw'_ne = s := by
          rw [List.head_eq_getElem hw'_ne, ← hwh, List.head_eq_getElem hw]
          dsimp only [w']
          rw [List.getElem_eraseIdx_of_lt (by omega) hk_pos]
        have hw'_l : w'.getLast hw'_ne = t := by
          rw [List.getLast_eq_getElem hw'_ne, ← hwl, List.getLast_eq_getElem hw]
          dsimp only [w']
          have hge : k ≤ w'.length - 1 := by omega
          rw [List.getElem_eraseIdx_of_ge (by omega) hge]
          congr 1; omega
        have hw'_cov : ∀ v : Fin (m + 2), v ∈ w' := by
          intro v
          obtain ⟨idx, hidx, hv⟩ := List.getElem_of_mem (hcov v)
          by_cases hkeq : idx = k
          · let other := if 0 < i then j else i
            have hother_lt : other < w.length := by dsimp only [other]; split_ifs <;> omega
            have hother_val : w[other]'hother_lt = v := by
              rw [← hv]
              dsimp only [other, k] at hkeq ⊢
              split_ifs at hkeq ⊢
              · rw [← heq]; congr 1; exact hkeq.symm
              · rw [heq]; congr 1; exact hkeq.symm
            by_cases hlt_o : other < k
            · rw [← hother_val]
              have hget : w'[other]'(by omega) = w[other]'hother_lt :=
                List.getElem_eraseIdx_of_lt (by omega) hlt_o
              rw [← hget]; exact List.getElem_mem _
            · have hgt_o : k < other := by
                dsimp only [other, k] at hlt_o ⊢; split_ifs at hlt_o ⊢ <;> omega
              rw [← hother_val]
              have hget : w'[other - 1]'(by omega) = w[other]'hother_lt := by
                dsimp only [w']
                rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1; omega
              rw [← hget]; exact List.getElem_mem _
          · rcases lt_or_gt_of_ne hkeq with hlt_idx | hgt_idx
            · rw [← hv]
              have hget : w'[idx]'(by omega) = w[idx]'hidx :=
                List.getElem_eraseIdx_of_lt (by omega) hlt_idx
              rw [← hget]; exact List.getElem_mem _
            · rw [← hv]
              have hget : w'[idx - 1]'(by omega) = w[idx]'hidx := by
                dsimp only [w']
                rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1; omega
              rw [← hget]; exact List.getElem_mem _
        have hcost_le : walkCost c w' ≤ walkCost c w := walkCost_eraseIdx_le hc k w hk_pos hk_lt
        obtain ⟨p, hp, hpnd, hph, hpl, hpcov, hpcost⟩ :=
          ih w' (by omega) hw'_ne hw'_h hw'_l hw'_cov
        exact ⟨p, hp, hpnd, hph, hpl, hpcov, hpcost.trans hcost_le⟩
  obtain ⟨p, hp, hpnd, hph, hpl, hpcov, hpcost⟩ := haux w.length w le_rfl hw hwh hwl hcov
  have hp_len : p.length = m + 2 := by
    have hto : p.toFinset = univ := by ext v; simp [hpcov v]
    have hcard := List.toFinset_card_of_nodup hpnd
    rw [hto, card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  let f : Fin (m + 2) → Fin (m + 2) := fun i => p[i.1]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    have h := (List.nodup_iff_injective_getElem.mp hpnd)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    have hv : (⟨i.1, by omega⟩ : Fin p.length).1 = (⟨j.1, by omega⟩ : Fin p.length).1 :=
      congrArg Fin.val h
    exact Fin.ext hv
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ?_, ?_, ?_⟩
  · change p[0]'(by omega) = s
    rw [← List.head_eq_getElem hp]; exact hph
  · change p[m + 1]'(by omega) = t
    have hlast : p.length - 1 = m + 1 := by omega
    rw [← hpl, List.getLast_eq_getElem hp]; congr 1; exact hlast.symm
  · have hpath_eq : pathCost c σ = walkCost c p := by
      have hgen : ∀ k : ℕ, ∀ L : List (Fin (m + 2)), ∀ hL : L.length = k + 1,
          ∑ i : Fin k, c (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) = walkCost c L := by
        intro k
        induction k with
        | zero =>
          intro L hL
          cases L with
          | nil => simp at hL
          | cons a tl =>
            cases tl with
            | nil => simp [walkCost]
            | cons _ _ => simp at hL
        | succ k ih =>
          intro L hL
          rcases L with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp at hL
          rw [Fin.sum_univ_succ]
          have hih := ih (b :: tl) (by simp; omega)
          unfold walkCost
          rw [← hih]
          rfl
      unfold pathCost
      exact hgen (m + 1) p hp_len
    rw [hpath_eq]
    exact hpcost

private lemma multigraph_to_path {m : ℕ} {c : Fin (m + 2) → Fin (m + 2) → ℝ} (hc : IsMetric c)
    {s t : Fin (m + 2)} (hst : s ≠ t) (mult : Edge (m + 2) → ℕ)
    (hconn : Connected (univ.filter fun e => 0 < mult e))
    (hpar : ∀ v : Fin (m + 2), Odd (∑ e ∈ incEdges v, mult e) ↔ v = s ∨ v = t) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = s ∧ σ (Fin.last (m + 1)) = t ∧
      pathCost c σ ≤ ∑ e : Edge (m + 2), (mult e : ℝ) * c e.1.1 e.1.2 := by
  obtain ⟨w, hw, hwch, hwh, hwl, hcov, hweq⟩ :=
    exists_eulerian_walk (by omega : 2 ≤ m + 2) hst mult hconn hpar
  obtain ⟨σ, hσ0, hσl, hσle⟩ := walk_shortcut_to_perm hc hst w hw hwh hwl hcov
  refine ⟨σ, hσ0, hσl, hσle.trans ?_⟩
  rw [walkCost_eq_sum_walkEdges hc.2.2.1 w hwch]
  simp_rw [hweq]
  exact le_rfl

private noncomputable def lonelyEdgeOf {n : ℕ} (S : Finset (Edge n)) (U : Finset (Fin n))
    (h1 : (S ∩ cutEdges U).card = 1) : Edge n :=
  (card_eq_one.mp h1).choose

private lemma lonelyEdgeOf_spec {n : ℕ} {S : Finset (Edge n)} {U : Finset (Fin n)}
    (h1 : (S ∩ cutEdges U).card = 1) :
    S ∩ cutEdges U = {lonelyEdgeOf S U h1} :=
  (card_eq_one.mp h1).choose_spec

private lemma lonelyEdgeOf_mem {n : ℕ} {S : Finset (Edge n)} {U : Finset (Fin n)}
    (h1 : (S ∩ cutEdges U).card = 1) :
    lonelyEdgeOf S U h1 ∈ S ∧ lonelyEdgeOf S U h1 ∈ cutEdges U := by
  have hm : lonelyEdgeOf S U h1 ∈ S ∩ cutEdges U := by
    rw [lonelyEdgeOf_spec h1]; exact mem_singleton_self _
  exact mem_inter.mp hm

private lemma sebo_vanZuylen_reconnect {m : ℕ} {c : Fin (m + 2) → Fin (m + 2) → ℝ}
    (hc : IsMetric c) {s t : Fin (m + 2)} (hst : s ≠ t)
    (C : Chain (m + 2)) (hC0 : C.V 0 = {s}) (hClast : C.V (Fin.last C.k) = ({t} : Finset _)ᶜ)
    {S : Finset (Edge (m + 2))} (hS : IsSpanningTree S)
    (act : Finset (Fin (C.k + 1)))
    (hact_disj : ∀ i₁ ∈ act, ∀ i₂ ∈ act, i₁ ≠ i₂ →
      Disjoint (S ∩ cutEdges (C.V i₁)) (S ∩ cutEdges (C.V i₂)))
    (leEdge : Fin (C.k + 1) → Edge (m + 2))
    (hleEdge : ∀ i ∈ act, S ∩ cutEdges (C.V i) = {leEdge i}) :
    let ce : Edge (m + 2) → ℝ := fun e => c e.1.1 e.1.2
    let lonelySet : Finset (Edge (m + 2)) := act.image leEdge
    let F : Finset (Edge (m + 2)) := S \ lonelySet
    let T : Finset (Fin (m + 2)) := symmDiff (oddVerts F) {s, t}
    let crossed : Edge (m + 2) → Finset (Fin (C.k + 1)) :=
      fun e => act.filter fun i => e ∈ cutEdges (C.V i)
    let bonus : Edge (m + 2) → ℝ := fun e =>
      (∑ i ∈ crossed e, 2 * ce (leEdge i)) -
        if h : (crossed e).Nonempty then
          ((crossed e).image fun i => 2 * ce (leEdge i)).max' (h.image _)
        else 0
    ∀ J : Finset (Edge (m + 2)), oddVerts J = T →
      ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = s ∧ σ (Fin.last (m + 1)) = t ∧
        pathCost c σ ≤ (∑ e ∈ F, ce e) + ∑ e ∈ J, (ce e + bonus e) := by
  classical
  intro ce lonelySet F T crossed bonus J hJodd
  have hle_mem : ∀ i ∈ act, leEdge i ∈ S ∧ leEdge i ∈ cutEdges (C.V i) := fun i hi => by
    have hm : leEdge i ∈ S ∩ cutEdges (C.V i) := by rw [hleEdge i hi]; exact mem_singleton_self _
    exact mem_inter.mp hm
  have hle_inj : Set.InjOn leEdge (act : Finset (Fin (C.k + 1))) := by
    intro i1 hi1 i2 hi2 heq
    by_contra hne
    have h1 : leEdge i1 ∈ S ∩ cutEdges (C.V i1) := by
      rw [hleEdge i1 (mem_coe.mp hi1)]; exact mem_singleton_self _
    have h2 : leEdge i1 ∈ S ∩ cutEdges (C.V i2) := by
      rw [heq, hleEdge i2 (mem_coe.mp hi2)]; exact mem_singleton_self _
    exact Finset.disjoint_left.mp (hact_disj i1 (mem_coe.mp hi1) i2 (mem_coe.mp hi2) hne) h1 h2
  have hle_sub_S : lonelySet ⊆ S := by
    intro e he
    rcases mem_image.mp he with ⟨i, hi, rfl⟩
    exact (hle_mem i hi).1
  have hF_cut_empty : ∀ i ∈ act, F ∩ cutEdges (C.V i) = ∅ := by
    intro i hi
    ext e
    simp only [F, mem_inter, mem_sdiff, notMem_empty, iff_false, not_and]
    rintro ⟨heS, henL⟩ hecut
    have hm : e ∈ S ∩ cutEdges (C.V i) := mem_inter.mpr ⟨heS, hecut⟩
    rw [hleEdge i hi, mem_singleton] at hm
    exact henL (mem_image.mpr ⟨i, hi, hm.symm⟩)
  let q := act.card
  let emb : Fin q ↪o Fin (C.k + 1) := act.orderEmbOfFin rfl
  have hemb_mem : ∀ r : Fin q, emb r ∈ act := fun r => by
    have hmem : emb r ∈ (act : Set (Fin (C.k + 1))) := by
      rw [← range_orderEmbOfFin act rfl]; exact Set.mem_range_self r
    exact mem_coe.mp hmem
  have hemb_iff : ∀ i : Fin (C.k + 1), i ∈ act ↔ ∃ r : Fin q, emb r = i := fun i => by
    have hiff : i ∈ (act : Set (Fin (C.k + 1))) ↔ i ∈ Set.range emb := by
      rw [range_orderEmbOfFin act rfl]
    simpa [Set.mem_range] using hiff
  let actLvl (v : Fin (m + 2)) : ℕ := (act.filter fun i => v ∉ C.V i).card
  have hactLvl_le : ∀ v, actLvl v ≤ q := fun v => card_le_card (filter_subset _ _)
  have hactLvl_iff : ∀ (v : Fin (m + 2)) (r : Fin q), actLvl v ≤ r.1 ↔ v ∈ C.V (emb r) := by
    intro v r
    have hcard_lt : (univ.filter fun j : Fin q => j.1 < r.1).card = r.1 := by
      have haux : ∀ d ≤ q, (univ.filter fun j : Fin q => j.1 < d).card = d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hflt : univ.filter (fun j : Fin q => j.1 < d + 1) =
              insert ⟨d, hd⟩ (univ.filter fun j : Fin q => j.1 < d) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hflt, card_insert_of_notMem (by simp), ih (Nat.le_of_lt hd)]
      exact haux r.1 (Nat.le_of_lt r.2)
    have hflt_img : act.filter (fun i => v ∉ C.V i) =
        (univ.filter fun j : Fin q => v ∉ C.V (emb j)).image emb := by
      ext i
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hi, hv⟩
        obtain ⟨j, rfl⟩ := (hemb_iff i).mp hi
        exact ⟨j, hv, rfl⟩
      · rintro ⟨j, hv, rfl⟩
        exact ⟨hemb_mem j, hv⟩
    have hcard_eq : actLvl v = (univ.filter fun j : Fin q => v ∉ C.V (emb j)).card := by
      dsimp only [actLvl]
      rw [hflt_img, card_image_of_injective _ emb.injective]
    rw [hcard_eq]
    constructor
    · intro hle
      by_contra hnot
      have hsub : univ.filter (fun j : Fin q => j.1 < r.1 + 1) ⊆
          univ.filter (fun j : Fin q => v ∉ C.V (emb j)) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        intro hvj
        have hle' : emb j ≤ emb r := emb.monotone (show j ≤ r from Nat.lt_succ_iff.mp hj)
        exact hnot (C.mono hle' hvj)
      have hcl := card_le_card hsub
      have hflt : univ.filter (fun j : Fin q => j.1 < r.1 + 1) =
          insert r (univ.filter fun j : Fin q => j.1 < r.1) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hflt, card_insert_of_notMem (by simp), hcard_lt] at hcl
      omega
    · intro hv
      have hsub : univ.filter (fun j : Fin q => v ∉ C.V (emb j)) ⊆
          univ.filter (fun j : Fin q => j.1 < r.1) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hge
        exact hj (C.mono (emb.monotone (show r ≤ j from not_lt.mp hge)) hv)
      exact (card_le_card hsub).trans (le_of_eq hcard_lt)
  have hF_same_lvl : ∀ u v, reachOf F u v → actLvl u = actLvl v := by
    intro u v huv
    have hstay : ∀ i ∈ act, u ∈ C.V i ↔ v ∈ C.V i := by
      intro i hi
      induction huv with
      | refl => rfl
      | tail _ hab ih =>
        refine ih.trans ?_
        rcases hab with ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hnc : e ∉ cutEdges (C.V i) := fun h =>
            notMem_empty e ((hF_cut_empty i hi) ▸ mem_inter.mpr ⟨heF, h⟩)
          constructor
          · intro h1; by_contra h2; exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1, h2⟩⟩)
          · intro h2; by_contra h1; exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2, h1⟩⟩)
        · have hnc : e ∉ cutEdges (C.V i) := fun h =>
            notMem_empty e ((hF_cut_empty i hi) ▸ mem_inter.mpr ⟨heF, h⟩)
          constructor
          · intro h1; by_contra h2; exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h1, h2⟩⟩)
          · intro h2; by_contra h1; exact hnc (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h2, h1⟩⟩)
    dsimp only [actLvl]
    congr 1
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi, hu⟩; exact ⟨hi, fun hv => hu ((hstay i hi).mpr hv)⟩
    · rintro ⟨hi, hv⟩; exact ⟨hi, fun hu => hv ((hstay i hi).mp hu)⟩
  have hF_conn_lvl : ∀ u v : Fin (m + 2), actLvl u = actLvl v → reachOf F u v := by
    have hFf : IsForest F := isForest_subset hS.1 sdiff_subset
    have hFcard : F.card = m + 1 - q := by
      have hSc := isSpanningTree_card (by omega : 0 < m + 2) hS
      have hLc : lonelySet.card = q := card_image_of_injOn hle_inj
      dsimp only [F]
      rw [card_sdiff_of_subset hle_sub_S, hSc, hLc]
      omega
    have hL_le : q ≤ m + 1 := by
      have hSc := isSpanningTree_card (by omega : 0 < m + 2) hS
      have hLc : lonelySet.card = q := card_image_of_injOn hle_inj
      have h1 := card_le_card hle_sub_S
      omega
    have hncF : numComps F = q + 1 := by
      unfold IsForest at hFf
      omega
    let lvlOfComp : Finset (Fin (m + 2)) → ℕ := fun A =>
      if h : A.Nonempty then actLvl h.choose else 0
    have hlvl_comp : ∀ v : Fin (m + 2), lvlOfComp (compOf F v) = actLvl v := by
      intro v
      have hne : (compOf F v).Nonempty := ⟨v, self_mem_compOf F v⟩
      dsimp only [lvlOfComp]
      simp only [hne, dite_true]
      exact (hF_same_lvl v hne.choose (mem_compOf.mp hne.choose_spec)).symm
    have hsurj : range (q + 1) ⊆ (compsOf F).image lvlOfComp := by
      intro r hr
      have hrlt : r < q + 1 := mem_range.mp hr
      have hex_v : ∃ v : Fin (m + 2), actLvl v = r := by
        by_cases hq0 : q = 0
        · refine ⟨s, ?_⟩
          have hr0 : r = 0 := by omega
          have : actLvl s = 0 := by have := hactLvl_le s; omega
          omega
        · by_cases hr0 : r = 0
          · refine ⟨s, ?_⟩
            have hs_in : s ∈ C.V (emb ⟨0, by omega⟩) :=
              C.mono (Fin.zero_le _) (hC0.symm ▸ mem_singleton_self s)
            have hle := (hactLvl_iff s ⟨0, by omega⟩).mpr hs_in
            simp at hle; omega
          · by_cases hrq : r = q
            · refine ⟨t, ?_⟩
              have ht_not : t ∉ C.V (emb ⟨q - 1, by omega⟩) := fun h => by
                have := C.mono (Fin.le_last _) h
                rw [hClast] at this; simp at this
              have hgt : q - 1 < actLvl t :=
                not_le.mp (mt (hactLvl_iff t ⟨q - 1, by omega⟩).mp ht_not)
              have hle := hactLvl_le t
              omega
            · have hlt : r - 1 < q := by omega
              have hlt2 : r < q := by omega
              have hss : C.V (emb ⟨r - 1, hlt⟩) ⊂ C.V (emb ⟨r, hlt2⟩) :=
                C.strict_mono_lt (emb.strictMono (by change r - 1 < r; omega))
              obtain ⟨v, hv1, hv2⟩ := exists_of_ssubset hss
              refine ⟨v, ?_⟩
              have h1 := (hactLvl_iff v ⟨r, hlt2⟩).mpr hv1
              have h2 : ¬ actLvl v ≤ r - 1 := mt (hactLvl_iff v ⟨r - 1, hlt⟩).mp hv2
              simp at h1 h2; omega
      rcases hex_v with ⟨v, hv⟩
      exact mem_image.mpr ⟨compOf F v, mem_image_of_mem _ (mem_univ v), (hlvl_comp v).trans hv⟩
    have hinj : Set.InjOn lvlOfComp (compsOf F : Finset (Finset (Fin (m + 2)))) := by
      have hcard_ge : q + 1 ≤ ((compsOf F).image lvlOfComp).card := by
        have := card_le_card hsurj; rwa [card_range] at this
      have hcard_eq : ((compsOf F).image lvlOfComp).card = (compsOf F).card := by
        have hle := card_image_le (f := lvlOfComp) (s := compsOf F)
        change (compsOf F).card = q + 1 at hncF
        omega
      exact injOn_of_card_image_eq hcard_eq
    intro u v huv
    have hcomp_eq : compOf F u = compOf F v :=
      hinj (mem_coe.mpr (mem_image_of_mem _ (mem_univ u)))
        (mem_coe.mpr (mem_image_of_mem _ (mem_univ v)))
        (by rw [hlvl_comp u, hlvl_comp v, huv])
    exact mem_compOf.mp (hcomp_eq ▸ self_mem_compOf F v)
  have hle_lvls : ∀ r : Fin q,
      (actLvl (leEdge (emb r)).1.1 = r.1 ∧ actLvl (leEdge (emb r)).1.2 = r.1 + 1) ∨
      (actLvl (leEdge (emb r)).1.2 = r.1 ∧ actLvl (leEdge (emb r)).1.1 = r.1 + 1) := by
    intro r
    have hmem := hle_mem (emb r) (hemb_mem r)
    have hcut := (mem_filter.mp hmem.2).2
    have hno_other : ∀ r' : Fin q, r' ≠ r → leEdge (emb r) ∉ cutEdges (C.V (emb r')) := by
      intro r' hr' hc'
      have hne : emb r ≠ emb r' := fun h => hr' (emb.injective h.symm)
      exact Finset.disjoint_left.mp (hact_disj (emb r) (hemb_mem r) (emb r') (hemb_mem r') hne)
        (mem_inter.mpr hmem) (mem_inter.mpr ⟨hmem.1, hc'⟩)
    rcases hcut with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hl1 : actLvl (leEdge (emb r)).1.1 ≤ r.1 := (hactLvl_iff _ r).mpr h1
      have hl2 : r.1 < actLvl (leEdge (emb r)).1.2 := not_le.mp (mt (hactLvl_iff _ r).mp h2)
      have heq1 : actLvl (leEdge (emb r)).1.1 = r.1 := by
        by_contra hne
        let r' : Fin q := ⟨r.1 - 1, by omega⟩
        have h1' : (leEdge (emb r)).1.1 ∈ C.V (emb r') :=
          (hactLvl_iff _ r').mp (by simp [r']; omega)
        have h2' : (leEdge (emb r)).1.2 ∉ C.V (emb r') :=
          mt (hactLvl_iff _ r').mpr (by simp [r']; omega)
        exact hno_other r' (fun h => by have := congrArg Fin.val h; simp [r'] at this; omega)
          (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1', h2'⟩⟩)
      have heq2 : actLvl (leEdge (emb r)).1.2 = r.1 + 1 := by
        by_contra hne
        have hlt : r.1 + 1 < q := by have := hactLvl_le (leEdge (emb r)).1.2; omega
        let r' : Fin q := ⟨r.1 + 1, hlt⟩
        have h1' : (leEdge (emb r)).1.1 ∈ C.V (emb r') :=
          (hactLvl_iff _ r').mp (by simp [r']; omega)
        have h2' : (leEdge (emb r)).1.2 ∉ C.V (emb r') :=
          mt (hactLvl_iff _ r').mpr (by simp [r']; omega)
        exact hno_other r' (fun h => by have := congrArg Fin.val h; simp [r'] at this)
          (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨h1', h2'⟩⟩)
      exact Or.inl ⟨heq1, heq2⟩
    · have hl2 : actLvl (leEdge (emb r)).1.2 ≤ r.1 := (hactLvl_iff _ r).mpr h2
      have hl1 : r.1 < actLvl (leEdge (emb r)).1.1 := not_le.mp (mt (hactLvl_iff _ r).mp h1)
      have heq2 : actLvl (leEdge (emb r)).1.2 = r.1 := by
        by_contra hne
        let r' : Fin q := ⟨r.1 - 1, by omega⟩
        have h2' : (leEdge (emb r)).1.2 ∈ C.V (emb r') :=
          (hactLvl_iff _ r').mp (by simp [r']; omega)
        have h1' : (leEdge (emb r)).1.1 ∉ C.V (emb r') :=
          mt (hactLvl_iff _ r').mpr (by simp [r']; omega)
        exact hno_other r' (fun h => by have := congrArg Fin.val h; simp [r'] at this; omega)
          (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2', h1'⟩⟩)
      have heq1 : actLvl (leEdge (emb r)).1.1 = r.1 + 1 := by
        by_contra hne
        have hlt : r.1 + 1 < q := by have := hactLvl_le (leEdge (emb r)).1.1; omega
        let r' : Fin q := ⟨r.1 + 1, hlt⟩
        have h2' : (leEdge (emb r)).1.2 ∈ C.V (emb r') :=
          (hactLvl_iff _ r').mp (by simp [r']; omega)
        have h1' : (leEdge (emb r)).1.1 ∉ C.V (emb r') :=
          mt (hactLvl_iff _ r').mpr (by simp [r']; omega)
        exact hno_other r' (fun h => by have := congrArg Fin.val h; simp [r'] at this)
          (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨h2', h1'⟩⟩)
      exact Or.inr ⟨heq2, heq1⟩
  let imax : Edge (m + 2) → Fin (C.k + 1) := fun e =>
    if h : (crossed e).Nonempty then
      (mem_image.mp (max'_mem ((crossed e).image fun i => 2 * ce (leEdge i)) (h.image _))).choose
    else 0
  have himax_spec : ∀ e, (h : (crossed e).Nonempty) →
      imax e ∈ crossed e ∧
      2 * ce (leEdge (imax e)) =
        ((crossed e).image fun i => 2 * ce (leEdge i)).max' (h.image _) := fun e h => by
    dsimp only [imax]
    simp only [h, dite_true]
    exact (mem_image.mp (max'_mem ((crossed e).image fun i => 2 * ce (leEdge i))
      (h.image _))).choose_spec
  let B : Edge (m + 2) → Finset (Fin (C.k + 1)) := fun e =>
    if (crossed e).Nonempty then (crossed e).erase (imax e) else ∅
  have hB_sum : ∀ e : Edge (m + 2), ∑ i ∈ B e, 2 * ce (leEdge i) = bonus e := by
    intro e
    dsimp only [B, bonus]
    by_cases h : (crossed e).Nonempty
    · simp only [h, ite_true, dite_true]
      obtain ⟨hmem, hval⟩ := himax_spec e h
      rw [← hval]
      have hadd := sum_erase_add (crossed e) (fun i => 2 * ce (leEdge i)) hmem
      linarith
    · simp only [h, ite_false, dite_false, sum_empty, sub_zero]
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
  let Ridx : Finset (Fin (C.k + 1)) := J.biUnion B
  have hRidx_sub : Ridx ⊆ act := by
    intro i hi
    rcases mem_biUnion.mp hi with ⟨e, _, heB⟩
    dsimp only [B] at heB
    split_ifs at heB
    · exact (mem_filter.mp (mem_of_mem_erase heB)).1
    · exact absurd heB (notMem_empty i)
  let R : Finset (Edge (m + 2)) := Ridx.image leEdge
  have hR_cost : 2 * ∑ e ∈ R, ce e ≤ ∑ e ∈ J, bonus e := by
    have hinjR : Set.InjOn leEdge (Ridx : Finset (Fin (C.k + 1))) :=
      hle_inj.mono (coe_subset.mpr hRidx_sub)
    have h1 : 2 * ∑ e ∈ R, ce e = ∑ i ∈ Ridx, 2 * ce (leEdge i) := by
      dsimp only [R]
      rw [sum_image hinjR, mul_sum]
    rw [h1]
    have h2 : ∑ i ∈ Ridx, 2 * ce (leEdge i) ≤ ∑ e ∈ J, ∑ i ∈ B e, 2 * ce (leEdge i) := by
      have hnon : ∀ i : Fin (C.k + 1), 0 ≤ 2 * ce (leEdge i) := fun i =>
        mul_nonneg (by norm_num) (hc.1 _ _)
      clear h1 hB_sum hinjR hRidx_sub hJodd
      induction J using Finset.induction_on with
      | empty => simp [Ridx]
      | insert e J' heJ' ih =>
        dsimp only [Ridx] at ih ⊢
        rw [biUnion_insert, sum_insert heJ']
        have hun := sum_union_inter (s₁ := B e) (s₂ := J'.biUnion B)
          (f := fun i => 2 * ce (leEdge i))
        have hint0 : 0 ≤ ∑ i ∈ B e ∩ J'.biUnion B, 2 * ce (leEdge i) :=
          sum_nonneg fun i _ => hnon i
        linarith
    simp_rw [hB_sum] at h2
    exact h2
  let H : Finset (Edge (m + 2)) := F ∪ J ∪ R
  have hH_conn : Connected H := by
    have hF_H : F ⊆ H := subset_union_left.trans subset_union_left
    have hJ_H : J ⊆ H := subset_union_right.trans subset_union_left
    have hR_H : R ⊆ H := subset_union_right
    have hs_lvl : actLvl s = 0 := by
      have hemp : act.filter (fun i => s ∉ C.V i) = ∅ := by
        ext i
        simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
        intro _
        exact C.mono (Fin.zero_le i) (hC0.symm ▸ mem_singleton_self s)
      dsimp only [actLvl]; rw [hemp, card_empty]
    have hreach_lvl : ∀ d ≤ q, ∀ v : Fin (m + 2), actLvl v ≤ d → reachOf H s v := by
      intro d
      induction d with
      | zero =>
        intro _ v hv
        exact reachOf_mono hF_H (hF_conn_lvl s v (by omega))
      | succ d ih =>
        intro hd v hv
        by_cases hle : actLvl v ≤ d
        · exact ih (Nat.le_of_lt hd) v hle
        · have hv_eq : actLvl v = d + 1 := by omega
          let rd : Fin q := ⟨d, hd⟩
          have hTcut : Odd (C.V (emb rd) ∩ T).card := by
            have hFe : ¬ Odd (C.V (emb rd) ∩ oddVerts F).card := by
              rw [odd_inter_oddVerts_iff, hF_cut_empty (emb rd) (hemb_mem rd), card_empty]; simp
            have hst_inter : C.V (emb rd) ∩ {s, t} = {s} := by
              ext x
              simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hx, hxs | hxt⟩
                · exact hxs
                · exfalso
                  rw [hxt] at hx
                  have := C.mono (Fin.le_last (emb rd)) hx
                  rw [hClast] at this; simp at this
              · intro hxs
                rw [hxs]
                exact ⟨C.mono (Fin.zero_le _) (hC0.symm ▸ mem_singleton_self s), Or.inl rfl⟩
            have hEq : C.V (emb rd) ∩ T = symmDiff (C.V (emb rd) ∩ oddVerts F) {s} := by
              dsimp only [T]
              rw [← hst_inter]
              ext x; simp only [mem_inter, mem_symmDiff]; tauto
            rw [hEq, odd_card_symmDiff, card_singleton]
            have h1 : Odd 1 := odd_one
            tauto
          have hJcut_odd : Odd (J ∩ cutEdges (C.V (emb rd))).card := by
            rw [← odd_inter_oddVerts_iff, hJodd]; exact hTcut
          have hex_e : (J ∩ cutEdges (C.V (emb rd))).Nonempty := by
            rcases hJcut_odd with ⟨k, hk⟩; exact card_pos.mp (by omega)
          rcases hex_e with ⟨e, he⟩
          rcases mem_inter.mp he with ⟨heJ, hecut⟩
          have hcross_ne : (crossed e).Nonempty :=
            ⟨emb rd, mem_filter.mpr ⟨hemb_mem rd, hecut⟩⟩
          let a := min (actLvl e.1.1) (actLvl e.1.2)
          let b := max (actLvl e.1.1) (actLvl e.1.2)
          have hadb : a ≤ d ∧ d + 1 ≤ b := by
            rcases (mem_filter.mp hecut).2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hl1 := (hactLvl_iff e.1.1 rd).mpr h1
              have hl2 : d < actLvl e.1.2 := not_le.mp (mt (hactLvl_iff e.1.2 rd).mp h2)
              dsimp only [a, b, rd] at hl1 ⊢; omega
            · have hl2 := (hactLvl_iff e.1.2 rd).mpr h2
              have hl1 : d < actLvl e.1.1 := not_le.mp (mt (hactLvl_iff e.1.1 rd).mp h1)
              dsimp only [a, b, rd] at hl2 ⊢; omega
          have hb_le : b ≤ q := max_le (hactLvl_le e.1.1) (hactLvl_le e.1.2)
          have hcross_iff : ∀ r : Fin q, emb r ∈ crossed e ↔ a ≤ r.1 ∧ r.1 < b := by
            intro r
            simp only [crossed, mem_filter, hemb_mem r, true_and, cutEdges, mem_univ,
              ← hactLvl_iff]
            dsimp only [a, b]
            omega
          obtain ⟨hmax_mem, _⟩ := himax_spec e hcross_ne
          obtain ⟨rstar, hrstar⟩ := (hemb_iff (imax e)).mp (mem_filter.mp hmax_mem).1
          have hrstar_rng : a ≤ rstar.1 ∧ rstar.1 < b :=
            (hcross_iff rstar).mp (hrstar.symm ▸ hmax_mem)
          have hstep_R : ∀ r : Fin q, a ≤ r.1 → r.1 < b → r ≠ rstar →
              ∀ x y : Fin (m + 2), actLvl x = r.1 → actLvl y = r.1 + 1 → reachOf H x y := by
            intro r h1 h2 hne x y hx hy
            have hr_in_B : emb r ∈ B e := by
              dsimp only [B]
              simp only [hcross_ne, ite_true]
              exact mem_erase.mpr ⟨fun h => hne (emb.injective (h.trans hrstar.symm)),
                (hcross_iff r).mpr ⟨h1, h2⟩⟩
            have heR : leEdge (emb r) ∈ H :=
              hR_H (mem_image.mpr ⟨emb r, mem_biUnion.mpr ⟨e, heJ, hr_in_B⟩, rfl⟩)
            rcases hle_lvls r with ⟨hl1, hl2⟩ | ⟨hl2, hl1⟩
            · exact reachOf_trans (reachOf_mono hF_H (hF_conn_lvl x _ (hx.trans hl1.symm)))
                (reachOf_trans (reachOf_of_mem heR)
                  (reachOf_mono hF_H (hF_conn_lvl _ y (hl2.trans hy.symm))))
            · exact reachOf_trans (reachOf_mono hF_H (hF_conn_lvl x _ (hx.trans hl2.symm)))
                (reachOf_trans (reachOf_symm (reachOf_of_mem heR))
                  (reachOf_mono hF_H (hF_conn_lvl _ y (hl1.trans hy.symm))))
          have hex_at : ∀ lv ≤ q, ∃ w : Fin (m + 2), actLvl w = lv := by
            intro lv hlv
            by_cases hlv0 : lv = 0
            · exact ⟨s, by rw [hs_lvl, hlv0]⟩
            · by_cases hlvq : lv = q
              · refine ⟨t, ?_⟩
                have ht_not : t ∉ C.V (emb ⟨q - 1, by omega⟩) := fun h => by
                  have := C.mono (Fin.le_last _) h; rw [hClast] at this; simp at this
                have hgt : q - 1 < actLvl t :=
                  not_le.mp (mt (hactLvl_iff t ⟨q - 1, by omega⟩).mp ht_not)
                have := hactLvl_le t; omega
              · have hss := C.strict_mono_lt (emb.strictMono
                  (show (⟨lv - 1, by omega⟩ : Fin q) < ⟨lv, by omega⟩ by change lv - 1 < lv; omega))
                obtain ⟨w, hw1, hw2⟩ := exists_of_ssubset hss
                have h1 := (hactLvl_iff w ⟨lv, by omega⟩).mpr hw1
                have h2 : ¬ actLvl w ≤ lv - 1 := mt (hactLvl_iff w ⟨lv - 1, by omega⟩).mp hw2
                simp at h1 h2
                exact ⟨w, by omega⟩
          have hchain_low : ∀ k : ℕ, a ≤ k → k ≤ rstar.1 →
              ∀ x y : Fin (m + 2), actLvl x = a → actLvl y = k → reachOf H x y := by
            intro k hak hkrs
            induction k with
            | zero =>
              intro x y hx hy
              exact reachOf_mono hF_H (hF_conn_lvl x y (by omega))
            | succ k ihk =>
              intro x y hx hy
              by_cases hka : a = k + 1
              · exact reachOf_mono hF_H (hF_conn_lvl x y (by omega))
              · obtain ⟨w, hwl⟩ := hex_at k (by omega)
                have h1 := ihk (by omega) (by omega) x w hx hwl
                have h2 := hstep_R ⟨k, by omega⟩ (by change a ≤ k; omega)
                  (by change k < b; omega)
                  (fun h => by have := congrArg Fin.val h; simp at this; omega) w y hwl hy
                exact reachOf_trans h1 h2
          have hchain_high : ∀ k : ℕ, rstar.1 + 1 ≤ k → k ≤ b →
              ∀ x y : Fin (m + 2), actLvl x = k → actLvl y = b → reachOf H x y := by
            intro k hk1 hkb
            have haux : ∀ diff : ℕ, ∀ k' : ℕ, rstar.1 + 1 ≤ k' → k' ≤ b → b - k' = diff →
                ∀ x y : Fin (m + 2), actLvl x = k' → actLvl y = b → reachOf H x y := by
              intro diff
              induction diff with
              | zero =>
                intro k' _ hle hdiff x y hx hy
                exact reachOf_mono hF_H (hF_conn_lvl x y (by omega))
              | succ diff ihd =>
                intro k' hk'1 hk'b hdiff x y hx hy
                obtain ⟨w, hwl⟩ := hex_at (k' + 1) (by omega)
                have h1 := hstep_R ⟨k', by omega⟩ (by change a ≤ k'; omega)
                  (by change k' < b; omega)
                  (fun h => by have := congrArg Fin.val h; simp at this; omega) x w hx hwl
                have h2 := ihd (k' + 1) (by omega) (by omega) (by omega) w y hwl hy
                exact reachOf_trans h1 h2
            exact haux (b - k) k hk1 hkb rfl
          have he_ab : ∀ x y : Fin (m + 2), actLvl x = a → actLvl y = b → reachOf H x y := by
            intro x y hx hy
            by_cases hord : actLvl e.1.1 ≤ actLvl e.1.2
            · have ha1 : actLvl e.1.1 = a := by dsimp only [a]; omega
              have hb2 : actLvl e.1.2 = b := by dsimp only [b]; omega
              exact reachOf_trans (reachOf_mono hF_H (hF_conn_lvl x e.1.1 (hx.trans ha1.symm)))
                (reachOf_trans (reachOf_of_mem (hJ_H heJ))
                  (reachOf_mono hF_H (hF_conn_lvl e.1.2 y (hb2.trans hy.symm))))
            · have ha2 : actLvl e.1.2 = a := by dsimp only [a]; omega
              have hb1 : actLvl e.1.1 = b := by dsimp only [b]; omega
              exact reachOf_trans (reachOf_mono hF_H (hF_conn_lvl x e.1.2 (hx.trans ha2.symm)))
                (reachOf_trans (reachOf_symm (reachOf_of_mem (hJ_H heJ)))
                  (reachOf_mono hF_H (hF_conn_lvl e.1.1 y (hb1.trans hy.symm))))
          obtain ⟨wa, hwa⟩ := hex_at a (by omega)
          have hreach_wa : reachOf H s wa := ih (Nat.le_of_lt hd) wa (by omega)
          by_cases hd_le : d + 1 ≤ rstar.1
          · exact reachOf_trans hreach_wa (hchain_low (d + 1) (by omega) hd_le wa v hwa hv_eq)
          · obtain ⟨wb, hwb⟩ := hex_at b hb_le
            have hwa_wb := he_ab wa wb hwa hwb
            have hv_wb := hchain_high (d + 1) (by omega) hadb.2 v wb hv_eq hwb
            exact reachOf_trans hreach_wa (reachOf_trans hwa_wb (reachOf_symm hv_wb))
    intro u v
    exact reachOf_trans (reachOf_symm (hreach_lvl q le_rfl u (hactLvl_le u)))
      (hreach_lvl q le_rfl v (hactLvl_le v))
  let mult : Edge (m + 2) → ℕ := fun e =>
    (if e ∈ F then 1 else 0) + (if e ∈ J then 1 else 0) + (if e ∈ R then 2 else 0)
  have hsupp_eq : univ.filter (fun e => 0 < mult e) = H := by
    ext e
    simp only [H, mult, mem_filter, mem_univ, true_and, mem_union]
    by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ J <;> by_cases h3 : e ∈ R <;>
      simp [h1, h2, h3]
  have hmult_par : ∀ v : Fin (m + 2), Odd (∑ e ∈ incEdges v, mult e) ↔ v = s ∨ v = t := by
    intro v
    have hsum : ∑ e ∈ incEdges v, mult e =
        (F ∩ incEdges v).card + (J ∩ incEdges v).card + 2 * (R ∩ incEdges v).card := by
      dsimp only [mult]
      simp_rw [sum_add_distrib]
      have hite1 : ∀ A : Finset (Edge (m + 2)),
          ∑ e ∈ incEdges v, (if e ∈ A then 1 else 0) = (A ∩ incEdges v).card := fun A => by
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm]
      have hite2 : ∑ e ∈ incEdges v, (if e ∈ R then 2 else 0) = 2 * (R ∩ incEdges v).card := by
        have : ∀ e ∈ incEdges v, (if e ∈ R then 2 else 0) = 2 * (if e ∈ R then 1 else 0) :=
          fun e _ => by split_ifs <;> omega
        rw [sum_congr rfl this, ← mul_sum, hite1]
      rw [hite1 F, hite1 J, hite2]
    rw [hsum]
    have hF_odd : Odd (F ∩ incEdges v).card ↔ v ∈ oddVerts F := by simp [oddVerts]
    have hJ_odd : Odd (J ∩ incEdges v).card ↔ v ∈ T := by rw [← hJodd]; simp [oddVerts]
    have hT_mem : v ∈ T ↔ (v ∈ oddVerts F ↔ ¬ (v = s ∨ v = t)) := by
      simp only [T, mem_symmDiff, mem_insert, mem_singleton]; tauto
    rw [← hF_odd, ← hJ_odd] at hT_mem
    simp only [Nat.odd_iff] at hT_mem ⊢
    omega
  obtain ⟨σ, hσ0, hσl, hσcost⟩ :=
    multigraph_to_path hc hst mult (hsupp_eq.symm ▸ hH_conn) hmult_par
  refine ⟨σ, hσ0, hσl, hσcost.trans ?_⟩
  have hmult_cost : ∑ e : Edge (m + 2), (mult e : ℝ) * ce e =
      (∑ e ∈ F, ce e) + (∑ e ∈ J, ce e) + 2 * (∑ e ∈ R, ce e) := by
    have hpt : ∀ e : Edge (m + 2), (mult e : ℝ) * ce e =
        (if e ∈ F then ce e else 0) + (if e ∈ J then ce e else 0) +
        (if e ∈ R then 2 * ce e else 0) := by
      intro e
      dsimp only [mult]
      push_cast
      by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ J <;> by_cases h3 : e ∈ R <;>
        simp [h1, h2, h3] <;> ring
    simp_rw [hpt, sum_add_distrib]
    have hfilt : ∀ (A : Finset (Edge (m + 2))) (f : Edge (m + 2) → ℝ),
        (∑ e : Edge (m + 2), if e ∈ A then f e else 0) = ∑ e ∈ A, f e := fun A f => by
      rw [← sum_filter]; congr 1; ext e; simp
    rw [hfilt F ce, hfilt J ce, hfilt R (fun e => 2 * ce e), ← mul_sum]
  change ∑ e : Edge (m + 2), (mult e : ℝ) * ce e ≤ _
  rw [hmult_cost, sum_add_distrib]
  linarith

private lemma tv_lemma2 {m : ℕ} {s t : Fin (m + 2)} (hst : s ≠ t)
    {x : Fin (m + 2) → Fin (m + 2) → ℝ} (hx : LPFeasible s t x)
    (C : Chain (m + 2)) (hC0 : C.V 0 = {s}) (hClast : C.V (Fin.last C.k) = ({t} : Finset _)ᶜ)
    (hCnarrow : ∀ U : Finset (Fin (m + 2)),
      (s ∈ U ∧ t ∉ U ∧ ∑ e ∈ cutEdges U, toEdgeVec x e < 2) ↔ ∃ i : Fin (C.k + 1), C.V i = U)
    {S : Finset (Edge (m + 2))} (hS : IsSpanningTree S)
    (act : Finset (Fin (C.k + 1)))
    (leEdge : Fin (C.k + 1) → Edge (m + 2))
    (hleEdge : ∀ i ∈ act, S ∩ cutEdges (C.V i) = {leEdge i})
    {α β : ℝ} (hβ0 : 0 ≤ β) (hα0 : 0 ≤ α) (hαβ : α + 2 * β = 1)
    (vVec : Fin (C.k + 1) → Edge (m + 2) → ℝ)
    (hv0 : ∀ i e, 0 ≤ vVec i e)
    (hv1 : ∀ i, ∑ e ∈ cutEdges (C.V i), vVec i e = 1) :
    let xe := toEdgeVec x
    let F := S \ (act.image leEdge)
    let T := symmDiff (oddVerts F) {s, t}
    let y : Edge (m + 2) → ℝ := fun e =>
      β * xe e + α * indVec S e +
      (∑ i ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) * (if e = leEdge i then 1 else 0)) +
      (∑ i ∈ univ.filter (fun i => i ∉ act),
        max 0 (β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) - α) * vVec i e)
    (∀ e, 0 ≤ y e) ∧
    (∀ U : Finset (Fin (m + 2)), Odd (U ∩ T).card → 1 ≤ ∑ e ∈ cutEdges U, y e) := by
  classical
  intro xe F T y
  have hxsym := hx.2.1
  have hx0 : ∀ e, 0 ≤ xe e := fun e => hx.1 e.1.1 e.1.2
  have hcut_lt2 : ∀ i : Fin (C.k + 1), ∑ f ∈ cutEdges (C.V i), xe f < 2 := fun i =>
    ((hCnarrow (C.V i)).mpr ⟨i, rfl⟩).2.2
  have hterm3_nn : ∀ i e, 0 ≤ β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) *
      (if e = leEdge i then 1 else 0) := fun i e => by
    have h2 : 0 ≤ 2 - ∑ f ∈ cutEdges (C.V i), xe f := by linarith [hcut_lt2 i]
    have h3 : (0 : ℝ) ≤ if e = leEdge i then 1 else 0 := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hβ0 h2) h3
  have hterm4_nn : ∀ i e, 0 ≤ max 0 (β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) - α) *
      vVec i e := fun i e => mul_nonneg (le_max_left _ _) (hv0 i e)
  refine ⟨fun e => ?_, fun U hUtcut => ?_⟩
  · dsimp only [y]
    have h1 : 0 ≤ β * xe e := mul_nonneg hβ0 (hx0 e)
    have h2 : 0 ≤ α * indVec S e :=
      mul_nonneg hα0 (by unfold indVec; split_ifs <;> norm_num)
    have h3 : 0 ≤ ∑ i ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) *
        (if e = leEdge i then 1 else 0) := sum_nonneg fun i _ => hterm3_nn i e
    have h4 : 0 ≤ ∑ i ∈ univ.filter (fun i => i ∉ act),
        max 0 (β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) - α) * vVec i e :=
      sum_nonneg fun i _ => hterm4_nn i e
    linarith
  · have hy_sum : ∀ W : Finset (Fin (m + 2)), ∑ e ∈ cutEdges W, y e =
        β * (∑ e ∈ cutEdges W, xe e) + α * ((S ∩ cutEdges W).card : ℝ) +
        (∑ i ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) *
          (if leEdge i ∈ cutEdges W then 1 else 0)) +
        (∑ i ∈ univ.filter (fun i => i ∉ act),
          max 0 (β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) - α) *
          (∑ e ∈ cutEdges W, vVec i e)) := by
      intro W
      dsimp only [y]
      simp_rw [sum_add_distrib, ← mul_sum]
      have hS_ind : ∑ e ∈ cutEdges W, indVec S e = ((S ∩ cutEdges W).card : ℝ) := by
        unfold indVec; rw [sum_boole]; norm_cast; rw [filter_mem_eq_inter, inter_comm]
      rw [hS_ind]
      congr 1
      · congr 1
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, sum_ite_eq']
      · rw [sum_comm]
        refine sum_congr rfl fun i _ => by rw [← mul_sum]
    have hW_case : ∀ W : Finset (Fin (m + 2)), Odd (W ∩ T).card → s ∈ W → t ∉ W →
        1 ≤ ∑ e ∈ cutEdges W, y e := by
      intro W hWt hsW htW
      have hF_even : Even (F ∩ cutEdges W).card := by
        have hstW : W ∩ {s, t} = {s} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩
            · rfl
            · exact absurd hv htW
          · rintro rfl; exact ⟨hsW, Or.inl rfl⟩
        have hEq : W ∩ T = symmDiff (W ∩ oddVerts F) {s} := by
          dsimp only [T]; rw [← hstW]; ext v; simp only [mem_inter, mem_symmDiff]; tauto
        rw [hEq, odd_card_symmDiff, card_singleton] at hWt
        rw [← Nat.not_odd_iff_even, ← odd_inter_oddVerts_iff]
        have h1 : Odd 1 := odd_one
        tauto
      rw [hy_sum W]
      by_cases hactW : ∃ i ∈ act, C.V i = W
      · rcases hactW with ⟨i, hiact, rfl⟩
        have hS1 : (S ∩ cutEdges (C.V i)).card = 1 := by rw [hleEdge i hiact, card_singleton]
        have hle_cut : leEdge i ∈ cutEdges (C.V i) := by
          have hm : leEdge i ∈ S ∩ cutEdges (C.V i) := by
            rw [hleEdge i hiact]; exact mem_singleton_self _
          exact (mem_inter.mp hm).2
        have ht3_ge : β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) ≤
            ∑ j ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) *
              (if leEdge j ∈ cutEdges (C.V i) then 1 else 0) := by
          have h1 := single_le_sum (f := fun j =>
            β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) *
              (if leEdge j ∈ cutEdges (C.V i) then 1 else 0))
            (fun j _ => by
              have h2 : 0 ≤ 2 - ∑ f ∈ cutEdges (C.V j), xe f := by linarith [hcut_lt2 j]
              exact mul_nonneg (mul_nonneg hβ0 h2) (by split_ifs <;> norm_num)) hiact
          simpa [hle_cut] using h1
        have ht4_nn : 0 ≤ ∑ j ∈ univ.filter (fun j => j ∉ act),
            max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
              ∑ e ∈ cutEdges (C.V i), vVec j e :=
          sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (sum_nonneg fun e _ => hv0 j e)
        rw [hS1, Nat.cast_one]
        have hdist : β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) =
            2 * β - β * ∑ e ∈ cutEdges (C.V i), xe e := by ring
        linarith only [hdist, hαβ, ht3_ge, ht4_nn]
      · have hS_ge2 : 2 ≤ (S ∩ cutEdges W).card := by
          by_cases hFpos : 0 < (F ∩ cutEdges W).card
          · have hFge2 : 2 ≤ (F ∩ cutEdges W).card := by
              rcases hF_even with ⟨k, hk⟩; omega
            have hFsub : F ∩ cutEdges W ⊆ S ∩ cutEdges W :=
              inter_subset_inter_right sdiff_subset
            exact hFge2.trans (card_le_card hFsub)
          · have hF0 : F ∩ cutEdges W = ∅ := card_eq_zero.mp (by omega)
            have hSne : (S ∩ cutEdges W).Nonempty := by
              have hr := hS.2 s t
              have hcross : ∀ x y, reachOf S x y → x ∈ W → y ∉ W → (S ∩ cutEdges W).Nonempty := by
                intro x y hxy hx hy
                induction hxy with
                | refl => exact absurd hx hy
                | @tail y1 y2 _ hab ih =>
                  by_cases hy1 : y1 ∈ W
                  · rcases hab with ⟨e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                    · exact ⟨e, mem_inter.mpr ⟨heS, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hy1, hy⟩⟩⟩⟩
                    · exact ⟨e, mem_inter.mpr ⟨heS, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hy1, hy⟩⟩⟩⟩
                  · exact ih hy1
              exact hcross s t hr hsW htW
            by_contra hlt2
            have hS1 : (S ∩ cutEdges W).card = 1 := by have := card_pos.mpr hSne; omega
            obtain ⟨e, heeq⟩ := card_eq_one.mp hS1
            have he_mem : e ∈ S ∩ cutEdges W := heeq.symm ▸ mem_singleton_self e
            have he_not_F : e ∉ F := fun h =>
              notMem_empty e (hF0 ▸ mem_inter.mpr ⟨h, (mem_inter.mp he_mem).2⟩)
            have he_in_L : e ∈ act.image leEdge := by
              dsimp only [F] at he_not_F
              by_contra hnot
              exact he_not_F (mem_sdiff.mpr ⟨(mem_inter.mp he_mem).1, hnot⟩)
            rcases mem_image.mp he_in_L with ⟨i, hiact, rfl⟩
            have hsCi : s ∈ C.V i := C.mono (Fin.zero_le i) (hC0.symm ▸ mem_singleton_self s)
            have htCi : t ∉ C.V i := fun h => by
              have := C.mono (Fin.le_last i) h; rw [hClast] at this; simp at this
            have hWeq : W = C.V i := spanningTree_erase_cut_unique (by omega) hS
              (mem_inter.mp he_mem).1 hsW htW hsCi htCi heeq (hleEdge i hiact)
            exact hactW ⟨i, hiact, hWeq.symm⟩
        have hS_ge2r : (2 : ℝ) ≤ ((S ∩ cutEdges W).card : ℝ) := by exact_mod_cast hS_ge2
        have hαS : 2 * α ≤ α * ((S ∩ cutEdges W).card : ℝ) := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hS_ge2r hα0
        have ht3_nn : 0 ≤ ∑ j ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) *
            (if leEdge j ∈ cutEdges W then 1 else 0) :=
          sum_nonneg fun j _ => by
            have h2 : 0 ≤ 2 - ∑ f ∈ cutEdges (C.V j), xe f := by linarith [hcut_lt2 j]
            exact mul_nonneg (mul_nonneg hβ0 h2) (by split_ifs <;> norm_num)
        by_cases hnar : ∑ e ∈ cutEdges W, xe e < 2
        · obtain ⟨i, hiW⟩ := (hCnarrow W).mp ⟨hsW, htW, hnar⟩
          have hinot : i ∉ act := fun h => hactW ⟨i, h, hiW⟩
          have ht4_ge : max 0 (β * (2 - ∑ f ∈ cutEdges W, xe f) - α) ≤
              ∑ j ∈ univ.filter (fun j => j ∉ act),
                max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
                  ∑ e ∈ cutEdges W, vVec j e := by
            have hmem : i ∈ univ.filter (fun j => j ∉ act) :=
              mem_filter.mpr ⟨mem_univ i, hinot⟩
            have hterm : max 0 (β * (2 - ∑ f ∈ cutEdges W, xe f) - α) =
                max 0 (β * (2 - ∑ f ∈ cutEdges (C.V i), xe f) - α) *
                  ∑ e ∈ cutEdges W, vVec i e := by
              rw [← hiW, hv1 i, mul_one]
            rw [hterm]
            exact single_le_sum (f := fun j =>
              max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
                ∑ e ∈ cutEdges W, vVec j e)
              (fun j _ => mul_nonneg (le_max_left _ _) (sum_nonneg fun e _ => hv0 j e)) hmem
          have hmax_ge : β * (2 - ∑ f ∈ cutEdges W, xe f) - α ≤
              max 0 (β * (2 - ∑ f ∈ cutEdges W, xe f) - α) := le_max_right _ _
          have hdist : β * (2 - ∑ f ∈ cutEdges W, xe f) =
              2 * β - β * ∑ e ∈ cutEdges W, xe e := by ring
          linarith only [hdist, hαβ, hαS, ht3_nn, ht4_ge, hmax_ge]
        · have hcut2 : 2 ≤ ∑ e ∈ cutEdges W, xe e := not_lt.mp hnar
          have hβc : 2 * β ≤ β * ∑ e ∈ cutEdges W, xe e := by
            simpa [mul_comm] using mul_le_mul_of_nonneg_left hcut2 hβ0
          have ht4_nn : 0 ≤ ∑ j ∈ univ.filter (fun j => j ∉ act),
              max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
                ∑ e ∈ cutEdges W, vVec j e :=
            sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (sum_nonneg fun e _ => hv0 j e)
          linarith only [hα0, hαβ, hαS, hβc, ht3_nn, ht4_nn]
    by_cases hsU : s ∈ U <;> by_cases htU : t ∈ U
    · have hF_odd : Odd (F ∩ cutEdges U).card := by
        have hstU : U ∩ {s, t} = {s, t} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl)
            · exact ⟨hsU, Or.inl rfl⟩
            · exact ⟨htU, Or.inr rfl⟩
        have hEq : U ∩ T = symmDiff (U ∩ oddVerts F) {s, t} := by
          dsimp only [T]; rw [← hstU]; ext v; simp only [mem_inter, mem_symmDiff]; tauto
        rw [hEq, odd_card_symmDiff, card_pair hst] at hUtcut
        rw [← odd_inter_oddVerts_iff]
        have h2 : ¬ Odd 2 := by simp
        tauto
      have hS_ge1 : (1 : ℝ) ≤ ((S ∩ cutEdges U).card : ℝ) := by
        have hF1 : 1 ≤ (F ∩ cutEdges U).card := by rcases hF_odd with ⟨k, hk⟩; omega
        have hS1 : 1 ≤ (S ∩ cutEdges U).card :=
          hF1.trans (card_le_card (inter_subset_inter_right sdiff_subset))
        exact_mod_cast hS1
      have hUc_ne : Uᶜ.Nonempty := by
        have hne : (F ∩ cutEdges U).Nonempty := by
          rcases hF_odd with ⟨k, hk⟩; exact card_pos.mp (by omega)
        rcases hne with ⟨e, he⟩
        rcases (mem_filter.mp (mem_inter.mp he).2).2 with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact ⟨e.1.2, mem_compl.mpr h2⟩
        · exact ⟨e.1.1, mem_compl.mpr h1⟩
      have hcut2 : 2 ≤ ∑ e ∈ cutEdges U, xe e := by
        rw [← cutEdges_compl, ← cutValue_eq_sum_cutEdges hxsym]
        exact hx.2.2.2.2.2.2.1 Uᶜ hUc_ne (by simp [hsU]) (by simp [htU])
      rw [hy_sum U]
      have hβc : 2 * β ≤ β * ∑ e ∈ cutEdges U, xe e := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hcut2 hβ0
      have hαS : α ≤ α * ((S ∩ cutEdges U).card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hS_ge1 hα0
      have ht3_nn : 0 ≤ ∑ j ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) *
          (if leEdge j ∈ cutEdges U then 1 else 0) := sum_nonneg fun j _ => by
        have h2 : 0 ≤ 2 - ∑ f ∈ cutEdges (C.V j), xe f := by linarith [hcut_lt2 j]
        exact mul_nonneg (mul_nonneg hβ0 h2) (by split_ifs <;> norm_num)
      have ht4_nn : 0 ≤ ∑ j ∈ univ.filter (fun j => j ∉ act),
          max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
            ∑ e ∈ cutEdges U, vVec j e :=
        sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (sum_nonneg fun e _ => hv0 j e)
      linarith only [hαβ, hβc, hαS, ht3_nn, ht4_nn]
    · exact hW_case U hUtcut hsU htU
    · have hUct : Odd (Uᶜ ∩ T).card := by
        have hTeven : Even T.card := by
          have hFev : ¬ Odd (oddVerts F).card := by
            have := odd_inter_oddVerts_iff F univ
            rw [univ_inter, cutEdges_univ, inter_empty, card_empty] at this
            simpa using this
          have hst2 : ¬ Odd ({s, t} : Finset (Fin (m + 2))).card := by
            rw [card_pair hst]; simp
          rw [← Nat.not_odd_iff_even]
          have := odd_card_symmDiff (oddVerts F) {s, t}
          dsimp only [T]; tauto
        have hpart : (U ∩ T).card + (Uᶜ ∩ T).card = T.card := by
          have hdisj : Disjoint (U ∩ T) (Uᶜ ∩ T) :=
            disjoint_compl_right.mono inter_subset_left inter_subset_left
          have hun : (U ∩ T) ∪ (Uᶜ ∩ T) = T := by
            ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
          rw [← card_union_of_disjoint hdisj, hun]
        rcases hTeven with ⟨k, hk⟩
        rcases hUtcut with ⟨j, hj⟩
        exact ⟨k - j - 1, by omega⟩
      rw [← cutEdges_compl]
      exact hW_case Uᶜ hUct (mem_compl.mpr hsU) (by simp [htU])
    · have hF_odd : Odd (F ∩ cutEdges U).card := by
        have hEq : U ∩ T = U ∩ oddVerts F := by
          dsimp only [T]
          ext v; simp only [mem_inter, mem_symmDiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hv, ⟨h1, _⟩ | ⟨rfl | rfl, _⟩⟩
            · exact ⟨hv, h1⟩
            · exact absurd hv hsU
            · exact absurd hv htU
          · rintro ⟨hv, h1⟩
            exact ⟨hv, Or.inl ⟨h1, fun h => by rcases h with rfl | rfl; exact hsU hv; exact htU hv⟩⟩
        rw [hEq, odd_inter_oddVerts_iff] at hUtcut
        exact hUtcut
      have hS_ge1 : (1 : ℝ) ≤ ((S ∩ cutEdges U).card : ℝ) := by
        have hF1 : 1 ≤ (F ∩ cutEdges U).card := by rcases hF_odd with ⟨k, hk⟩; omega
        have hS1 : 1 ≤ (S ∩ cutEdges U).card :=
          hF1.trans (card_le_card (inter_subset_inter_right sdiff_subset))
        exact_mod_cast hS1
      have hUne : U.Nonempty := by
        have hne : (F ∩ cutEdges U).Nonempty := by
          rcases hF_odd with ⟨k, hk⟩; exact card_pos.mp (by omega)
        rcases hne with ⟨e, he⟩
        rcases (mem_filter.mp (mem_inter.mp he).2).2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨e.1.1, h1⟩
        · exact ⟨e.1.2, h2⟩
      have hcut2 : 2 ≤ ∑ e ∈ cutEdges U, xe e := by
        rw [← cutValue_eq_sum_cutEdges hxsym]
        exact hx.2.2.2.2.2.2.1 U hUne hsU htU
      rw [hy_sum U]
      have hβc : 2 * β ≤ β * ∑ e ∈ cutEdges U, xe e := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hcut2 hβ0
      have hαS : α ≤ α * ((S ∩ cutEdges U).card : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hS_ge1 hα0
      have ht3_nn : 0 ≤ ∑ j ∈ act, β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) *
          (if leEdge j ∈ cutEdges U then 1 else 0) := sum_nonneg fun j _ => by
        have h2 : 0 ≤ 2 - ∑ f ∈ cutEdges (C.V j), xe f := by linarith [hcut_lt2 j]
        exact mul_nonneg (mul_nonneg hβ0 h2) (by split_ifs <;> norm_num)
      have ht4_nn : 0 ≤ ∑ j ∈ univ.filter (fun j => j ∉ act),
          max 0 (β * (2 - ∑ f ∈ cutEdges (C.V j), xe f) - α) *
            ∑ e ∈ cutEdges U, vVec j e :=
        sum_nonneg fun j _ => mul_nonneg (le_max_left _ _) (sum_nonneg fun e _ => hv0 j e)
      linarith only [hαβ, hβc, hαS, ht3_nn, ht4_nn]

private lemma tv_lemma3 {m : ℕ} {c : Fin (m + 2) → Fin (m + 2) → ℝ} (hc : IsMetric c)
    {s t : Fin (m + 2)} {x : Fin (m + 2) → Fin (m + 2) → ℝ} (hx : LPFeasible s t x)
    (C : Chain (m + 2)) (hC0 : C.V 0 = {s}) (hClast : C.V (Fin.last C.k) = ({t} : Finset _)ᶜ)
    (act : Finset (Fin (C.k + 1))) (leEdge : Fin (C.k + 1) → Edge (m + 2)) :
    let xe := toEdgeVec x
    let ce : Edge (m + 2) → ℝ := fun e => c e.1.1 e.1.2
    let crossed : Edge (m + 2) → Finset (Fin (C.k + 1)) :=
      fun e => act.filter fun i => e ∈ cutEdges (C.V i)
    let bonus : Edge (m + 2) → ℝ := fun e =>
      (∑ i ∈ crossed e, 2 * ce (leEdge i)) -
        if h : (crossed e).Nonempty then
          ((crossed e).image fun i => 2 * ce (leEdge i)).max' (h.image _)
        else 0
    ∑ e : Edge (m + 2), (ce e + bonus e) * xe e ≤
      (∑ e : Edge (m + 2), ce e * xe e) +
        ∑ i ∈ act, 2 * ((∑ e ∈ cutEdges (C.V i), xe e) - 1) * ce (leEdge i) := by
  classical
  intro xe ce crossed bonus
  have hxsym := hx.2.1
  have hx0 : ∀ e, 0 ≤ xe e := fun e => hx.1 e.1.1 e.1.2
  have hce0 : ∀ e, 0 ≤ ce e := fun e => hc.1 e.1.1 e.1.2
  let maxVal : Edge (m + 2) → ℝ := fun e =>
    if h : (crossed e).Nonempty then
      ((crossed e).image fun i => ce (leEdge i)).max' (h.image _)
    else 0
  have hbonus_eq : ∀ e : Edge (m + 2),
      bonus e = (∑ i ∈ crossed e, 2 * ce (leEdge i)) - 2 * maxVal e := by
    intro e
    dsimp only [bonus, maxVal]
    by_cases h : (crossed e).Nonempty
    · simp only [h, dite_true]
      congr 1
      have hle1 : ((crossed e).image fun i => 2 * ce (leEdge i)).max' (h.image _) ≤
          2 * ((crossed e).image fun i => ce (leEdge i)).max' (h.image _) := by
        apply max'_le
        intro y hy
        rcases mem_image.mp hy with ⟨i, hi, rfl⟩
        have := le_max' ((crossed e).image fun j => ce (leEdge j)) _ (mem_image_of_mem _ hi)
        linarith
      have hle2 : 2 * ((crossed e).image fun i => ce (leEdge i)).max' (h.image _) ≤
          ((crossed e).image fun i => 2 * ce (leEdge i)).max' (h.image _) := by
        rcases mem_image.mp (max'_mem ((crossed e).image fun j => ce (leEdge j)) (h.image _)) with
          ⟨i, hi, hi_eq⟩
        rw [← hi_eq]
        exact le_max' ((crossed e).image fun j => 2 * ce (leEdge j)) _ (mem_image_of_mem _ hi)
      linarith
    · simp only [h, dite_false, mul_zero]
  have hswap : ∑ e : Edge (m + 2), (∑ i ∈ crossed e, 2 * ce (leEdge i)) * xe e =
      ∑ i ∈ act, 2 * (∑ e ∈ cutEdges (C.V i), xe e) * ce (leEdge i) := by
    have h1 : ∀ e : Edge (m + 2), (∑ i ∈ crossed e, 2 * ce (leEdge i)) * xe e =
        ∑ i ∈ act, if e ∈ cutEdges (C.V i) then 2 * ce (leEdge i) * xe e else 0 := by
      intro e
      dsimp only [crossed]
      rw [sum_mul, sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hflt : (univ.filter fun e : Edge (m + 2) => e ∈ cutEdges (C.V i)) = cutEdges (C.V i) := by
      ext e; simp
    rw [← sum_filter, hflt, ← mul_sum]
    ring
  have hmax_ge : ∑ i ∈ act, ce (leEdge i) ≤ ∑ e : Edge (m + 2), maxVal e * xe e := by
    obtain ⟨π, hanti⟩ := exists_anti_equiv (E := act) (fun a => ce (leEdge a.1))
    let q := Fintype.card act
    let cv : Fin q → ℝ := fun k => ce (leEdge (π k).1)
    let d : Fin q → ℝ := fun k => if h : k.1 + 1 < q then cv k - cv ⟨k.1 + 1, h⟩ else cv k
    have hd_nn : ∀ k : Fin q, 0 ≤ d k := fun k => by
      dsimp only [d]
      split_ifs with h
      · have := hanti k ⟨k.1 + 1, h⟩ (Nat.le_succ _); dsimp only [cv]; linarith
      · exact hce0 _
    let Ak : Fin q → Finset (Edge (m + 2)) := fun k =>
      (univ.filter fun j : Fin q => j ≤ k).biUnion fun j => cutEdges (C.V (π j).1)
    have hAk_ge : ∀ k : Fin q, ((k.1 + 1 : ℕ) : ℝ) ≤ ∑ e ∈ Ak k, xe e := by
      intro k
      let Sk : Finset (Fin (C.k + 1)) :=
        (univ.filter fun j : Fin q => j ≤ k).image fun j => (π j).1
      have hSk_card : Sk.card = k.1 + 1 := by
        have hinj : Set.InjOn (fun j : Fin q => (π j).1)
            (univ.filter fun j : Fin q => j ≤ k : Finset (Fin q)) := by
          intro j1 _ j2 _ heq
          exact π.injective (Subtype.ext heq)
        rw [card_image_of_injOn hinj]
        have haux : ∀ r ≤ q, (univ.filter fun j : Fin q => j.1 < r).card = r := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have hflt : univ.filter (fun j : Fin q => j.1 < r + 1) =
                insert ⟨r, hr⟩ (univ.filter fun j : Fin q => j.1 < r) := by
              ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
            rw [hflt, card_insert_of_notMem (by simp), ih (Nat.le_of_lt hr)]
        have hflt_eq : (univ.filter fun j : Fin q => j ≤ k) =
            (univ.filter fun j : Fin q => j.1 < k.1 + 1) := by
          ext j; simp only [mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
        rw [hflt_eq, haux (k.1 + 1) k.2]
      let emb : Fin (k.1 + 1) ↪o Fin (C.k + 1) := Sk.orderEmbOfFin hSk_card
      let blkLvl (v : Fin (m + 2)) : ℕ := (Sk.filter fun i => v ∉ C.V i).card
      have hblk_lt : ∀ v, blkLvl v < k.1 + 2 := fun v => by
        have := (card_le_card (filter_subset (fun i => v ∉ C.V i) Sk)).trans (le_of_eq hSk_card)
        dsimp only [blkLvl]; omega
      have hblk_iff : ∀ (v : Fin (m + 2)) (r : Fin (k.1 + 1)),
          blkLvl v ≤ r.1 ↔ v ∈ C.V (emb r) := by
        intro v r
        have hcard_lt : (univ.filter fun j : Fin (k.1 + 1) => j.1 < r.1).card = r.1 := by
          have haux : ∀ d ≤ k.1 + 1, (univ.filter fun j : Fin (k.1 + 1) => j.1 < d).card = d := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have hflt : univ.filter (fun j : Fin (k.1 + 1) => j.1 < d + 1) =
                  insert ⟨d, hd⟩ (univ.filter fun j : Fin (k.1 + 1) => j.1 < d) := by
                ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
              rw [hflt, card_insert_of_notMem (by simp), ih (Nat.le_of_lt hd)]
          exact haux r.1 (Nat.le_of_lt r.2)
        have hflt_img : Sk.filter (fun i => v ∉ C.V i) =
            (univ.filter fun j : Fin (k.1 + 1) => v ∉ C.V (emb j)).image emb := by
          ext i
          simp only [mem_filter, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hi, hv⟩
            have hmem : i ∈ Set.range emb := by
              rw [range_orderEmbOfFin Sk hSk_card]; exact mem_coe.mpr hi
            rcases hmem with ⟨j, rfl⟩
            exact ⟨j, hv, rfl⟩
          · rintro ⟨j, hv, rfl⟩
            have hmem : emb j ∈ (Sk : Set (Fin (C.k + 1))) := by
              rw [← range_orderEmbOfFin Sk hSk_card]; exact Set.mem_range_self j
            exact ⟨mem_coe.mp hmem, hv⟩
        have hceq : blkLvl v = (univ.filter fun j : Fin (k.1 + 1) => v ∉ C.V (emb j)).card := by
          dsimp only [blkLvl]; rw [hflt_img, card_image_of_injective _ emb.injective]
        rw [hceq]
        constructor
        · intro hle
          by_contra hnot
          have hsub : univ.filter (fun j : Fin (k.1 + 1) => j.1 < r.1 + 1) ⊆
              univ.filter (fun j : Fin (k.1 + 1) => v ∉ C.V (emb j)) := by
            intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            intro hvj
            exact hnot (C.mono (emb.monotone (show j ≤ r from Nat.lt_succ_iff.mp hj)) hvj)
          have hcl := card_le_card hsub
          have hflt : univ.filter (fun j : Fin (k.1 + 1) => j.1 < r.1 + 1) =
              insert r (univ.filter fun j : Fin (k.1 + 1) => j.1 < r.1) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hflt, card_insert_of_notMem (by simp), hcard_lt] at hcl
          omega
        · intro hv
          have hsub : univ.filter (fun j : Fin (k.1 + 1) => v ∉ C.V (emb j)) ⊆
              univ.filter (fun j : Fin (k.1 + 1) => j.1 < r.1) := by
            intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            by_contra hge
            exact hj (C.mono (emb.monotone (show r ≤ j from not_lt.mp hge)) hv)
          exact (card_le_card hsub).trans (le_of_eq hcard_lt)
      let B : Fin (k.1 + 2) → Finset (Fin (m + 2)) := fun r =>
        univ.filter fun v => blkLvl v = r.1
      have hAk_iff : ∀ e : Edge (m + 2), e ∈ Ak k ↔ blkLvl e.1.1 ≠ blkLvl e.1.2 := by
        intro e
        have h1 : e ∈ Ak k ↔ ∃ i ∈ Sk, e ∈ cutEdges (C.V i) := by
          simp only [Ak, Sk, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, he⟩; exact ⟨(π j).1, ⟨j, hj, rfl⟩, he⟩
          · rintro ⟨_, ⟨j, hj, rfl⟩, he⟩; exact ⟨j, hj, he⟩
        rw [h1]
        constructor
        · rintro ⟨i, hiSk, hecut⟩ heq
          have hmem : i ∈ Set.range emb := by
            rw [range_orderEmbOfFin Sk hSk_card]; exact mem_coe.mpr hiSk
          rcases hmem with ⟨r, rfl⟩
          rcases (mem_filter.mp hecut).2 with ⟨h1', h2'⟩ | ⟨h2', h1'⟩
          · exact h2' ((hblk_iff e.1.2 r).mp (heq ▸ (hblk_iff e.1.1 r).mpr h1'))
          · exact h1' ((hblk_iff e.1.1 r).mp (heq.symm ▸ (hblk_iff e.1.2 r).mpr h2'))
        · intro hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · let r : Fin (k.1 + 1) := ⟨blkLvl e.1.1, by have := hblk_lt e.1.2; omega⟩
            have hrSk : emb r ∈ Sk := by
              have hmem : emb r ∈ (Sk : Set (Fin (C.k + 1))) := by
                rw [← range_orderEmbOfFin Sk hSk_card]; exact Set.mem_range_self r
              exact mem_coe.mp hmem
            refine ⟨emb r, hrSk, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨?_, ?_⟩⟩⟩
            · exact (hblk_iff e.1.1 r).mp (by simp [r])
            · exact mt (hblk_iff e.1.2 r).mpr (by simp [r]; omega)
          · let r : Fin (k.1 + 1) := ⟨blkLvl e.1.2, by have := hblk_lt e.1.1; omega⟩
            have hrSk : emb r ∈ Sk := by
              have hmem : emb r ∈ (Sk : Set (Fin (C.k + 1))) := by
                rw [← range_orderEmbOfFin Sk hSk_card]; exact Set.mem_range_self r
              exact mem_coe.mp hmem
            refine ⟨emb r, hrSk, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨?_, ?_⟩⟩⟩
            · exact (hblk_iff e.1.2 r).mp (by simp [r])
            · exact mt (hblk_iff e.1.1 r).mpr (by simp [r]; omega)
      have h2Ak : 2 * ∑ e ∈ Ak k, xe e = ∑ r : Fin (k.1 + 2), ∑ e ∈ cutEdges (B r), xe e := by
        have hLHS : 2 * ∑ e ∈ Ak k, xe e =
            ∑ e : Edge (m + 2), if blkLvl e.1.1 ≠ blkLvl e.1.2 then 2 * xe e else 0 := by
          have hflt : (univ.filter fun e : Edge (m + 2) => e ∈ Ak k) = Ak k := by ext e; simp
          conv_lhs => rw [← hflt, sum_filter, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          simp only [hAk_iff e]; split_ifs <;> ring
        have hRHS : ∑ r : Fin (k.1 + 2), ∑ e ∈ cutEdges (B r), xe e =
            ∑ e : Edge (m + 2), ∑ r : Fin (k.1 + 2),
              if e ∈ cutEdges (B r) then xe e else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          have hflt : (univ.filter fun e : Edge (m + 2) => e ∈ cutEdges (B r)) =
              cutEdges (B r) := by
            ext e; simp
          conv_lhs => rw [← hflt]
          rw [sum_filter]
        rw [hLHS, hRHS]
        refine sum_congr rfl fun e _ => ?_
        by_cases heq : blkLvl e.1.1 = blkLvl e.1.2
        · simp only [heq, ne_eq, not_true_eq_false, ite_false]
          symm
          refine sum_eq_zero fun r _ => ?_
          have hnot : e ∉ cutEdges (B r) := by
            simp only [cutEdges, B, mem_filter, mem_univ, true_and, heq]
            tauto
          simp [hnot]
        · simp only [heq, ne_eq, not_false_eq_true, ite_true]
          let r1 : Fin (k.1 + 2) := ⟨blkLvl e.1.1, hblk_lt e.1.1⟩
          let r2 : Fin (k.1 + 2) := ⟨blkLvl e.1.2, hblk_lt e.1.2⟩
          have hr12 : r1 ≠ r2 := fun h => heq (congrArg Fin.val h)
          have hiff_r : ∀ r : Fin (k.1 + 2), e ∈ cutEdges (B r) ↔ r = r1 ∨ r = r2 := by
            intro r
            simp only [cutEdges, B, mem_filter, mem_univ, true_and, Fin.ext_iff, r1, r2]
            omega
          have hrew : ∀ r : Fin (k.1 + 2),
              (if e ∈ cutEdges (B r) then xe e else 0) =
                (if r = r1 then xe e else 0) + (if r = r2 then xe e else 0) := by
            intro r
            simp only [hiff_r r]
            by_cases h1 : r = r1
            · subst h1; simp [hr12]
            · by_cases h2 : r = r2
              · subst h2; simp [hr12.symm]
              · simp [h1, h2]
          simp_rw [hrew, sum_add_distrib, sum_ite_eq']
          simp; ring
      have hB_ge : ∀ r : Fin (k.1 + 2),
          (if r.1 = 0 ∨ r.1 = k.1 + 1 then (1 : ℝ) else 2) ≤ ∑ e ∈ cutEdges (B r), xe e := by
        intro r
        by_cases hr0 : r.1 = 0
        · simp only [hr0, true_or, ite_true]
          have hB0 : B r = C.V (emb 0) := by
            ext v
            simp only [B, mem_filter, mem_univ, true_and, hr0, ← hblk_iff v 0]
            simp
          rw [hB0, ← cutValue_eq_sum_cutEdges hxsym]
          have hs_in : s ∈ C.V (emb 0) := C.mono (Fin.zero_le _) (hC0.symm ▸ mem_singleton_self s)
          have ht_out : t ∉ C.V (emb 0) := fun h => by
            have := C.mono (Fin.le_last _) h; rw [hClast] at this; simp at this
          exact hx.2.2.2.2.2.2.2 (C.V (emb 0)) hs_in ht_out
        · by_cases hrl : r.1 = k.1 + 1
          · simp only [hrl, or_true, ite_true]
            have hBl : B r = (C.V (emb (Fin.last k.1)))ᶜ := by
              ext v
              simp only [B, mem_filter, mem_univ, true_and, hrl, mem_compl,
                ← hblk_iff v (Fin.last k.1)]
              have := hblk_lt v
              simp only [Fin.val_last]
              omega
            rw [hBl, cutEdges_compl, ← cutValue_eq_sum_cutEdges hxsym]
            have hs_in : s ∈ C.V (emb (Fin.last k.1)) :=
              C.mono (Fin.zero_le _) (hC0.symm ▸ mem_singleton_self s)
            have ht_out : t ∉ C.V (emb (Fin.last k.1)) := fun h => by
              have := C.mono (Fin.le_last _) h; rw [hClast] at this; simp at this
            exact hx.2.2.2.2.2.2.2 _ hs_in ht_out
          · simp only [hr0, hrl, or_self, ite_false]
            let rprev : Fin (k.1 + 1) := ⟨r.1 - 1, by omega⟩
            let rcurr : Fin (k.1 + 1) := ⟨r.1, by omega⟩
            have hBmid : B r = C.V (emb rcurr) \ C.V (emb rprev) := by
              ext v
              simp only [B, mem_filter, mem_univ, true_and, mem_sdiff,
                ← hblk_iff v rcurr, ← hblk_iff v rprev, rcurr, rprev]
              omega
            have hBne : (B r).Nonempty := by
              rw [hBmid]
              have hss := C.strict_mono_lt (emb.strictMono
                (show rprev < rcurr from Fin.mk_lt_mk.mpr (by omega)))
              obtain ⟨v, hv1, hv2⟩ := exists_of_ssubset hss
              exact ⟨v, mem_sdiff.mpr ⟨hv1, hv2⟩⟩
            have hs_out : s ∉ B r := by
              rw [hBmid, mem_sdiff]
              rintro ⟨_, hnot⟩
              exact hnot (C.mono (Fin.zero_le _) (hC0.symm ▸ mem_singleton_self s))
            have ht_out : t ∉ B r := by
              rw [hBmid, mem_sdiff]
              rintro ⟨hin, _⟩
              have := C.mono (Fin.le_last _) hin; rw [hClast] at this; simp at this
            rw [← cutValue_eq_sum_cutEdges hxsym]
            exact hx.2.2.2.2.2.2.1 (B r) hBne hs_out ht_out
      have hsum_lb : ∑ r : Fin (k.1 + 2),
          (if r.1 = 0 ∨ r.1 = k.1 + 1 then (1 : ℝ) else 2) = 2 * ((k.1 + 1 : ℕ) : ℝ) := by
        have hrew : ∀ r : Fin (k.1 + 2),
            (if r.1 = 0 ∨ r.1 = k.1 + 1 then (1 : ℝ) else 2) =
              2 - (if r = 0 then (1 : ℝ) else 0) -
                (if r = Fin.last (k.1 + 1) then (1 : ℝ) else 0) := by
          intro r
          have hne0l : (0 : Fin (k.1 + 2)) ≠ Fin.last (k.1 + 1) := fun h => by
            have := congrArg Fin.val h; simp at this
          by_cases h0 : r = 0
          · subst h0; simp [hne0l]; norm_num
          · by_cases hl : r = Fin.last (k.1 + 1)
            · subst hl; simp [hne0l.symm]; norm_num
            · have h0' : r.1 ≠ 0 := fun h => h0 (Fin.ext h)
              have hl' : r.1 ≠ k.1 + 1 := fun h => hl (Fin.ext h)
              simp [h0, hl, h0', hl']
        simp_rw [hrew, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_ite_eq']
        simp
        ring
      have hge_tot := sum_le_sum fun r (_ : r ∈ univ) => hB_ge r
      rw [hsum_lb, ← h2Ak] at hge_tot
      linarith
    have hcv_tele : ∀ i : Fin q, cv i = ∑ k : Fin q, if i ≤ k then d k else 0 := by
      intro i
      have htele : ∀ r : ℕ, i.1 + r ≤ q →
          (∑ k ∈ univ.filter (fun k : Fin q => i.1 ≤ k.1 ∧ k.1 < i.1 + r), d k) =
            if h : i.1 + r < q then cv i - cv ⟨i.1 + r, h⟩ else cv i := by
        intro r
        induction r with
        | zero =>
          intro _
          have hlt : i.1 + 0 < q := by simp
          have hemp : univ.filter (fun k : Fin q => i.1 ≤ k.1 ∧ k.1 < i.1 + 0) = ∅ := by
            ext k; simp
          rw [hemp, sum_empty]; simp only [hlt, dite_true]
          have : (⟨i.1 + 0, hlt⟩ : Fin q) = i := Fin.ext (Nat.add_zero _)
          rw [this, sub_self]
        | succ r ih =>
          intro hr
          have hlt : i.1 + r < q := by omega
          have hflt : univ.filter (fun k : Fin q => i.1 ≤ k.1 ∧ k.1 < i.1 + (r + 1)) =
              insert ⟨i.1 + r, hlt⟩ (univ.filter fun k : Fin q => i.1 ≤ k.1 ∧ k.1 < i.1 + r) := by
            ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hflt, sum_insert (by simp), ih (Nat.le_of_lt hlt)]
          simp only [hlt, dite_true]
          dsimp only [d]
          by_cases hnext : i.1 + r + 1 < q
          · have hnext' : i.1 + (r + 1) < q := by omega
            simp only [hnext, hnext', dite_true]
            have : (⟨i.1 + r + 1, hnext⟩ : Fin q) = ⟨i.1 + (r + 1), hnext'⟩ :=
              Fin.ext (Nat.add_assoc i.1 r 1)
            rw [this]; ring
          · have hnext' : ¬ i.1 + (r + 1) < q := by omega
            simp only [hnext, hnext', dite_false]; ring
      have hN := htele (q - i.1) (by omega)
      have heqN : i.1 + (q - i.1) = q := by omega
      rw [heqN] at hN; simp only [lt_irrefl q, dite_false] at hN
      rw [← hN, ← sum_filter]
      congr 1; ext k; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
    have hmax_abel : ∀ e : Edge (m + 2),
        maxVal e = ∑ k : Fin q, if e ∈ Ak k then d k else 0 := by
      intro e
      by_cases hne : (crossed e).Nonempty
      · let hit : Finset (Fin q) := univ.filter fun j : Fin q => (π j).1 ∈ crossed e
        have hhit_ne : hit.Nonempty := by
          rcases hne with ⟨i, hi⟩
          have hiact : i ∈ act := (mem_filter.mp hi).1
          exact ⟨π.symm ⟨i, hiact⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩⟩
        let j0 := hit.min' hhit_ne
        have hj0_mem : j0 ∈ hit := min'_mem hit hhit_ne
        have hAk_e : ∀ k : Fin q, e ∈ Ak k ↔ j0 ≤ k := by
          intro k
          simp only [Ak, mem_biUnion, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hjk, hej⟩
            have hjhit : j ∈ hit := mem_filter.mpr ⟨mem_univ _,
              mem_filter.mpr ⟨(π j).2, hej⟩⟩
            exact (min'_le hit j hjhit).trans hjk
          · intro hj0k
            exact ⟨j0, hj0k, (mem_filter.mp (mem_filter.mp hj0_mem).2).2⟩
        have hmax_eq : maxVal e = cv j0 := by
          dsimp only [maxVal, cv]
          simp only [hne, dite_true]
          apply le_antisymm
          · apply max'_le
            intro y hy
            rcases mem_image.mp hy with ⟨i, hi, rfl⟩
            have hiact : i ∈ act := (mem_filter.mp hi).1
            let j := π.symm ⟨i, hiact⟩
            have hjhit : j ∈ hit := mem_filter.mpr ⟨mem_univ _, by simpa [j] using hi⟩
            have hle : j0 ≤ j := min'_le hit j hjhit
            have := hanti j0 j hle
            simpa [j] using this
          · exact le_max' ((crossed e).image fun i => ce (leEdge i)) _
              (mem_image_of_mem _ (mem_filter.mp hj0_mem).2)
        rw [hmax_eq, hcv_tele j0]
        refine sum_congr rfl fun k _ => by simp only [hAk_e k]
      · have hemp : ∀ k : Fin q, e ∉ Ak k := fun k hk => by
          rcases mem_biUnion.mp hk with ⟨j, _, hej⟩
          exact hne ⟨(π j).1, mem_filter.mpr ⟨(π j).2, hej⟩⟩
        dsimp only [maxVal]
        simp only [hne, dite_false]
        symm
        exact sum_eq_zero fun k _ => by simp [hemp k]
    have hsum_cv : ∑ i ∈ act, ce (leEdge i) = ∑ k : Fin q, d k * ((k.1 + 1 : ℕ) : ℝ) := by
      have h1 : ∑ i ∈ act, ce (leEdge i) = ∑ j : Fin q, cv j := by
        rw [← sum_attach act (fun i => ce (leEdge i))]
        exact (Equiv.sum_comp π (fun a : act => ce (leEdge a.1))).symm
      rw [h1]
      calc
        ∑ j : Fin q, cv j = ∑ j : Fin q, ∑ k : Fin q, if j ≤ k then d k else 0 :=
          sum_congr rfl fun j _ => hcv_tele j
        _ = ∑ k : Fin q, ∑ j : Fin q, if j ≤ k then d k else 0 := sum_comm
        _ = ∑ k : Fin q, d k * ((k.1 + 1 : ℕ) : ℝ) := by
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have haux : ∀ r ≤ q, (univ.filter fun j : Fin q => j.1 < r).card = r := by
            intro r
            induction r with
            | zero => intro _; simp
            | succ r ih =>
              intro hr
              have hflt : univ.filter (fun j : Fin q => j.1 < r + 1) =
                  insert ⟨r, hr⟩ (univ.filter fun j : Fin q => j.1 < r) := by
                ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
              rw [hflt, card_insert_of_notMem (by simp), ih (Nat.le_of_lt hr)]
          have hflt_eq : (univ.filter fun j : Fin q => j ≤ k) =
              (univ.filter fun j : Fin q => j.1 < k.1 + 1) := by
            ext j; simp only [mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
          rw [hflt_eq, haux (k.1 + 1) k.2]
    have hsum_max : ∑ e : Edge (m + 2), maxVal e * xe e =
        ∑ k : Fin q, d k * ∑ e ∈ Ak k, xe e := by
      simp_rw [hmax_abel, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have h1 : ∀ e : Edge (m + 2), (if e ∈ Ak k then d k else 0) * xe e =
          if e ∈ Ak k then d k * xe e else 0 := fun e => by split_ifs <;> ring
      simp_rw [h1, ← sum_filter]
      have hflt : (univ.filter fun e : Edge (m + 2) => e ∈ Ak k) = Ak k := by ext e; simp
      rw [hflt, ← mul_sum]
    rw [hsum_cv, hsum_max]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hAk_ge k) (hd_nn k)
  have hLHS : ∑ e : Edge (m + 2), (ce e + bonus e) * xe e =
      (∑ e : Edge (m + 2), ce e * xe e) +
      (∑ e : Edge (m + 2), (∑ i ∈ crossed e, 2 * ce (leEdge i)) * xe e) -
      2 * (∑ e : Edge (m + 2), maxVal e * xe e) := by
    simp_rw [hbonus_eq]
    have hpt : ∀ e : Edge (m + 2),
        (ce e + ((∑ i ∈ crossed e, 2 * ce (leEdge i)) - 2 * maxVal e)) * xe e =
          ce e * xe e + (∑ i ∈ crossed e, 2 * ce (leEdge i)) * xe e - 2 * (maxVal e * xe e) :=
      fun e => by ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hRHS : ∑ i ∈ act, 2 * ((∑ e ∈ cutEdges (C.V i), xe e) - 1) * ce (leEdge i) =
      (∑ i ∈ act, 2 * (∑ e ∈ cutEdges (C.V i), xe e) * ce (leEdge i)) -
        2 * (∑ i ∈ act, ce (leEdge i)) := by
    have hpt : ∀ i ∈ act, 2 * ((∑ e ∈ cutEdges (C.V i), xe e) - 1) * ce (leEdge i) =
        2 * (∑ e ∈ cutEdges (C.V i), xe e) * ce (leEdge i) - 2 * ce (leEdge i) :=
      fun i _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum]
  rw [hLHS, hswap, hRHS]
  linarith

end EulerianAndReconnection

section ZhongAverage

open Boundless.Problems.Curated.PathTSPIntegralityRatio

private def prefSum {α : Type*} (L : List (ℝ × α)) (r : ℕ) : ℝ :=
  ((L.take r).map Prod.fst).sum

private lemma prefSum_nonneg {α : Type*} :
    ∀ (L : List (ℝ × α)), (∀ p ∈ L, 0 < p.1) → ∀ r : ℕ, 0 ≤ prefSum L r := by
  intro L hpos r
  unfold prefSum
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact le_of_lt (hpos p (List.mem_of_mem_take hp))

private lemma prefSum_mono {α : Type*} :
    ∀ (L : List (ℝ × α)), (∀ p ∈ L, 0 < p.1) → ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      prefSum L r₁ ≤ prefSum L r₂ := by
  intro L
  induction L with
  | nil => intro _ _ _ _; simp [prefSum]
  | cons a tl ih =>
    intro hpos r₁ r₂ hle
    cases r₁ with
    | zero =>
      simp only [prefSum, List.take_zero, List.map_nil, List.sum_nil]
      exact prefSum_nonneg (a :: tl) hpos r₂
    | succ r₁ =>
      cases r₂ with
      | zero => omega
      | succ r₂ =>
        simp only [prefSum, List.take_succ_cons, List.map_cons, List.sum_cons]
        have htl := ih (fun p hp => hpos p (List.mem_cons_of_mem a hp)) r₁ r₂ (by omega)
        unfold prefSum at htl
        linarith

private lemma prefSum_strictMono {α : Type*} :
    ∀ (L : List (ℝ × α)), (∀ p ∈ L, 0 < p.1) → ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ L.length →
      prefSum L r₁ < prefSum L r₂ := by
  intro L
  induction L with
  | nil => intro _ r₁ r₂ hlt hle; simp at hle; omega
  | cons a tl ih =>
    intro hpos r₁ r₂ hlt hle
    cases r₁ with
    | zero =>
      cases r₂ with
      | zero => omega
      | succ r₂ =>
        simp only [prefSum, List.take_zero, List.take_succ_cons, List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons]
        have ha := hpos a List.mem_cons_self
        have htl := prefSum_nonneg tl (fun p hp => hpos p (List.mem_cons_of_mem a hp)) r₂
        unfold prefSum at htl
        linarith
    | succ r₁ =>
      cases r₂ with
      | zero => omega
      | succ r₂ =>
        simp only [prefSum, List.take_succ_cons, List.map_cons, List.sum_cons]
        simp only [List.length_cons] at hle
        have htl := ih (fun p hp => hpos p (List.mem_cons_of_mem a hp)) r₁ r₂
          (by omega) (by omega)
        unfold prefSum at htl
        linarith

private lemma list_map_sum_eq_fin {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L[j.1]'j.2) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (n := tl.length)
      (f := fun j : Fin (tl.length + 1) => f ((a :: tl)[j.1]'j.2))

private lemma prefSum_eq_sum_fin {α : Type*} (L : List (ℝ × α)) :
    ∀ r ≤ L.length, prefSum L r =
      ∑ j ∈ univ.filter (fun j : Fin L.length => j.1 < r), (L[j.1]'j.2).1 := by
  intro r
  induction r with
  | zero => intro _; simp [prefSum]
  | succ r ih =>
    intro hr
    have htake : L.take (r + 1) = L.take r ++ [L[r]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hflt : univ.filter (fun j : Fin L.length => j.1 < r + 1) =
        insert ⟨r, by omega⟩ (univ.filter fun j : Fin L.length => j.1 < r) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    unfold prefSum
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hflt,
      sum_insert (by simp)]
    have hih := ih (by omega)
    unfold prefSum at hih
    linarith

private lemma refine_list_at_cut {α : Type*} :
    ∀ (L : List (ℝ × α)), (∀ p ∈ L, 0 < p.1) →
    ∀ x0 : ℝ, 0 < x0 → x0 < (L.map Prod.fst).sum →
    ∃ (L' : List (ℝ × α)) (jstar : ℕ),
      jstar ≤ L'.length ∧
      (∀ p ∈ L', 0 < p.1) ∧
      (L'.map Prod.fst).sum = (L.map Prod.fst).sum ∧
      prefSum L' jstar = x0 ∧
      (∀ f : α → ℝ, (L'.map fun p => p.1 * f p.2).sum = (L.map fun p => p.1 * f p.2).sum) ∧
      (∀ r ≤ L.length, ∃ r' ≤ L'.length, prefSum L' r' = prefSum L r) ∧
      (∀ j : ℕ, ∀ hj : j < L'.length, ∃ k : ℕ, ∃ hk : k < L.length,
        (L'[j]'hj).2 = (L[k]'hk).2 ∧
        (∀ r ≤ L.length, prefSum L' (j + 1) ≤ prefSum L r → prefSum L (k + 1) ≤ prefSum L r)) := by
  intro L
  induction L with
  | nil =>
    intro _ x0 hx0 hlt
    simp at hlt; linarith
  | cons a tl ih =>
    intro hpos x0 hx0 hlt
    have ha : 0 < a.1 := hpos a List.mem_cons_self
    have htl_pos : ∀ p ∈ tl, 0 < p.1 := fun p hp => hpos p (List.mem_cons_of_mem a hp)
    rcases lt_trichotomy x0 a.1 with hlt_a | heq_a | hgt_a
    · let L' : List (ℝ × α) := (x0, a.2) :: (a.1 - x0, a.2) :: tl
      refine ⟨L', 1, by simp [L'], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hx0
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · linarith
          · exact htl_pos p hp''
      · simp only [L', List.map_cons, List.sum_cons]; ring
      · simp [L', prefSum]
      · intro f
        simp only [L', List.map_cons, List.sum_cons]; ring
      · intro r hr
        cases r with
        | zero => exact ⟨0, by simp, by simp [prefSum]⟩
        | succ r =>
          refine ⟨r + 2, by simp only [L', List.length_cons] at hr ⊢; omega, ?_⟩
          simp only [L', prefSum, List.take_succ_cons, List.map_cons, List.sum_cons]; ring
      · intro j hj
        cases j with
        | zero =>
          refine ⟨0, by simp, rfl, fun r hr hle => ?_⟩
          cases r with
          | zero =>
            simp only [L', prefSum, List.take_succ_cons, List.take_zero, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle
            linarith
          | succ r =>
            simp only [prefSum, List.take_succ_cons, List.take_zero, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hnn := prefSum_nonneg tl htl_pos r
            unfold prefSum at hnn
            linarith
        | succ j =>
          cases j with
          | zero =>
            refine ⟨0, by simp, rfl, fun r _ hle => ?_⟩
            simp only [L', prefSum, List.take_succ_cons, List.take_zero, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle ⊢
            linarith
          | succ j =>
            have hk : j + 1 < (a :: tl).length := by
              simp only [L', List.length_cons] at hj ⊢; omega
            refine ⟨j + 1, hk, rfl, fun r _ hle => ?_⟩
            simp only [L', prefSum, List.take_succ_cons, List.map_cons, List.sum_cons] at hle ⊢
            linarith
    · refine ⟨a :: tl, 1, by simp, hpos, rfl, ?_, fun _ => rfl,
        fun r hr => ⟨r, hr, rfl⟩, fun j hj => ⟨j, hj, rfl, fun _ _ h => h⟩⟩
      simp [prefSum, heq_a]
    · simp only [List.map_cons, List.sum_cons] at hlt
      obtain ⟨tl', jstar', hjstar'_le, htl'_pos, htl'_sum, htl'_jstar, htl'_lin,
        htl'_pref, htl'_map⟩ := ih htl_pos (x0 - a.1) (by linarith) (by linarith)
      let L' : List (ℝ × α) := a :: tl'
      refine ⟨L', jstar' + 1, by simp only [L', List.length_cons]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hptl
        · exact ha
        · exact htl'_pos p hptl
      · simp only [L', List.map_cons, List.sum_cons, htl'_sum]
      · simp only [L', prefSum, List.take_succ_cons, List.map_cons, List.sum_cons]
        unfold prefSum at htl'_jstar
        linarith
      · intro f
        simp only [L', List.map_cons, List.sum_cons, htl'_lin f]
      · intro r hr
        cases r with
        | zero => exact ⟨0, by simp, by simp [prefSum]⟩
        | succ r =>
          simp only [List.length_cons] at hr
          obtain ⟨r', hr'le, hr'sum⟩ := htl'_pref r (by omega)
          refine ⟨r' + 1, by simp only [L', List.length_cons]; omega, ?_⟩
          simp only [L', prefSum, List.take_succ_cons, List.map_cons, List.sum_cons]
          unfold prefSum at hr'sum
          rw [hr'sum]
      · intro j hj
        cases j with
        | zero =>
          refine ⟨0, by simp, rfl, fun r _ hle => ?_⟩
          simp only [L', prefSum, List.take_succ_cons, List.take_zero, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil] at hle ⊢
          exact hle
        | succ j =>
          simp only [L', List.length_cons] at hj
          obtain ⟨k', hk', heq2, hdom⟩ := htl'_map j (by omega)
          refine ⟨k' + 1, by simp only [List.length_cons]; omega, heq2, fun r hr hle => ?_⟩
          cases r with
          | zero =>
            simp only [L', prefSum, List.take_succ_cons, List.take_zero, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil] at hle
            have hnn := prefSum_nonneg tl' htl'_pos (j + 1)
            unfold prefSum at hnn
            linarith
          | succ r =>
            simp only [List.length_cons] at hr
            simp only [L', prefSum, List.take_succ_cons, List.map_cons, List.sum_cons] at hle ⊢
            have hle' : prefSum tl' (j + 1) ≤ prefSum tl r := by unfold prefSum; linarith
            have hres := hdom r (by omega) hle'
            unfold prefSum at hres
            linarith

private noncomputable def zX0 : ℝ := 236901 / 1000000
private noncomputable def zA0 : ℝ := 971239 / 1000000
private noncomputable def zB0 : ℝ := 873362 / 1000000

private lemma zhong_step_ineq_le {z : ℝ} (hz0 : 0 ≤ z) :
    (zX0 - z) * max 0 (zA0 - 1 + z * zA0) + (1 - zX0) * max 0 (zB0 - 1 + z * zB0) -
      z * (1 - zA0 + z * zA0) ≤ 0 := by
  unfold zX0 zA0 zB0 at *
  by_cases ha : (971239 : ℝ) / 1000000 - 1 + z * (971239 / 1000000) ≤ 0
  · have hb : (873362 : ℝ) / 1000000 - 1 + z * (873362 / 1000000) ≤ 0 := by linarith
    rw [max_eq_left ha, max_eq_left hb]
    nlinarith
  · push Not at ha
    rw [max_eq_right (le_of_lt ha)]
    by_cases hb : (873362 : ℝ) / 1000000 - 1 + z * (873362 / 1000000) ≤ 0
    · rw [max_eq_left hb]
      nlinarith [sq_nonneg (4 * ((971239 : ℝ) / 1000000) * z -
        ((236901 : ℝ) / 1000000) * (971239 / 1000000))]
    · push Not at hb
      rw [max_eq_right (le_of_lt hb)]
      nlinarith [sq_nonneg (4 * ((971239 : ℝ) / 1000000) * z -
        (((236901 : ℝ) / 1000000) * (971239 / 1000000) +
          (1 - 236901 / 1000000) * (873362 / 1000000)))]

private lemma zhong_step_ineq_ge {z : ℝ} (hzx : zX0 ≤ z) :
    (1 - z) * max 0 (zB0 - 1 + z * zB0) - zX0 * (1 - zA0 + z * zA0) -
      (z - zX0) * (1 - zB0 + z * zB0) ≤ 0 := by
  unfold zX0 zA0 zB0 at *
  by_cases hb : (873362 : ℝ) / 1000000 - 1 + z * (873362 / 1000000) ≤ 0
  · rw [max_eq_left hb]
    nlinarith
  · push Not at hb
    rw [max_eq_right (le_of_lt hb)]
    nlinarith [sq_nonneg (4 * ((873362 : ℝ) / 1000000) * z -
      (-((236901 : ℝ) / 1000000) * (971239 / 1000000) +
        (236901 / 1000000 + 1) * (873362 / 1000000)))]

private lemma zhong_ratio_bound :
    let W := 1 + zX0 * zA0 + (1 - zX0) * zB0
    0 < W ∧ W + 1 ≤ (15273 / 10000 : ℝ) * W := by
  unfold zX0 zA0 zB0; norm_num

private lemma tv_single_tree_bound {m : ℕ} {c : Fin (m + 2) → Fin (m + 2) → ℝ} (hc : IsMetric c)
    {s t : Fin (m + 2)} (hst : s ≠ t) {x : Fin (m + 2) → Fin (m + 2) → ℝ} (hx : LPFeasible s t x)
    (C : Chain (m + 2)) (hC0 : C.V 0 = {s}) (hClast : C.V (Fin.last C.k) = ({t} : Finset _)ᶜ)
    (hCnarrow : ∀ U : Finset (Fin (m + 2)),
      (s ∈ U ∧ t ∉ U ∧ ∑ e ∈ cutEdges U, toEdgeVec x e < 2) ↔ ∃ i : Fin (C.k + 1), C.V i = U)
    {K : ℕ} (S : Fin K → Finset (Edge (m + 2))) (hS_tree : ∀ j, IsSpanningTree (S j))
    (r : Fin (C.k + 1) → ℕ)
    (leEdge : Fin K → Fin (C.k + 1) → Edge (m + 2))
    (hact_disj : ∀ (j : Fin K) (i₁ i₂ : Fin (C.k + 1)),
      j.1 < r i₁ → j.1 < r i₂ → i₁ ≠ i₂ →
      Disjoint (S j ∩ cutEdges (C.V i₁)) (S j ∩ cutEdges (C.V i₂)))
    (hleEdge_spec : ∀ (j : Fin K) (i : Fin (C.k + 1)),
      j.1 < r i → S j ∩ cutEdges (C.V i) = {leEdge j i})
    (vVec : Fin (C.k + 1) → Edge (m + 2) → ℝ)
    (hv0 : ∀ i e, 0 ≤ vVec i e)
    (hv1 : ∀ i, ∑ e ∈ cutEdges (C.V i), vVec i e = 1)
    (j : Fin K) (pj hj : ℝ) (hpj : 0 < pj) (hhj0 : 0 < hj) (hhj1 : hj < 1)
    (hv_clean : ∀ (i : Fin (C.k + 1)) (bonus : Edge (m + 2) → ℝ), ¬ j.1 < r i →
      (∀ k : Fin K, k.1 < r i → bonus (leEdge k i) = 0) →
      ∑ e : Edge (m + 2), (c e.1.1 e.1.2 + bonus e) * vVec i e =
        ∑ e : Edge (m + 2), c e.1.1 e.1.2 * vVec i e) :
    let xe := toEdgeVec x
    let ce : Edge (m + 2) → ℝ := fun e => c e.1.1 e.1.2
    let z : Fin (C.k + 1) → ℝ := fun i => 2 - ∑ e ∈ cutEdges (C.V i), xe e
    let act : Finset (Fin (C.k + 1)) := univ.filter fun i => j.1 < r i
    ∃ σ : Equiv.Perm (Fin (m + 2)),
      σ 0 = s ∧ σ (Fin.last (m + 1)) = t ∧
      pj * (1 + hj) * pathCost c σ ≤
        2 * pj * (∑ e ∈ S j, ce e) + pj * hj * lpCost c x -
        (∑ i ∈ act, pj * (1 - hj + z i * hj) * ce (leEdge j i)) +
        (∑ i ∈ univ.filter (fun i => i ∉ act),
          pj * max 0 (hj - 1 + z i * hj) * ∑ e : Edge (m + 2), ce e * vVec i e) := by
  classical
  intro xe ce z act
  have hce0 : ∀ e, 0 ≤ ce e := fun e => hc.1 e.1.1 e.1.2
  have hlp_eq : lpCost c x = ∑ e : Edge (m + 2), ce e * xe e := lpCost_eq_sum_edge c x
  let α : ℝ := (1 - hj) / (1 + hj)
  let β : ℝ := hj / (1 + hj)
  let lonelySet : Finset (Edge (m + 2)) := act.image (leEdge j)
  let F : Finset (Edge (m + 2)) := S j \ lonelySet
  let T : Finset (Fin (m + 2)) := symmDiff (oddVerts F) {s, t}
  let crossed : Edge (m + 2) → Finset (Fin (C.k + 1)) :=
    fun e => act.filter fun i => e ∈ cutEdges (C.V i)
  let bonus : Edge (m + 2) → ℝ := fun e =>
    (∑ i ∈ crossed e, 2 * ce (leEdge j i)) -
      if hne : (crossed e).Nonempty then
        ((crossed e).image fun i => 2 * ce (leEdge j i)).max' (hne.image _)
      else 0
  have hact_spec : ∀ i ∈ act, S j ∩ cutEdges (C.V i) = {leEdge j i} := fun i hi =>
    hleEdge_spec j i (mem_filter.mp hi).2
  have hact_dj : ∀ i₁ ∈ act, ∀ i₂ ∈ act, i₁ ≠ i₂ →
      Disjoint (S j ∩ cutEdges (C.V i₁)) (S j ∩ cutEdges (C.V i₂)) := fun i₁ h1 i₂ h2 hne =>
    hact_disj j i₁ i₂ (mem_filter.mp h1).2 (mem_filter.mp h2).2 hne
  have hbonus0 : ∀ e : Edge (m + 2), 0 ≤ bonus e := fun e => by
    dsimp only [bonus]
    by_cases hne : (crossed e).Nonempty
    · simp only [hne, dite_true]
      rcases mem_image.mp (max'_mem ((crossed e).image fun i => 2 * ce (leEdge j i))
        (hne.image _)) with ⟨i0, hi0, hi0eq⟩
      rw [← hi0eq]
      have hle := single_le_sum (f := fun i => 2 * ce (leEdge j i))
        (fun i _ => mul_nonneg (by norm_num) (hce0 _)) hi0
      linarith
    · simp only [hne, dite_false, sub_zero]
      exact sum_nonneg fun i _ => mul_nonneg (by norm_num) (hce0 _)
  have hbonus_S : ∀ e ∈ S j, bonus e = 0 := fun e heS => by
    have hcard_le : (crossed e).card ≤ 1 := by
      refine card_le_one.mpr fun i1 hi1 i2 hi2 => ?_
      by_contra hne
      have h1 : e ∈ S j ∩ cutEdges (C.V i1) := mem_inter.mpr ⟨heS, (mem_filter.mp hi1).2⟩
      have h2 : e ∈ S j ∩ cutEdges (C.V i2) := mem_inter.mpr ⟨heS, (mem_filter.mp hi2).2⟩
      exact Finset.disjoint_left.mp
        (hact_dj i1 (mem_filter.mp hi1).1 i2 (mem_filter.mp hi2).1 hne) h1 h2
    dsimp only [bonus]
    by_cases hne : (crossed e).Nonempty
    · have h1 : (crossed e).card = 1 := by have := card_pos.mpr hne; omega
      obtain ⟨i0, hi0eq⟩ := card_eq_one.mp h1
      simp only [hne, dite_true]
      simp only [hi0eq, sum_singleton, image_singleton, max'_singleton, sub_self]
    · simp only [hne, dite_false]
      rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, sub_zero]
  have hbonus_v : ∀ i : Fin (C.k + 1), ¬ j.1 < r i →
      ∀ k : Fin K, k.1 < r i → bonus (leEdge k i) = 0 := by
    intro i hinot k hklt
    have hri_le : r i ≤ j.1 := by omega
    have hemp : crossed (leEdge k i) = ∅ := by
      ext i'
      simp only [crossed, mem_filter, notMem_empty, iff_false, not_and]
      intro hi'act hcut'
      have hi'r : j.1 < r i' := (mem_filter.mp hi'act).2
      have hne : i ≠ i' := fun h => by subst h; omega
      have h1 : leEdge k i ∈ S k ∩ cutEdges (C.V i) := by
        rw [hleEdge_spec k i hklt]; exact mem_singleton_self _
      have h2 : leEdge k i ∈ S k ∩ cutEdges (C.V i') :=
        mem_inter.mpr ⟨(mem_inter.mp h1).1, hcut'⟩
      exact Finset.disjoint_left.mp (hact_disj k i i' hklt (by omega) hne) h1 h2
    dsimp only [bonus]
    simp [hemp]
  have h1ph : 0 < 1 + hj := by linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt h1ph)
  have hβ0 : 0 ≤ β := div_nonneg (le_of_lt hhj0) (le_of_lt h1ph)
  have hαβ : α + 2 * β = 1 := by
    dsimp only [α, β]; field_simp; ring
  have hlem2 := tv_lemma2 hst hx C hC0 hClast hCnarrow (hS_tree j) act (leEdge j)
    hact_spec hβ0 hα0 hαβ vVec hv0 hv1
  let y : Edge (m + 2) → ℝ := fun e =>
    β * xe e + α * indVec (S j) e +
    (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0)) +
    (∑ i ∈ univ.filter (fun i => i ∉ act), max 0 (β * z i - α) * vVec i e)
  have hTeven : Even T.card := by
    have hFev : ¬ Odd (oddVerts F).card := by
      have := odd_inter_oddVerts_iff F univ
      rw [univ_inter, cutEdges_univ, inter_empty, card_empty] at this
      simpa using this
    have hst2 : ¬ Odd ({s, t} : Finset (Fin (m + 2))).card := by
      rw [card_pair hst]; simp
    have hiff := odd_card_symmDiff (oddVerts F) {s, t}
    dsimp only [T]
    simp [hFev, hst2] at hiff
    exact hiff
  obtain ⟨J, hJodd, hJcost⟩ := tjoin_polyhedron T hTeven (fun e => ce e + bonus e) y
    (fun e => add_nonneg (hce0 e) (hbonus0 e)) hlem2.1 hlem2.2
  obtain ⟨σ, hσ0, hσl, hσcost⟩ := sebo_vanZuylen_reconnect hc hst C hC0 hClast (hS_tree j)
    act hact_dj (leEdge j) hact_spec J hJodd
  have hF_cost : ∑ e ∈ F, ce e = (∑ e ∈ S j, ce e) - ∑ i ∈ act, ce (leEdge j i) := by
    have hsub : lonelySet ⊆ S j := by
      intro e he
      rcases mem_image.mp he with ⟨i, hi, rfl⟩
      have hm : leEdge j i ∈ S j ∩ cutEdges (C.V i) := by
        rw [hact_spec i hi]; exact mem_singleton_self _
      exact (mem_inter.mp hm).1
    have hinj : Set.InjOn (leEdge j) (act : Finset (Fin (C.k + 1))) := by
      intro i1 h1 i2 h2 heq
      by_contra hne
      have hm1 : leEdge j i1 ∈ S j ∩ cutEdges (C.V i1) := by
        rw [hact_spec i1 (mem_coe.mp h1)]; exact mem_singleton_self _
      have hm2 : leEdge j i1 ∈ S j ∩ cutEdges (C.V i2) := by
        rw [heq, hact_spec i2 (mem_coe.mp h2)]; exact mem_singleton_self _
      exact Finset.disjoint_left.mp (hact_dj i1 (mem_coe.mp h1) i2 (mem_coe.mp h2) hne) hm1 hm2
    have hsdiff := sum_sdiff (f := ce) hsub
    have himg : ∑ e ∈ lonelySet, ce e = ∑ i ∈ act, ce (leEdge j i) := sum_image hinj
    dsimp only [F]
    linarith
  have hT1 : ∑ e : Edge (m + 2), (ce e + bonus e) * (β * xe e) ≤
      β * lpCost c x + ∑ i ∈ act, 2 * β * (1 - z i) * ce (leEdge j i) := by
    have hlem3 := tv_lemma3 hc hx C hC0 hClast act (leEdge j)
    have h1 : ∑ e : Edge (m + 2), (ce e + bonus e) * (β * xe e) =
        β * ∑ e : Edge (m + 2), (ce e + bonus e) * xe e := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hlem3 hβ0
    have h3 : β * ((∑ e : Edge (m + 2), ce e * xe e) +
        ∑ i ∈ act, 2 * ((∑ e ∈ cutEdges (C.V i), xe e) - 1) * ce (leEdge j i)) =
        β * lpCost c x + ∑ i ∈ act, 2 * β * (1 - z i) * ce (leEdge j i) := by
      rw [← hlp_eq, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      dsimp only [z]; ring
    linarith
  have hT2 : ∑ e : Edge (m + 2), (ce e + bonus e) * (α * indVec (S j) e) =
      α * ∑ e ∈ S j, ce e := by
    have h1 : ∀ e : Edge (m + 2),
        (ce e + bonus e) * (α * indVec (S j) e) =
          if e ∈ S j then α * ce e else 0 := fun e => by
      unfold indVec
      by_cases he : e ∈ S j
      · simp [he, hbonus_S e he]; ring
      · simp [he]
    simp_rw [h1, ← sum_filter]
    have hflt : (univ.filter fun e : Edge (m + 2) => e ∈ S j) = S j := by ext e; simp
    rw [hflt, ← mul_sum]
  have hT3 : ∑ e : Edge (m + 2), (ce e + bonus e) *
      (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0)) =
      ∑ i ∈ act, β * z i * ce (leEdge j i) := by
    have h1 : ∀ e : Edge (m + 2),
        (ce e + bonus e) * (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0)) =
        ∑ i ∈ act, β * z i * (if e = leEdge j i then ce e + bonus e else 0) := fun e => by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by split_ifs <;> ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_ite_eq']
    have hleS : leEdge j i ∈ S j := by
      have hm : leEdge j i ∈ S j ∩ cutEdges (C.V i) := by
        rw [hact_spec i hi]; exact mem_singleton_self _
      exact (mem_inter.mp hm).1
    simp [hbonus_S (leEdge j i) hleS]
  have hT4 : ∑ e : Edge (m + 2), (ce e + bonus e) *
      (∑ i ∈ univ.filter (fun i => i ∉ act), max 0 (β * z i - α) * vVec i e) =
      ∑ i ∈ univ.filter (fun i => i ∉ act),
        max 0 (β * z i - α) * ∑ e : Edge (m + 2), ce e * vVec i e := by
    have h1 : ∀ e : Edge (m + 2),
        (ce e + bonus e) * (∑ i ∈ univ.filter (fun i => i ∉ act),
          max 0 (β * z i - α) * vVec i e) =
        ∑ i ∈ univ.filter (fun i => i ∉ act),
          max 0 (β * z i - α) * ((ce e + bonus e) * vVec i e) := fun e => by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum]
    congr 1
    have hinot : ¬ j.1 < r i := fun hlt => (mem_filter.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    exact hv_clean i bonus hinot (hbonus_v i hinot)
  have hy_exp : ∑ e : Edge (m + 2), (ce e + bonus e) * y e =
      (∑ e : Edge (m + 2), (ce e + bonus e) * (β * xe e)) +
      (∑ e : Edge (m + 2), (ce e + bonus e) * (α * indVec (S j) e)) +
      (∑ e : Edge (m + 2), (ce e + bonus e) *
        (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0))) +
      (∑ e : Edge (m + 2), (ce e + bonus e) *
        (∑ i ∈ univ.filter (fun i => i ∉ act), max 0 (β * z i - α) * vVec i e)) := by
    dsimp only [y]
    have hpt : ∀ e : Edge (m + 2),
        (ce e + bonus e) * (β * xe e + α * indVec (S j) e +
          (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0)) +
          (∑ i ∈ univ.filter (fun i => i ∉ act), max 0 (β * z i - α) * vVec i e)) =
        (ce e + bonus e) * (β * xe e) + (ce e + bonus e) * (α * indVec (S j) e) +
        (ce e + bonus e) * (∑ i ∈ act, β * z i * (if e = leEdge j i then 1 else 0)) +
        (ce e + bonus e) * (∑ i ∈ univ.filter (fun i => i ∉ act),
          max 0 (β * z i - α) * vVec i e) := fun e => by ring
    simp_rw [hpt, sum_add_distrib]
  have hpath_le : pathCost c σ ≤
      (1 + α) * (∑ e ∈ S j, ce e) + β * lpCost c x -
      (∑ i ∈ act, (α + β * z i) * ce (leEdge j i)) +
      (∑ i ∈ univ.filter (fun i => i ∉ act),
        max 0 (β * z i - α) * ∑ e : Edge (m + 2), ce e * vVec i e) := by
    have hcomb_act : (∑ i ∈ act, 2 * β * (1 - z i) * ce (leEdge j i)) +
        (∑ i ∈ act, β * z i * ce (leEdge j i)) - (∑ i ∈ act, ce (leEdge j i)) =
        -(∑ i ∈ act, (α + β * z i) * ce (leEdge j i)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h1 : α = 1 - 2 * β := by linarith
      rw [h1]; ring
    linarith only [hσcost, hJcost, hF_cost, hT1, hT2, hT3, hT4, hy_exp, hcomb_act]
  refine ⟨σ, hσ0, hσl, ?_⟩
  have hwpos : 0 ≤ pj * (1 + hj) := mul_nonneg (le_of_lt hpj) (le_of_lt h1ph)
  have hmul := mul_le_mul_of_nonneg_left hpath_le hwpos
  have hne1 : (1 + hj : ℝ) ≠ 0 := ne_of_gt h1ph
  have hcoeff1 : pj * (1 + hj) * (1 + α) = 2 * pj := by
    dsimp only [α]; field_simp; ring
  have hcoeff2 : pj * (1 + hj) * β = pj * hj := by
    dsimp only [β]; field_simp
  have hcoeff3 : ∀ i ∈ act,
      pj * (1 + hj) * ((α + β * z i) * ce (leEdge j i)) =
        pj * (1 - hj + z i * hj) * ce (leEdge j i) := fun i _ => by
    dsimp only [α, β]; field_simp
  have hcoeff4 : ∀ i ∈ univ.filter (fun i => i ∉ act),
      pj * (1 + hj) * (max 0 (β * z i - α) * ∑ e : Edge (m + 2), ce e * vVec i e) =
        pj * max 0 (hj - 1 + z i * hj) * ∑ e : Edge (m + 2), ce e * vVec i e := fun i _ => by
    have hmax : (1 + hj) * max 0 (β * z i - α) = max 0 (hj - 1 + z i * hj) := by
      rw [mul_max_of_nonneg 0 (β * z i - α) (le_of_lt h1ph), mul_zero]
      congr 1
      dsimp only [α, β]; field_simp; ring
    calc
      pj * (1 + hj) * (max 0 (β * z i - α) * ∑ e : Edge (m + 2), ce e * vVec i e)
          = pj * ((1 + hj) * max 0 (β * z i - α)) *
              ∑ e : Edge (m + 2), ce e * vVec i e := by ring
      _ = pj * max 0 (hj - 1 + z i * hj) * ∑ e : Edge (m + 2), ce e * vVec i e := by
          rw [hmax]
  have hRHS_eq : pj * (1 + hj) *
      ((1 + α) * (∑ e ∈ S j, ce e) + β * lpCost c x -
        (∑ i ∈ act, (α + β * z i) * ce (leEdge j i)) +
        (∑ i ∈ univ.filter (fun i => i ∉ act),
          max 0 (β * z i - α) * ∑ e : Edge (m + 2), ce e * vVec i e)) =
      2 * pj * (∑ e ∈ S j, ce e) + pj * hj * lpCost c x -
      (∑ i ∈ act, pj * (1 - hj + z i * hj) * ce (leEdge j i)) +
      (∑ i ∈ univ.filter (fun i => i ∉ act),
        pj * max 0 (hj - 1 + z i * hj) * ∑ e : Edge (m + 2), ce e * vVec i e) := by
    rw [mul_add, mul_sub, mul_add]
    congr 1
    · congr 1
      · congr 1
        · rw [← mul_assoc, hcoeff1]
        · rw [← mul_assoc, hcoeff2]
      · rw [mul_sum]; exact sum_congr rfl hcoeff3
    · rw [mul_sum]; exact sum_congr rfl hcoeff4
  linarith only [hmul, hRHS_eq]

private theorem path_tsp_upper : Boundless.Problems.Curated.PathTSPIntegralityRatio.Upper := by
  classical
  intro m c hc s t hst x hx
  let xe : Edge (m + 2) → ℝ := toEdgeVec x
  let ce : Edge (m + 2) → ℝ := fun e => c e.1.1 e.1.2
  have hx0 : ∀ e, 0 ≤ xe e := fun e => hx.1 e.1.1 e.1.2
  have hce0 : ∀ e, 0 ≤ ce e := fun e => hc.1 e.1.1 e.1.2
  have hlp_eq : lpCost c x = ∑ e : Edge (m + 2), ce e * xe e := lpCost_eq_sum_edge c x
  have hlp0 : 0 ≤ lpCost c x := by
    rw [hlp_eq]; exact sum_nonneg fun e _ => mul_nonneg (hce0 e) (hx0 e)
  obtain ⟨C, hC0, hClast, hCnarrow, hcp⟩ := lpFeasible_narrow_chain hst hx
  obtain ⟨L0, hL0pos, hL0sum, hL0x, hL0pref, hL0card, hL0disj⟩ :=
    layered_gao_decomposition (by omega) _ C xe hcp le_rfl
  obtain ⟨L, jstar, hjstar_le, hLpos, hLsum_eq, hLjstar, hLlin, hLpref0, hLmap⟩ :=
    refine_list_at_cut L0 (fun p hp => (hL0pos p hp).1) zX0
      (by unfold zX0; norm_num) (by rw [hL0sum]; unfold zX0; norm_num)
  have hLsum : (L.map Prod.fst).sum = 1 := hLsum_eq.trans hL0sum
  let K := L.length
  have hKpos : 0 < K := by
    by_contra h0
    have hnil : L = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil] at hLsum; simp at hLsum
  let p : Fin K → ℝ := fun j => (L[j.1]'j.2).1
  let S : Fin K → Finset (Edge (m + 2)) := fun j => (L[j.1]'j.2).2
  have hp_pos : ∀ j : Fin K, 0 < p j := fun j => hLpos _ (List.getElem_mem j.2)
  have hS_tree : ∀ j : Fin K, IsSpanningTree (S j) := fun j => by
    obtain ⟨k, hk, heq, _⟩ := hLmap j.1 j.2
    dsimp only [S]
    rw [heq]
    exact (hL0pos _ (List.getElem_mem hk)).2
  let z : Fin (C.k + 1) → ℝ := fun i => 2 - ∑ e ∈ cutEdges (C.V i), xe e
  have hz_pos : ∀ i : Fin (C.k + 1), 0 < z i := fun i => by
    have hlt := ((hCnarrow (C.V i)).mpr ⟨i, rfl⟩).2.2
    dsimp only [z]; linarith
  have hr_ex : ∀ i : Fin (C.k + 1), ∃ r ≤ K, prefSum L r = z i := fun i => by
    obtain ⟨r0, hr0le, hr0sum⟩ := hL0pref i
    obtain ⟨r', hr'le, hr'sum⟩ := hLpref0 r0 hr0le
    exact ⟨r', hr'le, hr'sum.trans hr0sum⟩
  let r : Fin (C.k + 1) → ℕ := fun i => (hr_ex i).choose
  have hr_le : ∀ i, r i ≤ K := fun i => (hr_ex i).choose_spec.1
  have hr_sum : ∀ i, prefSum L (r i) = z i := fun i => (hr_ex i).choose_spec.2
  have hj_lt_r : ∀ (j : Fin K) (i : Fin (C.k + 1)),
      j.1 < r i ↔ prefSum L (j.1 + 1) ≤ z i := by
    intro j i
    constructor
    · intro hlt
      rw [← hr_sum i]
      exact prefSum_mono L hLpos (j.1 + 1) (r i) (by omega)
    · intro hle
      by_contra hge
      have hlt' : prefSum L (r i) < prefSum L (j.1 + 1) :=
        prefSum_strictMono L hLpos (r i) (j.1 + 1) (by omega) (by omega)
      rw [hr_sum i] at hlt'
      linarith
  let act : Fin K → Finset (Fin (C.k + 1)) := fun j => univ.filter fun i => j.1 < r i
  have hact_card : ∀ (j : Fin K) (i : Fin (C.k + 1)), j.1 < r i →
      (S j ∩ cutEdges (C.V i)).card = 1 := by
    intro j i hi
    have hle : prefSum L (j.1 + 1) ≤ z i := (hj_lt_r j i).mp hi
    obtain ⟨k, hk, heq, hdom⟩ := hLmap j.1 j.2
    obtain ⟨r0, hr0le, hr0sum⟩ := hL0pref i
    have hr0sum' : prefSum L0 r0 = z i := hr0sum
    have hle0 : prefSum L0 (k + 1) ≤ z i := by
      rw [← hr0sum']
      exact hdom r0 hr0le (by rw [hr0sum']; exact hle)
    dsimp only [S]
    rw [heq]
    exact hL0card k hk i hle0
  have hact_disj : ∀ (j : Fin K) (i₁ i₂ : Fin (C.k + 1)),
      j.1 < r i₁ → j.1 < r i₂ → i₁ ≠ i₂ →
      Disjoint (S j ∩ cutEdges (C.V i₁)) (S j ∩ cutEdges (C.V i₂)) := by
    intro j i₁ i₂ hi₁ hi₂ hne
    have hle₁ : prefSum L (j.1 + 1) ≤ z i₁ := (hj_lt_r j i₁).mp hi₁
    have hle₂ : prefSum L (j.1 + 1) ≤ z i₂ := (hj_lt_r j i₂).mp hi₂
    obtain ⟨k, hk, heq, hdom⟩ := hLmap j.1 j.2
    obtain ⟨r1, hr1le, hr1sum⟩ := hL0pref i₁
    obtain ⟨r2, hr2le, hr2sum⟩ := hL0pref i₂
    have hr1sum' : prefSum L0 r1 = z i₁ := hr1sum
    have hr2sum' : prefSum L0 r2 = z i₂ := hr2sum
    have h1 : prefSum L0 (k + 1) ≤ z i₁ := by
      rw [← hr1sum']; exact hdom r1 hr1le (by rw [hr1sum']; exact hle₁)
    have h2 : prefSum L0 (k + 1) ≤ z i₂ := by
      rw [← hr2sum']; exact hdom r2 hr2le (by rw [hr2sum']; exact hle₂)
    dsimp only [S]
    rw [heq]
    exact hL0disj k hk i₁ i₂ hne h1 h2
  let defaultEdge : Edge (m + 2) := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let leEdge : Fin K → Fin (C.k + 1) → Edge (m + 2) := fun j i =>
    if h : (S j ∩ cutEdges (C.V i)).card = 1 then lonelyEdgeOf (S j) (C.V i) h else defaultEdge
  have hleEdge_spec : ∀ (j : Fin K) (i : Fin (C.k + 1)), j.1 < r i →
      S j ∩ cutEdges (C.V i) = {leEdge j i} := by
    intro j i hi
    have h1 := hact_card j i hi
    dsimp only [leEdge]
    simp only [h1, dite_true]
    exact lonelyEdgeOf_spec h1
  let h : Fin K → ℝ := fun j => if j.1 < jstar then zA0 else zB0
  have hh_pos : ∀ j : Fin K, 0 < h j := fun j => by
    dsimp only [h]
    split_ifs
    · unfold zA0; norm_num
    · unfold zB0; norm_num
  have hh_lt1 : ∀ j : Fin K, h j < 1 := fun j => by
    dsimp only [h]
    split_ifs
    · unfold zA0; norm_num
    · unfold zB0; norm_num
  have hsum_p_all : ∑ j : Fin K, p j = 1 := by
    have := list_map_sum_eq_fin L Prod.fst
    rw [← this]; exact hLsum
  have hsum_p_lt : ∀ b ≤ K,
      ∑ j ∈ univ.filter (fun j : Fin K => j.1 < b), p j = prefSum L b :=
    fun b hb => (prefSum_eq_sum_fin L b hb).symm
  have hsum_p_ge : ∀ a ≤ K,
      ∑ j ∈ univ.filter (fun j : Fin K => a ≤ j.1), p j = 1 - prefSum L a := by
    intro a ha
    have hdisj : Disjoint (univ.filter fun j : Fin K => j.1 < a)
        (univ.filter fun j : Fin K => a ≤ j.1) := by
      rw [disjoint_left]; intro j h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : (univ.filter fun j : Fin K => j.1 < a) ∪
        (univ.filter fun j : Fin K => a ≤ j.1) = univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    have hadd := sum_union hdisj (f := p)
    rw [hun, hsum_p_all, hsum_p_lt a ha] at hadd
    linarith
  have hsum_p_Ico : ∀ a b : ℕ, a ≤ b → b ≤ K →
      ∑ j ∈ univ.filter (fun j : Fin K => a ≤ j.1 ∧ j.1 < b), p j =
        prefSum L b - prefSum L a := by
    intro a b hab hb
    have hdisj : Disjoint (univ.filter fun j : Fin K => j.1 < a)
        (univ.filter fun j : Fin K => a ≤ j.1 ∧ j.1 < b) := by
      rw [disjoint_left]; intro j h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : (univ.filter fun j : Fin K => j.1 < a) ∪
        (univ.filter fun j : Fin K => a ≤ j.1 ∧ j.1 < b) =
        (univ.filter fun j : Fin K => j.1 < b) := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    have hadd := sum_union hdisj (f := p)
    rw [hun, hsum_p_lt b hb, hsum_p_lt a (hab.trans hb)] at hadd
    linarith
  let D : Fin (C.k + 1) → ℝ := fun i =>
    ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i), p k * (1 - h k + z i * h k)
  have hD_eval : ∀ i : Fin (C.k + 1),
      (r i ≤ jstar → D i = z i * (1 - zA0 + z i * zA0)) ∧
      (jstar ≤ r i → D i = zX0 * (1 - zA0 + z i * zA0) + (z i - zX0) * (1 - zB0 + z i * zB0)) := by
    intro i
    constructor
    · intro hle
      dsimp only [D]
      have hcon : ∀ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
          p k * (1 - h k + z i * h k) = p k * (1 - zA0 + z i * zA0) := fun k hk => by
        have hklt : k.1 < jstar := lt_of_lt_of_le (mem_filter.mp hk).2 hle
        simp [h, hklt]
      rw [sum_congr rfl hcon, ← sum_mul, hsum_p_lt (r i) (hr_le i), hr_sum i]
    · intro hge
      dsimp only [D]
      have hdisj : Disjoint (univ.filter fun k : Fin K => k.1 < jstar)
          (univ.filter fun k : Fin K => jstar ≤ k.1 ∧ k.1 < r i) := by
        rw [disjoint_left]; intro k h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : (univ.filter fun k : Fin K => k.1 < jstar) ∪
          (univ.filter fun k : Fin K => jstar ≤ k.1 ∧ k.1 < r i) =
          (univ.filter fun k : Fin K => k.1 < r i) := by
        ext k; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
      rw [← hun, sum_union hdisj]
      have hc1 : ∀ k ∈ univ.filter (fun k : Fin K => k.1 < jstar),
          p k * (1 - h k + z i * h k) = p k * (1 - zA0 + z i * zA0) := fun k hk => by
        simp [h, (mem_filter.mp hk).2]
      have hc2 : ∀ k ∈ univ.filter (fun k : Fin K => jstar ≤ k.1 ∧ k.1 < r i),
          p k * (1 - h k + z i * h k) = p k * (1 - zB0 + z i * zB0) := fun k hk => by
        have hnot : ¬ k.1 < jstar := by have := (mem_filter.mp hk).2.1; omega
        simp [h, hnot]
      rw [sum_congr rfl hc1, sum_congr rfl hc2, ← sum_mul, ← sum_mul,
        hsum_p_lt jstar hjstar_le, hLjstar, hsum_p_Ico jstar (r i) hge (hr_le i), hr_sum i,
        hLjstar]
  have hD_pos : ∀ i : Fin (C.k + 1), 0 < D i := fun i => by
    have hzi := hz_pos i
    rcases le_total (r i) jstar with hle | hge
    · rw [(hD_eval i).1 hle]
      have h1 : 0 < 1 - zA0 + z i * zA0 := by unfold zA0; nlinarith
      exact mul_pos hzi h1
    · rw [(hD_eval i).2 hge]
      have hzx : zX0 ≤ z i := by
        rw [← hLjstar, ← hr_sum i]; exact prefSum_mono L hLpos jstar (r i) hge
      have h1 : 0 < zX0 * (1 - zA0 + z i * zA0) := by
        unfold zX0 at hzx ⊢; unfold zA0; nlinarith
      have h2 : 0 ≤ (z i - zX0) * (1 - zB0 + z i * zB0) := by
        unfold zX0 at hzx ⊢; unfold zB0; nlinarith
      linarith
  let vVec : Fin (C.k + 1) → Edge (m + 2) → ℝ := fun i e =>
    (1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
      p k * (1 - h k + z i * h k) * (if e = leEdge k i then 1 else 0)
  have hv0 : ∀ i e, 0 ≤ vVec i e := fun i e => by
    dsimp only [vVec]
    refine mul_nonneg (div_nonneg (by norm_num) (le_of_lt (hD_pos i))) (sum_nonneg fun k _ => ?_)
    have h1 : 0 ≤ 1 - h k + z i * h k := by
      have := hh_pos k; have := hh_lt1 k; have := hz_pos i; nlinarith
    have h2 : (0 : ℝ) ≤ if e = leEdge k i then 1 else 0 := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (le_of_lt (hp_pos k)) h1) h2
  have hv1 : ∀ i, ∑ e ∈ cutEdges (C.V i), vVec i e = 1 := fun i => by
    dsimp only [vVec]
    rw [← mul_sum, sum_comm]
    have hcon : ∀ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
        ∑ e ∈ cutEdges (C.V i),
          p k * (1 - h k + z i * h k) * (if e = leEdge k i then 1 else 0) =
          p k * (1 - h k + z i * h k) := fun k hk => by
      have hmem : leEdge k i ∈ cutEdges (C.V i) := by
        have hm : leEdge k i ∈ S k ∩ cutEdges (C.V i) := by
          rw [hleEdge_spec k i (mem_filter.mp hk).2]; exact mem_singleton_self _
        exact (mem_inter.mp hm).2
      rw [← mul_sum, sum_ite_eq']
      simp [hmem]
    rw [sum_congr rfl hcon]
    change (1 / D i) * D i = 1
    have hne : D i ≠ 0 := ne_of_gt (hD_pos i)
    field_simp
  have hc_vVec : ∀ i, ∑ e : Edge (m + 2), ce e * vVec i e =
      (1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
        p k * (1 - h k + z i * h k) * ce (leEdge k i) := fun i => by
    dsimp only [vVec]
    have h1 : ∀ e : Edge (m + 2),
        ce e * ((1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
          p k * (1 - h k + z i * h k) * (if e = leEdge k i then 1 else 0)) =
        (1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
          p k * (1 - h k + z i * h k) * (if e = leEdge k i then ce e else 0) := fun e => by
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => by split_ifs <;> ring
    simp_rw [h1, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_ite_eq']
    simp
  have hv_clean : ∀ (j : Fin K) (i : Fin (C.k + 1)) (bonus : Edge (m + 2) → ℝ), ¬ j.1 < r i →
      (∀ k : Fin K, k.1 < r i → bonus (leEdge k i) = 0) →
      ∑ e : Edge (m + 2), (ce e + bonus e) * vVec i e =
        ∑ e : Edge (m + 2), ce e * vVec i e := by
    intro _ i bonus _ hbon0
    rw [hc_vVec i]
    dsimp only [vVec]
    have h1 : ∀ e : Edge (m + 2),
        (ce e + bonus e) * ((1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
          p k * (1 - h k + z i * h k) * (if e = leEdge k i then 1 else 0)) =
        (1 / D i) * ∑ k ∈ univ.filter (fun k : Fin K => k.1 < r i),
          p k * (1 - h k + z i * h k) * (if e = leEdge k i then ce e + bonus e else 0) :=
      fun e => by
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun k _ => by split_ifs <;> ring
    simp_rw [h1, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sum, sum_ite_eq']
    simp [hbon0 k (mem_filter.mp hk).2]
  have htree_bound : ∀ j : Fin K, ∃ σ : Equiv.Perm (Fin (m + 2)),
      σ 0 = s ∧ σ (Fin.last (m + 1)) = t ∧
      p j * (1 + h j) * pathCost c σ ≤
        2 * p j * (∑ e ∈ S j, ce e) + p j * h j * lpCost c x -
        (∑ i ∈ act j, p j * (1 - h j + z i * h j) * ce (leEdge j i)) +
        (∑ i ∈ univ.filter (fun i => i ∉ act j),
          p j * max 0 (h j - 1 + z i * h j) * ∑ e : Edge (m + 2), ce e * vVec i e) := fun j =>
    tv_single_tree_bound hc hst hx C hC0 hClast hCnarrow S hS_tree r leEdge hact_disj
      hleEdge_spec vVec hv0 hv1 j (p j) (h j) (hp_pos j) (hh_pos j) (hh_lt1 j) (hv_clean j)
  let σ : Fin K → Equiv.Perm (Fin (m + 2)) := fun j => (htree_bound j).choose
  have hσ0 : ∀ j, σ j 0 = s := fun j => (htree_bound j).choose_spec.1
  have hσl : ∀ j, σ j (Fin.last (m + 1)) = t := fun j => (htree_bound j).choose_spec.2.1
  have hσ_le : ∀ j, p j * (1 + h j) * pathCost c (σ j) ≤
      2 * p j * (∑ e ∈ S j, ce e) + p j * h j * lpCost c x -
      (∑ i ∈ act j, p j * (1 - h j + z i * h j) * ce (leEdge j i)) +
      (∑ i ∈ univ.filter (fun i => i ∉ act j),
        p j * max 0 (h j - 1 + z i * h j) * ∑ e : Edge (m + 2), ce e * vVec i e) :=
    fun j => (htree_bound j).choose_spec.2.2
  have hsum_all := sum_le_sum fun j (_ : j ∈ univ) => hσ_le j
  simp_rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib] at hsum_all
  have hS_tot : ∑ j : Fin K, 2 * p j * (∑ e ∈ S j, ce e) = 2 * lpCost c x := by
    have h1 : ∀ j : Fin K, ∑ e ∈ S j, ce e = ∑ e : Edge (m + 2), ce e * indVec (S j) e := by
      intro j
      unfold indVec
      have hpt : ∀ e : Edge (m + 2), ce e * (if e ∈ S j then (1 : ℝ) else 0) =
          if e ∈ S j then ce e else 0 := fun e => by split_ifs <;> ring
      simp_rw [hpt, ← sum_filter]
      congr 1; ext e; simp
    have h2 : ∑ j : Fin K, p j * ∑ e ∈ S j, ce e = lpCost c x := by
      simp_rw [h1, mul_sum]
      rw [sum_comm, hlp_eq]
      refine sum_congr rfl fun e _ => ?_
      have hxe : xe e = ∑ j : Fin K, p j * indVec (S j) e := by
        rw [hL0x e, ← hLlin (fun U => indVec U e), list_map_sum_eq_fin]
      rw [hxe, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    have h3 : ∑ j : Fin K, 2 * p j * (∑ e ∈ S j, ce e) =
        2 * ∑ j : Fin K, p j * (∑ e ∈ S j, ce e) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [h3, h2]
  let W : ℝ := 1 + zX0 * zA0 + (1 - zX0) * zB0
  have hph_tot : ∑ j : Fin K, p j * h j = W - 1 := by
    have hdisj : Disjoint (univ.filter fun j : Fin K => j.1 < jstar)
        (univ.filter fun j : Fin K => jstar ≤ j.1) := by
      rw [disjoint_left]; intro j h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : (univ.filter fun j : Fin K => j.1 < jstar) ∪
        (univ.filter fun j : Fin K => jstar ≤ j.1) = univ := by
      ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← hun, sum_union hdisj]
    have hc1 : ∀ j ∈ univ.filter (fun j : Fin K => j.1 < jstar), p j * h j = p j * zA0 :=
      fun j hj => by simp [h, (mem_filter.mp hj).2]
    have hc2 : ∀ j ∈ univ.filter (fun j : Fin K => jstar ≤ j.1), p j * h j = p j * zB0 :=
      fun j hj => by have hnot : ¬ j.1 < jstar := by have := (mem_filter.mp hj).2; omega
                     simp [h, hnot]
    rw [sum_congr rfl hc1, sum_congr rfl hc2, ← sum_mul, ← sum_mul,
      hsum_p_lt jstar hjstar_le, hsum_p_ge jstar hjstar_le, hLjstar]
    dsimp only [W]; ring
  have hw_tot : ∑ j : Fin K, p j * (1 + h j) = W := by
    have h1 : ∀ j : Fin K, p j * (1 + h j) = p j + p j * h j := fun j => by ring
    simp_rw [h1, sum_add_distrib]
    rw [hsum_p_all, hph_tot]; ring
  have hlp_tot : ∑ j : Fin K, p j * h j * lpCost c x = (W - 1) * lpCost c x := by
    rw [← sum_mul, hph_tot]
  have hneg_swap : ∑ j : Fin K, ∑ i ∈ act j, p j * (1 - h j + z i * h j) * ce (leEdge j i) =
      ∑ i : Fin (C.k + 1), D i * ∑ e : Edge (m + 2), ce e * vVec i e := by
    have h1 : ∀ j : Fin K, ∑ i ∈ act j, p j * (1 - h j + z i * h j) * ce (leEdge j i) =
        ∑ i : Fin (C.k + 1), if j.1 < r i then p j * (1 - h j + z i * h j) * ce (leEdge j i)
          else 0 := fun j => by dsimp only [act]; rw [sum_filter]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, hc_vVec i]
    have hne : D i ≠ 0 := ne_of_gt (hD_pos i)
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hpos_swap : ∑ j : Fin K, ∑ i ∈ univ.filter (fun i => i ∉ act j),
        p j * max 0 (h j - 1 + z i * h j) * ∑ e : Edge (m + 2), ce e * vVec i e =
      ∑ i : Fin (C.k + 1),
        (∑ j ∈ univ.filter (fun j : Fin K => r i ≤ j.1), p j * max 0 (h j - 1 + z i * h j)) *
          ∑ e : Edge (m + 2), ce e * vVec i e := by
    have h1 : ∀ j : Fin K, ∑ i ∈ univ.filter (fun i => i ∉ act j),
          p j * max 0 (h j - 1 + z i * h j) * ∑ e : Edge (m + 2), ce e * vVec i e =
        ∑ i : Fin (C.k + 1), if r i ≤ j.1 then
          p j * max 0 (h j - 1 + z i * h j) * ∑ e : Edge (m + 2), ce e * vVec i e else 0 := by
      intro j
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      have hiff : i ∉ act j ↔ r i ≤ j.1 := by
        simp only [act, mem_filter, mem_univ, true_and, not_lt]
      simp only [hiff]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => by rw [← sum_filter, sum_mul]
  have hE_le0 : ∀ i : Fin (C.k + 1),
      (∑ j ∈ univ.filter (fun j : Fin K => r i ≤ j.1), p j * max 0 (h j - 1 + z i * h j)) -
        D i ≤ 0 := by
    intro i
    rcases le_total (r i) jstar with hle | hge
    · rw [(hD_eval i).1 hle]
      have hdisj : Disjoint (univ.filter fun j : Fin K => r i ≤ j.1 ∧ j.1 < jstar)
          (univ.filter fun j : Fin K => jstar ≤ j.1) := by
        rw [disjoint_left]; intro j h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : (univ.filter fun j : Fin K => r i ≤ j.1 ∧ j.1 < jstar) ∪
          (univ.filter fun j : Fin K => jstar ≤ j.1) =
          (univ.filter fun j : Fin K => r i ≤ j.1) := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
      rw [← hun, sum_union hdisj]
      have hc1 : ∀ j ∈ univ.filter (fun j : Fin K => r i ≤ j.1 ∧ j.1 < jstar),
          p j * max 0 (h j - 1 + z i * h j) = p j * max 0 (zA0 - 1 + z i * zA0) := fun j hj => by
        simp [h, (mem_filter.mp hj).2.2]
      have hc2 : ∀ j ∈ univ.filter (fun j : Fin K => jstar ≤ j.1),
          p j * max 0 (h j - 1 + z i * h j) = p j * max 0 (zB0 - 1 + z i * zB0) := fun j hj => by
        have hnot : ¬ j.1 < jstar := by have := (mem_filter.mp hj).2; omega
        simp [h, hnot]
      rw [sum_congr rfl hc1, sum_congr rfl hc2, ← sum_mul, ← sum_mul,
        hsum_p_Ico (r i) jstar hle hjstar_le, hsum_p_ge jstar hjstar_le, hLjstar, hr_sum i]
      exact zhong_step_ineq_le (le_of_lt (hz_pos i))
    · rw [(hD_eval i).2 hge]
      have hc : ∀ j ∈ univ.filter (fun j : Fin K => r i ≤ j.1),
          p j * max 0 (h j - 1 + z i * h j) = p j * max 0 (zB0 - 1 + z i * zB0) := fun j hj => by
        have hnot : ¬ j.1 < jstar := by have := (mem_filter.mp hj).2; omega
        simp [h, hnot]
      rw [sum_congr rfl hc, ← sum_mul, hsum_p_ge (r i) (hr_le i), hr_sum i]
      have hzx : zX0 ≤ z i := by
        rw [← hr_sum i, ← hLjstar]; exact prefSum_mono L hLpos jstar (r i) hge
      have hsub := zhong_step_ineq_ge hzx
      linarith
  have hdiff_le0 :
      (∑ i : Fin (C.k + 1),
        (∑ j ∈ univ.filter (fun j : Fin K => r i ≤ j.1), p j * max 0 (h j - 1 + z i * h j)) *
          ∑ e : Edge (m + 2), ce e * vVec i e) -
      (∑ i : Fin (C.k + 1), D i * ∑ e : Edge (m + 2), ce e * vVec i e) ≤ 0 := by
    rw [← sum_sub_distrib]
    refine sum_nonpos fun i _ => ?_
    have hcv0 : 0 ≤ ∑ e : Edge (m + 2), ce e * vVec i e :=
      sum_nonneg fun e _ => mul_nonneg (hce0 e) (hv0 i e)
    have h1 := mul_nonpos_of_nonpos_of_nonneg (hE_le0 i) hcv0
    linarith
  rw [hS_tot, hlp_tot, hneg_swap, hpos_swap] at hsum_all
  have htot_le : ∑ j : Fin K, p j * (1 + h j) * pathCost c (σ j) ≤ (W + 1) * lpCost c x := by
    linarith
  have hratio := zhong_ratio_bound
  have hWpos : 0 < W := hratio.1
  have hWrat : W + 1 ≤ (15273 / 10000 : ℝ) * W := hratio.2
  have htot_rat : ∑ j : Fin K, p j * (1 + h j) * pathCost c (σ j) ≤
      W * ((15273 / 10000 : ℝ) * lpCost c x) := by
    have h1 := mul_le_mul_of_nonneg_right hWrat hlp0
    linarith
  have hneK : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hKpos⟩, mem_univ _⟩
  obtain ⟨jmin, _, hjmin⟩ := exists_min_image univ (fun j : Fin K => pathCost c (σ j)) hneK
  have hmin_sum : W * pathCost c (σ jmin) ≤
      ∑ j : Fin K, p j * (1 + h j) * pathCost c (σ j) := by
    rw [← hw_tot, sum_mul]
    refine sum_le_sum fun j _ => ?_
    have hwj : 0 ≤ p j * (1 + h j) := mul_nonneg (le_of_lt (hp_pos j)) (by linarith [hh_pos j])
    exact mul_le_mul_of_nonneg_left (hjmin j (mem_univ j)) hwj
  refine ⟨σ jmin, hσ0 jmin, hσl jmin, ?_⟩
  exact le_of_mul_le_mul_left (hmin_sum.trans htot_rat) hWpos

end ZhongAverage

end PathTSPUpper

theorem BR.solution : Boundless.Problems.Curated.PathTSPIntegralityRatio.Upper :=
  PathTSPUpper.path_tsp_upper
