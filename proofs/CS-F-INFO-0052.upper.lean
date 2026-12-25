import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Boundless.Problems.Curated.AnnulusAvoidingCodes

namespace CS_F_INFO_0052_Upper

open Boundless.Problems.Curated.AnnulusAvoidingCodes

private lemma finrank_le_dim {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V ≤ n := by
  have h := Submodule.finrank_le V
  simpa [Module.finrank_pi] using h

private lemma avoidSet_bddAbove (a b n : ℕ) :
    BddAbove {k | ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) V = k ∧
      ∀ x ∈ V, ¬ (a ≤ weight x ∧ weight x ≤ b)} := by
  refine ⟨n, ?_⟩
  rintro k ⟨V, rfl, _⟩
  exact finrank_le_dim V

private lemma avoidSet_nonempty (a b n : ℕ) (ha : 1 ≤ a) :
    {k | ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) V = k ∧
      ∀ x ∈ V, ¬ (a ≤ weight x ∧ weight x ≤ b)}.Nonempty := by
  refine ⟨0, ⊥, by simp, ?_⟩
  intro x hx
  simp only [Submodule.mem_bot] at hx
  subst hx
  have hw : weight (0 : Fin n → ZMod 2) = 0 := by
    simp [weight]
  omega

private lemma maxAvoidDim_le (a b n : ℕ) : maxAvoidDim a b n ≤ n := by
  unfold maxAvoidDim
  by_cases hne : {k | ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) V = k ∧
      ∀ x ∈ V, ¬ (a ≤ weight x ∧ weight x ≤ b)}.Nonempty
  · exact csSup_le hne (fun k ⟨V, hV, _⟩ => hV ▸ finrank_le_dim V)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma weight_split {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (x : Fin n → ZMod 2) :
    weight x =
      (Finset.univ.filter (fun i : Fin (a - 1) => x ⟨i.1, by omega⟩ ≠ 0)).card +
      weight (fun j : Fin (n - a + 1) => x ⟨(a - 1) + j.1, by omega⟩) := by
  unfold weight
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => i.1 < a - 1 ∧ x i ≠ 0)
      (Finset.univ.filter fun i : Fin n => a - 1 ≤ i.1 ∧ x i ≠ 0) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion :
      (Finset.univ.filter fun i : Fin n => x i ≠ 0) =
      (Finset.univ.filter fun i : Fin n => i.1 < a - 1 ∧ x i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin n => a - 1 ≤ i.1 ∧ x i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx
      by_cases hlt : i.1 < a - 1
      · exact Or.inl ⟨hlt, hx⟩
      · exact Or.inr ⟨by omega, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i hi => (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1⟩ : Fin (a - 1))) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin (a - 1) → ℕ) h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j.2, hj⟩
  · refine Finset.card_bij (fun i hi => (⟨i.1 - (a - 1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have := i.2
        omega⟩ : Fin (n - a + 1))) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hidx : (⟨(a - 1) + (i.1 - (a - 1)), by have := i.2; omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      rw [hidx]
      exact hi.2
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg (Fin.val : Fin (n - a + 1) → ℕ) h
      dsimp at hv
      ext
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨(a - 1) + j.1, by have := j.2; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hj⟩
      · ext; dsimp; omega

private lemma upper_proof : Upper := by
  intro a b n ha hab hbn
  unfold mStar
  have han : a ≤ n := le_trans hab hbn
  set d1 := maxAvoidDim 1 b (n - a + 1)
  have hmem : d1 ∈ {k | ∃ V : Submodule (ZMod 2) (Fin (n - a + 1) → ZMod 2),
      Module.finrank (ZMod 2) V = k ∧
      ∀ x ∈ V, ¬ (1 ≤ weight x ∧ weight x ≤ b)} :=
    Nat.sSup_mem (avoidSet_nonempty 1 b (n - a + 1) (le_refl 1)) (avoidSet_bddAbove 1 b (n - a + 1))
  obtain ⟨V, hV_dim, hV_avoid⟩ := hmem
  let proj : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - a + 1) → ZMod 2) :=
    { toFun := fun x j => x ⟨(a - 1) + j.1, by have := j.2; omega⟩
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun r x => by ext j; rfl }
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := V.comap proj
  have hW_dim : Module.finrank (ZMod 2) W = (a - 1) + d1 := by
    let e : W ≃ₗ[ZMod 2] ((Fin (a - 1) → ZMod 2) × V) :=
      { toFun := fun x => (fun i => x.1 ⟨i.1, by have := i.2; omega⟩, ⟨proj x.1, x.2⟩)
        invFun := fun p =>
          ⟨fun i => if h : i.1 < a - 1 then p.1 ⟨i.1, h⟩ else p.2.1 ⟨i.1 - (a - 1), by have := i.2; omega⟩, by
            change proj _ ∈ V
            have hpeq : proj (fun i => if h : i.1 < a - 1 then p.1 ⟨i.1, h⟩ else p.2.1 ⟨i.1 - (a - 1), by have := i.2; omega⟩) = p.2.1 := by
              funext j
              show (if h : (a - 1) + j.1 < a - 1 then _ else p.2.1 ⟨(a - 1) + j.1 - (a - 1), _⟩) = p.2.1 j
              have hnot : ¬ ((a - 1) + j.1 < a - 1) := by omega
              simp only [hnot, ↓reduceDIte]
              exact congrArg p.2.1 (Fin.ext (by dsimp; omega))
            rw [hpeq]
            exact p.2.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext i
          by_cases h : i.1 < a - 1
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            show x.1 ⟨(a - 1) + (i.1 - (a - 1)), _⟩ = x.1 i
            exact congrArg x.1 (Fin.ext (by dsimp; omega))
        right_inv := fun p => by
          apply Prod.ext
          · funext i
            simp only [i.2, ↓reduceDIte]
          · apply Subtype.ext
            funext i
            show (if h : (a - 1) + i.1 < a - 1 then _ else p.2.1 ⟨(a - 1) + i.1 - (a - 1), _⟩) = p.2.1 i
            have hnot : ¬ ((a - 1) + i.1 < a - 1) := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg p.2.1 (Fin.ext (by dsimp; omega))
        map_add' := fun x y => by
          apply Prod.ext
          · funext i; rfl
          · apply Subtype.ext; funext i; rfl
        map_smul' := fun r x => by
          apply Prod.ext
          · funext i; rfl
          · apply Subtype.ext; funext i; rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hV_dim]
  have hW_avoid : ∀ x ∈ W, ¬ (a ≤ weight x ∧ weight x ≤ b) := by
    intro x hx hrange
    have hpx : proj x ∈ V := hx
    have hpx_avoid := hV_avoid (proj x) hpx
    have hsplit := weight_split ha han x
    have hhead_le : (Finset.univ.filter (fun i : Fin (a - 1) => x ⟨i.1, by omega⟩ ≠ 0)).card ≤ a - 1 := by
      calc (Finset.univ.filter (fun i : Fin (a - 1) => x ⟨i.1, by omega⟩ ≠ 0)).card
          ≤ (Finset.univ : Finset (Fin (a - 1))).card := Finset.card_filter_le _ _
        _ = a - 1 := by simp
    have hpy_wt : weight (proj x) = weight (fun j : Fin (n - a + 1) => x ⟨(a - 1) + j.1, by have := j.2; omega⟩) := rfl
    omega
  have hle_sup : (a - 1) + d1 ≤ maxAvoidDim a b n := by
    unfold maxAvoidDim
    exact le_csSup (avoidSet_bddAbove a b n) ⟨W, hW_dim, hW_avoid⟩
  have hd1_le : d1 ≤ n - a + 1 := maxAvoidDim_le 1 b (n - a + 1)
  omega

end CS_F_INFO_0052_Upper

theorem BR.solution : Boundless.Problems.Curated.AnnulusAvoidingCodes.Upper :=
  CS_F_INFO_0052_Upper.upper_proof
