import Boundless.Problems.Curated.SchutzenbergerFactorizationConjecture
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace SchutzRefute
open Boundless.Problems.Curated.SchutzenbergerFactorizationConjecture

def Cl : List (List (Fin 2)) :=
  [[0,0],
   [0,0,0,1],
   [0,0,1,0],
   [0,0,1,1],
   [0,1,0,1],
   [0,1,1,1],
   [1,1,0,1],
   [1,1,1,1],
   [0,1,1,0,0],
   [0,1,1,0,1],
   [1,0,1,0,1],
   [1,1,1,0,0],
   [1,1,1,0,1],
   [1,0,0,1,0,0],
   [1,0,1,1,0,0],
   [0,0,1,0,1,0,0],
   [0,1,1,0,0,0,1],
   [0,1,1,0,0,1,1],
   [0,1,1,0,1,1,1],
   [1,1,1,0,0,0,1],
   [1,1,1,0,0,1,1],
   [1,1,1,0,1,1,1],
   [0,1,1,0,0,1,0,1],
   [0,1,1,0,1,1,0,1],
   [1,0,0,1,0,0,0,1],
   [1,0,0,1,0,0,1,1],
   [1,0,0,1,0,1,1,1],
   [1,0,1,1,0,0,0,1],
   [1,0,1,1,0,0,1,1],
   [1,0,1,1,0,1,1,1],
   [1,1,1,0,0,1,0,1],
   [1,1,1,0,1,1,0,1],
   [0,0,1,0,1,0,0,0,1],
   [0,0,1,0,1,0,0,1,1],
   [0,0,1,0,1,0,1,1,1],
   [1,0,0,1,0,0,1,0,1],
   [1,0,0,1,0,1,1,0,1],
   [1,0,1,1,0,0,1,0,1],
   [1,0,1,1,0,1,1,0,1],
   [0,0,1,0,0,1,0,1,0,1],
   [0,0,1,0,0,1,1,1,0,1],
   [0,0,1,0,0,1,1,1,1,1],
   [0,0,1,0,1,0,0,1,0,1],
   [0,0,1,0,1,0,1,1,0,1],
   [0,0,1,0,1,1,0,1,0,1],
   [0,0,1,0,1,1,1,1,0,1],
   [0,0,1,0,1,1,1,1,1,1],
   [0,0,1,0,0,1,0,0,1,0,0],
   [0,0,1,0,0,1,0,1,1,0,0],
   [0,0,1,0,0,1,1,0,1,0,1],
   [0,0,1,0,0,1,1,1,1,0,0],
   [0,0,1,0,0,1,1,1,1,0,1],
   [0,0,1,0,1,1,0,0,1,0,0],
   [0,0,1,0,1,1,0,1,1,0,0],
   [0,0,1,0,1,1,1,0,1,0,1],
   [0,0,1,0,1,1,1,1,1,0,0],
   [0,0,1,0,1,1,1,1,1,0,1],
   [0,0,1,0,0,1,1,0,0,1,0,0],
   [0,0,1,0,0,1,1,0,1,1,0,0],
   [0,0,1,0,1,1,1,0,0,1,0,0],
   [0,0,1,0,1,1,1,0,1,1,0,0],
   [0,0,1,0,0,1,0,0,1,0,0,0,1],
   [0,0,1,0,0,1,0,0,1,0,0,1,1],
   [0,0,1,0,0,1,0,0,1,0,1,1,1],
   [0,0,1,0,0,1,0,1,1,0,0,0,1],
   [0,0,1,0,0,1,0,1,1,0,0,1,1],
   [0,0,1,0,0,1,0,1,1,0,1,1,1],
   [0,0,1,0,0,1,1,1,1,0,0,0,1],
   [0,0,1,0,0,1,1,1,1,0,0,1,1],
   [0,0,1,0,0,1,1,1,1,0,1,1,1],
   [0,0,1,0,1,1,0,0,1,0,0,0,1],
   [0,0,1,0,1,1,0,0,1,0,0,1,1],
   [0,0,1,0,1,1,0,0,1,0,1,1,1],
   [0,0,1,0,1,1,0,1,1,0,0,0,1],
   [0,0,1,0,1,1,0,1,1,0,0,1,1],
   [0,0,1,0,1,1,0,1,1,0,1,1,1],
   [0,0,1,0,1,1,1,1,1,0,0,0,1],
   [0,0,1,0,1,1,1,1,1,0,0,1,1],
   [0,0,1,0,1,1,1,1,1,0,1,1,1],
   [0,0,1,0,0,1,0,0,1,0,0,1,0,1],
   [0,0,1,0,0,1,0,0,1,0,1,1,0,1],
   [0,0,1,0,0,1,0,1,1,0,0,1,0,1],
   [0,0,1,0,0,1,0,1,1,0,1,1,0,1],
   [0,0,1,0,0,1,1,0,0,1,0,0,0,1],
   [0,0,1,0,0,1,1,0,0,1,0,0,1,1],
   [0,0,1,0,0,1,1,0,0,1,0,1,1,1],
   [0,0,1,0,0,1,1,0,1,1,0,0,0,1],
   [0,0,1,0,0,1,1,0,1,1,0,0,1,1],
   [0,0,1,0,0,1,1,0,1,1,0,1,1,1],
   [0,0,1,0,0,1,1,1,1,0,0,1,0,1],
   [0,0,1,0,0,1,1,1,1,0,1,1,0,1],
   [0,0,1,0,1,1,0,0,1,0,0,1,0,1],
   [0,0,1,0,1,1,0,0,1,0,1,1,0,1],
   [0,0,1,0,1,1,0,1,1,0,0,1,0,1],
   [0,0,1,0,1,1,0,1,1,0,1,1,0,1],
   [0,0,1,0,1,1,1,0,0,1,0,0,0,1],
   [0,0,1,0,1,1,1,0,0,1,0,0,1,1],
   [0,0,1,0,1,1,1,0,0,1,0,1,1,1],
   [0,0,1,0,1,1,1,0,1,1,0,0,0,1],
   [0,0,1,0,1,1,1,0,1,1,0,0,1,1],
   [0,0,1,0,1,1,1,0,1,1,0,1,1,1],
   [0,0,1,0,1,1,1,1,1,0,0,1,0,1],
   [0,0,1,0,1,1,1,1,1,0,1,1,0,1],
   [0,0,1,0,0,1,1,0,0,1,0,0,1,0,1],
   [0,0,1,0,0,1,1,0,0,1,0,1,1,0,1],
   [0,0,1,0,0,1,1,0,1,1,0,0,1,0,1],
   [0,0,1,0,0,1,1,0,1,1,0,1,1,0,1],
   [0,0,1,0,1,1,1,0,0,1,0,0,1,0,1],
   [0,0,1,0,1,1,1,0,0,1,0,1,1,0,1],
   [0,0,1,0,1,1,1,0,1,1,0,0,1,0,1],
   [0,0,1,0,1,1,1,0,1,1,0,1,1,0,1]]

def Ul : List (List (Fin 2)) :=
  [[0,1],
   [1,0],
   [1,1],
   [1,0,0],
   [1,0,1],
   [0,1,0,0],
   [1,1,0,0],
   [1,0,0,0,1],
   [1,0,0,1,1],
   [1,0,1,0,0],
   [1,0,1,1,1],
   [0,1,0,0,0,1],
   [0,1,0,0,1,1],
   [0,1,0,1,0,1],
   [0,1,0,1,1,1],
   [0,1,1,1,0,1],
   [0,1,1,1,1,1],
   [1,0,0,1,0,1],
   [1,0,1,1,0,1],
   [1,1,0,0,0,1],
   [1,1,0,0,1,1],
   [1,1,0,1,0,1],
   [1,1,0,1,1,1],
   [1,1,1,1,0,1],
   [1,1,1,1,1,1],
   [0,1,0,0,1,0,0],
   [0,1,0,0,1,0,1],
   [0,1,0,1,1,0,0],
   [0,1,0,1,1,0,1],
   [0,1,1,0,1,0,1],
   [0,1,1,1,1,0,0],
   [0,1,1,1,1,0,1],
   [1,0,1,0,0,0,1],
   [1,0,1,0,0,1,1],
   [1,0,1,0,1,1,1],
   [1,1,0,0,1,0,0],
   [1,1,0,0,1,0,1],
   [1,1,0,1,1,0,0],
   [1,1,0,1,1,0,1],
   [1,1,1,0,1,0,1],
   [1,1,1,1,1,0,0],
   [1,1,1,1,1,0,1],
   [0,1,1,0,0,1,0,0],
   [0,1,1,0,1,1,0,0],
   [1,0,0,1,0,1,0,1],
   [1,0,0,1,1,1,0,1],
   [1,0,0,1,1,1,1,1],
   [1,0,1,0,0,1,0,1],
   [1,0,1,0,1,1,0,1],
   [1,0,1,1,0,1,0,1],
   [1,0,1,1,1,1,0,1],
   [1,0,1,1,1,1,1,1],
   [1,1,1,0,0,1,0,0],
   [1,1,1,0,1,1,0,0],
   [0,1,0,0,1,0,0,0,1],
   [0,1,0,0,1,0,0,1,1],
   [0,1,0,0,1,0,1,1,1],
   [0,1,0,1,1,0,0,0,1],
   [0,1,0,1,1,0,0,1,1],
   [0,1,0,1,1,0,1,1,1],
   [0,1,1,1,1,0,0,0,1],
   [0,1,1,1,1,0,0,1,1],
   [0,1,1,1,1,0,1,1,1],
   [1,0,0,1,0,0,1,0,0],
   [1,0,0,1,0,1,1,0,0],
   [1,0,0,1,1,0,1,0,1],
   [1,0,0,1,1,1,1,0,0],
   [1,0,0,1,1,1,1,0,1],
   [1,0,1,1,0,0,1,0,0],
   [1,0,1,1,0,1,1,0,0],
   [1,0,1,1,1,0,1,0,1],
   [1,0,1,1,1,1,1,0,0],
   [1,0,1,1,1,1,1,0,1],
   [1,1,0,0,1,0,0,0,1],
   [1,1,0,0,1,0,0,1,1],
   [1,1,0,0,1,0,1,1,1],
   [1,1,0,1,1,0,0,0,1],
   [1,1,0,1,1,0,0,1,1],
   [1,1,0,1,1,0,1,1,1],
   [1,1,1,1,1,0,0,0,1],
   [1,1,1,1,1,0,0,1,1],
   [1,1,1,1,1,0,1,1,1],
   [0,1,0,0,1,0,0,1,0,1],
   [0,1,0,0,1,0,1,1,0,1],
   [0,1,0,1,1,0,0,1,0,1],
   [0,1,0,1,1,0,1,1,0,1],
   [0,1,1,0,0,1,0,0,0,1],
   [0,1,1,0,0,1,0,0,1,1],
   [0,1,1,0,0,1,0,1,1,1],
   [0,1,1,0,1,1,0,0,0,1],
   [0,1,1,0,1,1,0,0,1,1],
   [0,1,1,0,1,1,0,1,1,1],
   [0,1,1,1,1,0,0,1,0,1],
   [0,1,1,1,1,0,1,1,0,1],
   [1,0,0,1,1,0,0,1,0,0],
   [1,0,0,1,1,0,1,1,0,0],
   [1,0,1,1,1,0,0,1,0,0],
   [1,0,1,1,1,0,1,1,0,0],
   [1,1,0,0,1,0,0,1,0,1],
   [1,1,0,0,1,0,1,1,0,1],
   [1,1,0,1,1,0,0,1,0,1],
   [1,1,0,1,1,0,1,1,0,1],
   [1,1,1,0,0,1,0,0,0,1],
   [1,1,1,0,0,1,0,0,1,1],
   [1,1,1,0,0,1,0,1,1,1],
   [1,1,1,0,1,1,0,0,0,1],
   [1,1,1,0,1,1,0,0,1,1],
   [1,1,1,0,1,1,0,1,1,1],
   [1,1,1,1,1,0,0,1,0,1],
   [1,1,1,1,1,0,1,1,0,1],
   [0,1,1,0,0,1,0,0,1,0,1],
   [0,1,1,0,0,1,0,1,1,0,1],
   [0,1,1,0,1,1,0,0,1,0,1],
   [0,1,1,0,1,1,0,1,1,0,1],
   [1,0,0,1,0,0,1,0,0,0,1],
   [1,0,0,1,0,0,1,0,0,1,1],
   [1,0,0,1,0,0,1,0,1,1,1],
   [1,0,0,1,0,1,1,0,0,0,1],
   [1,0,0,1,0,1,1,0,0,1,1],
   [1,0,0,1,0,1,1,0,1,1,1],
   [1,0,0,1,1,1,1,0,0,0,1],
   [1,0,0,1,1,1,1,0,0,1,1],
   [1,0,0,1,1,1,1,0,1,1,1],
   [1,0,1,1,0,0,1,0,0,0,1],
   [1,0,1,1,0,0,1,0,0,1,1],
   [1,0,1,1,0,0,1,0,1,1,1],
   [1,0,1,1,0,1,1,0,0,0,1],
   [1,0,1,1,0,1,1,0,0,1,1],
   [1,0,1,1,0,1,1,0,1,1,1],
   [1,0,1,1,1,1,1,0,0,0,1],
   [1,0,1,1,1,1,1,0,0,1,1],
   [1,0,1,1,1,1,1,0,1,1,1],
   [1,1,1,0,0,1,0,0,1,0,1],
   [1,1,1,0,0,1,0,1,1,0,1],
   [1,1,1,0,1,1,0,0,1,0,1],
   [1,1,1,0,1,1,0,1,1,0,1],
   [1,0,0,1,0,0,1,0,0,1,0,1],
   [1,0,0,1,0,0,1,0,1,1,0,1],
   [1,0,0,1,0,1,1,0,0,1,0,1],
   [1,0,0,1,0,1,1,0,1,1,0,1],
   [1,0,0,1,1,0,0,1,0,0,0,1],
   [1,0,0,1,1,0,0,1,0,0,1,1],
   [1,0,0,1,1,0,0,1,0,1,1,1],
   [1,0,0,1,1,0,1,1,0,0,0,1],
   [1,0,0,1,1,0,1,1,0,0,1,1],
   [1,0,0,1,1,0,1,1,0,1,1,1],
   [1,0,0,1,1,1,1,0,0,1,0,1],
   [1,0,0,1,1,1,1,0,1,1,0,1],
   [1,0,1,1,0,0,1,0,0,1,0,1],
   [1,0,1,1,0,0,1,0,1,1,0,1],
   [1,0,1,1,0,1,1,0,0,1,0,1],
   [1,0,1,1,0,1,1,0,1,1,0,1],
   [1,0,1,1,1,0,0,1,0,0,0,1],
   [1,0,1,1,1,0,0,1,0,0,1,1],
   [1,0,1,1,1,0,0,1,0,1,1,1],
   [1,0,1,1,1,0,1,1,0,0,0,1],
   [1,0,1,1,1,0,1,1,0,0,1,1],
   [1,0,1,1,1,0,1,1,0,1,1,1],
   [1,0,1,1,1,1,1,0,0,1,0,1],
   [1,0,1,1,1,1,1,0,1,1,0,1],
   [1,0,0,1,1,0,0,1,0,0,1,0,1],
   [1,0,0,1,1,0,0,1,0,1,1,0,1],
   [1,0,0,1,1,0,1,1,0,0,1,0,1],
   [1,0,0,1,1,0,1,1,0,1,1,0,1],
   [1,0,1,1,1,0,0,1,0,0,1,0,1],
   [1,0,1,1,1,0,0,1,0,1,1,0,1],
   [1,0,1,1,1,0,1,1,0,0,1,0,1],
   [1,0,1,1,1,0,1,1,0,1,1,0,1]]

theorem no_dangling {k : ℕ} (X U : Set (Word k)) (hX : ∀ x ∈ X, x ≠ [])
    (h2 : ∀ u ∈ U, ∀ x ∈ X, ∀ s, u = x ++ s → s ≠ [] → s ∈ U)
    (h3 : ∀ u ∈ U, ∀ x ∈ X, ∀ s, x = u ++ s → s ≠ [] → s ∈ U)
    (hdis : ∀ u ∈ U, u ∉ X) (hU : [] ∉ U) :
    ∀ n, ∀ u ∈ U, ∀ l₁ l₂ : List (Word k), (∀ x ∈ l₁, x ∈ X) → (∀ x ∈ l₂, x ∈ X) →
      l₁.flatten.length + l₂.flatten.length ≤ n → u ++ l₁.flatten ≠ l₂.flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu l₁ l₂ h₁ h₂ hn heq
  cases l₂ with
  | nil =>
    simp at heq
    exact hU (heq.1 ▸ hu)
  | cons y l₂' =>
    have hy : y ∈ X := h₂ y (by simp)
    have hy0 : y ≠ [] := hX y hy
    have hylen : 0 < y.length := List.length_pos_iff.mpr hy0
    have h₂' : ∀ x ∈ l₂', x ∈ X := fun x hx => h₂ x (by simp [hx])
    rw [List.flatten_cons] at heq hn
    rw [List.length_append] at hn
    rcases List.append_eq_append_iff.mp heq with ⟨a', hya, hF1⟩ | ⟨c', huc, hF2⟩
    · by_cases ha : a' = []
      · subst ha
        simp at hya
        exact hdis u hu (hya ▸ hy)
      · have ha' : a' ∈ U := h3 u hu y hy a' hya ha
        have hlen : l₂'.flatten.length + l₁.flatten.length < n := by omega
        exact ih _ hlen a' ha' l₂' l₁ h₂' h₁ le_rfl hF1.symm
    · by_cases hc : c' = []
      · subst hc
        simp at huc
        exact hdis u hu (huc ▸ hy)
      · have hc' : c' ∈ U := h2 u hu y hy c' huc hc
        have hlen : l₁.flatten.length + l₂'.flatten.length < n := by omega
        exact ih _ hlen c' hc' l₁ l₂' h₁ h₂' le_rfl hF2.symm

theorem isCode_of_closure {k : ℕ} (X U : Set (Word k)) (hX : ∀ x ∈ X, x ≠ [])
    (h1 : ∀ x ∈ X, ∀ y ∈ X, ∀ s, y = x ++ s → s ≠ [] → s ∈ U)
    (h2 : ∀ u ∈ U, ∀ x ∈ X, ∀ s, u = x ++ s → s ≠ [] → s ∈ U)
    (h3 : ∀ u ∈ U, ∀ x ∈ X, ∀ s, x = u ++ s → s ≠ [] → s ∈ U)
    (hdis : ∀ u ∈ U, u ∉ X) (hU : [] ∉ U) : IsCode X := by
  have nd := no_dangling X U hX h2 h3 hdis hU
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ h₂ heq
    cases l₂ with
    | nil => rfl
    | cons y l =>
      exfalso
      simp at heq
      exact hX y (h₂ y (by simp)) heq.1
  | cons x l₁ ih =>
    intro l₂ h₁ h₂ heq
    have hx : x ∈ X := h₁ x (by simp)
    have h₁' : ∀ z ∈ l₁, z ∈ X := fun z hz => h₁ z (by simp [hz])
    cases l₂ with
    | nil =>
      exfalso
      simp at heq
      exact hX x hx heq.1
    | cons y l₂ =>
      have hy : y ∈ X := h₂ y (by simp)
      have h₂' : ∀ z ∈ l₂, z ∈ X := fun z hz => h₂ z (by simp [hz])
      simp only [List.flatten_cons] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨a', hya, hF⟩ | ⟨c', hxc, hF⟩
      · by_cases ha : a' = []
        · subst ha
          simp at hya hF
          subst hya
          rw [ih l₂ h₁' h₂' hF]
        · exact absurd hF.symm (nd _ a' (h1 x hx y hy a' hya ha) l₂ l₁ h₂' h₁' le_rfl)
      · by_cases hc : c' = []
        · subst hc
          simp at hxc hF
          subst hxc
          rw [ih l₂ h₁' h₂' hF.symm]
        · exact absurd hF.symm (nd _ c' (h1 y hy x hx c' hxc hc) l₁ l₂ h₁' h₂' le_rfl)

theorem of_check {L1 L2 L3 : List (List (Fin 2))}
    (h : (L1.all fun x => L2.all fun y =>
      !(x.isPrefixOf y) || x == y || L3.contains (y.drop x.length)) = true) :
    ∀ x ∈ L1, ∀ y ∈ L2, ∀ s, y = x ++ s → s ≠ [] → s ∈ L3 := by
  intro x hx y hy s hys hs
  simp only [List.all_eq_true] at h
  have := h x hx y hy
  subst hys
  have hp : x.isPrefixOf (x ++ s) = true := by
    rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append x s
  have hne : (x == x ++ s) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h'
    apply hs
    simpa using congrArg List.length h'
  simp only [hp, hne, Bool.not_true, Bool.false_or, List.drop_left] at this
  simpa using this

def chk1 : Bool := Cl.all fun x => Cl.all fun y =>
  !(x.isPrefixOf y) || x == y || Ul.contains (y.drop x.length)
def chk2 : Bool := Cl.all fun x => Ul.all fun y =>
  !(x.isPrefixOf y) || x == y || Ul.contains (y.drop x.length)
def chk3 : Bool := Ul.all fun x => Cl.all fun y =>
  !(x.isPrefixOf y) || x == y || Ul.contains (y.drop x.length)

theorem chk1_ok : chk1 = true := by decide +kernel
theorem chk2_ok : chk2 = true := by decide +kernel
theorem chk3_ok : chk3 = true := by decide +kernel

theorem C_nil : [] ∉ Cl := by decide +kernel
theorem U_nil : [] ∉ Ul := by decide +kernel
theorem U_C : ∀ u ∈ Ul, u ∉ Cl := by decide +kernel

theorem code_C : IsCode ({w | w ∈ Cl} : Set (Word 2)) := by
  have c1 := of_check chk1_ok
  have c2 := of_check chk2_ok
  have c3 := of_check chk3_ok
  apply isCode_of_closure _ {w | w ∈ Ul}
  · intro x hx h0; subst h0; exact C_nil hx
  · intro x hx y hy s h hs; exact c1 x hx y hy s h hs
  · intro u hu x hx s h hs; exact c2 x hx u hu s h hs
  · intro u hu x hx s h hs; exact c3 u hu x hx s h hs
  · intro u hu; exact U_C u hu
  · exact U_nil

end SchutzRefute

namespace SchutzRefute
open Boundless.Problems.Curated.SchutzenbergerFactorizationConjecture

/-- All words of length `L` over `Fin 2`. -/
def wordsOfLen (L : ℕ) : Finset (List (Fin 2)) :=
  (Finset.univ : Finset (Fin L → Fin 2)).image List.ofFn

theorem sum_wordsOfLen_le (L : ℕ) :
    ∑ w ∈ wordsOfLen L, (1 / 2 : ℝ) ^ w.length ≤ 1 := by
  have h : ∀ w ∈ wordsOfLen L, (1 / 2 : ℝ) ^ w.length = (1 / 2 : ℝ) ^ L := by
    intro w hw
    simp only [wordsOfLen, Finset.mem_image] at hw
    obtain ⟨f, -, rfl⟩ := hw
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hc : ((wordsOfLen L).card : ℝ) ≤ 2 ^ L := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin L → Fin 2))) (f := List.ofFn)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  calc ((wordsOfLen L).card : ℝ) * (1 / 2) ^ L ≤ 2 ^ L * (1 / 2) ^ L := by
        apply mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

theorem len_of_mem_wordsOfLen {L : ℕ} {w : List (Fin 2)} (h : w ∈ wordsOfLen L) :
    w.length = L := by
  simp only [wordsOfLen, Finset.mem_image] at h
  obtain ⟨f, -, rfl⟩ := h
  simp

theorem mem_wordsOfLen (w : List (Fin 2)) : w ∈ wordsOfLen w.length := by
  simp only [wordsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun i => w.get i, List.ofFn_get w⟩

/-- McMillan-type bound: `K^n ≤ n m + 1` for a finite code with word lengths at most `m`. -/
theorem kraft_pow_le {Z : Finset (List (Fin 2))} (hZ : IsCode (Z : Set (Word 2))) (m : ℕ)
    (hm : ∀ z ∈ Z, z.length ≤ m) (n : ℕ) :
    (∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length) ^ n ≤ n * m + 1 := by
  classical
  have e1 : (∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length) ^ n =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => Z), ∏ i, (1 / 2 : ℝ) ^ (x i).length := by
    rw [show (∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length) ^ n = ∏ _i : Fin n, ∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length by
      simp [Finset.prod_const]]
    exact Finset.prod_univ_sum (fun _ => Z) (fun _ z => (1 / 2 : ℝ) ^ z.length)
  rw [e1]
  set g : (Fin n → List (Fin 2)) → List (Fin 2) := fun x => (List.ofFn x).flatten with hg
  have e2 : ∀ x : Fin n → List (Fin 2), ∏ i, (1 / 2 : ℝ) ^ (x i).length = (1 / 2 : ℝ) ^ (g x).length := by
    intro x
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp only [hg, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  simp_rw [e2]
  have hinj : Set.InjOn g (Fintype.piFinset (fun _ : Fin n => Z) : Set (Fin n → List (Fin 2))) := by
    intro x hx y hy hxy
    have hx' : ∀ w ∈ List.ofFn x, w ∈ (Z : Set (Word 2)) := by
      intro w hw
      rw [List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      exact (Fintype.mem_piFinset.mp hx) i
    have hy' : ∀ w ∈ List.ofFn y, w ∈ (Z : Set (Word 2)) := by
      intro w hw
      rw [List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      exact (Fintype.mem_piFinset.mp hy) i
    exact List.ofFn_injective (hZ _ _ hx' hy' hxy)
  rw [← Finset.sum_image (f := fun w => (1 / 2 : ℝ) ^ w.length) hinj]
  have hsub : (Fintype.piFinset (fun _ : Fin n => Z)).image g ⊆
      (Finset.range (n * m + 1)).biUnion wordsOfLen := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [Finset.mem_biUnion]
    refine ⟨(g x).length, ?_, mem_wordsOfLen _⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simp only [hg, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    calc ∑ i, (Function.comp List.length x) i ≤ ∑ _i : Fin n, m := by
          apply Finset.sum_le_sum
          intro i _
          exact hm _ ((Fintype.mem_piFinset.mp hx) i)
      _ = n * m := by simp
  calc ∑ w ∈ (Fintype.piFinset (fun _ : Fin n => Z)).image g, (1 / 2 : ℝ) ^ w.length
      ≤ ∑ w ∈ (Finset.range (n * m + 1)).biUnion wordsOfLen, (1 / 2 : ℝ) ^ w.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ L ∈ Finset.range (n * m + 1), ∑ w ∈ wordsOfLen L, (1 / 2 : ℝ) ^ w.length := by
        apply Finset.sum_biUnion
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro w ha hb
        exact hab ((len_of_mem_wordsOfLen ha).symm.trans (len_of_mem_wordsOfLen hb))
    _ ≤ ∑ _L ∈ Finset.range (n * m + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun L _ => sum_wordsOfLen_le L)
    _ = n * m + 1 := by simp

theorem kraft_le_one {Z : Finset (List (Fin 2))} (hZ : IsCode (Z : Set (Word 2))) :
    ∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length ≤ 1 := by
  set K := ∑ z ∈ Z, (1 / 2 : ℝ) ^ z.length
  set m := Z.sup List.length
  have hm : ∀ z ∈ Z, z.length ≤ m := fun z hz => Finset.le_sup (f := List.length) hz
  by_contra hK'
  have hK := not_le.mp hK'
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hK
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨n, hn1, hn2⟩ := ((ht.eventually (gt_mem_nhds hpos)).and (Filter.eventually_ge_atTop 1)).exists
  have hb := kraft_pow_le hZ m hm n
  have hKn : 0 < K ^ n := by positivity
  rw [pow_one, div_lt_div_iff₀ hKn (by positivity), one_mul] at hn1
  have : (n : ℝ) * m + 1 ≤ n * ((m : ℝ) + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith
  nlinarith

def Cw : Finset (List (Fin 2)) := Cl.toFinset

theorem Cl_nodup : Cl.Nodup := by decide +kernel

theorem kraft_C : ∑ z ∈ Cw, (1 / 2 : ℝ) ^ z.length = 1 := by
  rw [Cw, List.sum_toFinset _ Cl_nodup]
  simp [Cl]
  norm_num

theorem maximal_C : IsMaximalCode ((Cw : Finset (Word 2)) : Set (Word 2)) := by
  have hset : ((Cw : Finset (Word 2)) : Set (Word 2)) = {w | w ∈ Cl} := by
    ext w; simp [Cw]
  refine ⟨hset ▸ code_C, fun Y hXY hY => ?_⟩
  by_contra hne
  have hns : ¬ Y ⊆ ((Cw : Finset (Word 2)) : Set (Word 2)) :=
    fun h => hne (Set.Subset.antisymm h hXY)
  obtain ⟨w, hwY, hwC⟩ := Set.not_subset.mp hns
  have hZ : IsCode ((insert w Cw : Finset (Word 2)) : Set (Word 2)) := by
    intro l₁ l₂ h₁ h₂ h
    apply hY l₁ l₂ _ _ h
    · intro x hx
      have := h₁ x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at this
      rcases this with rfl | hx'
      · exact hwY
      · exact hXY hx'
    · intro x hx
      have := h₂ x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at this
      rcases this with rfl | hx'
      · exact hwY
      · exact hXY hx'
  have hk := kraft_le_one hZ
  rw [Finset.sum_insert (by simpa using hwC), kraft_C] at hk
  have : (0 : ℝ) < (1 / 2) ^ w.length := by positivity
  linarith

end SchutzRefute
namespace SchutzRefute
open Polynomial

def qf {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (2 : R) * x + (1 : R) * x^2 + (-1 : R) * x^4 + (2 : R) * x^6 + (4 : R) * x^7 + (2 : R) * x^8

def ef {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (-1 : R) * x + (3 : R) * x^2 + (-1 : R) * x^3 + (1 : R) * x^4 + (2 : R) * x^5

def qR1 {R : Type*} [CommRing R] (x : R) : R := (1 : R) * x^3

def qZ1 {R : Type*} [CommRing R] (x : R) : R := (0 : R) * x

def qW1 {R : Type*} [CommRing R] (x : R) : R := (0 : R) * x

def qU1 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x + (1 : R) * x^2 + (2 : R) * x^3 + (1 : R) * x^4 + (2 : R) * x^6 + (1 : R) * x^7

def qV1 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x^2

def qB1 {R : Type*} [CommRing R] (x : R) : R := (1 : R) * x^3 + (1 : R) * x^6 + (1 : R) * x^7 + (1 : R) * x^8 + (2 : R) * x^9 + (1 : R) * x^10

theorem qcub1 {R : Type*} [CommRing R] (x : R) :
    (x) ^ 3 = qR1 x + qf x * qZ1 x + 3 * qW1 x := by
  simp only [qR1, qf, qZ1, qW1]; ring

theorem qbez1 {R : Type*} [CommRing R] (x : R) :
    qU1 x * (qR1 x - x) + qV1 x * qf x = 1 + 3 * qB1 x := by
  simp only [qR1, qf, qU1, qV1, qB1]; ring

def qR2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x^3 + (2 : R) * x^4 + (2 : R) * x^5 + (2 : R) * x^6

def qZ2 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x

def qW2 {R : Type*} [CommRing R] (x : R) : R := (-1 : R) + (-2 : R) * x + (-2 : R) * x^2 + (-1 : R) * x^3 + (-2 : R) * x^6 + (-4 : R) * x^7 + (-4 : R) * x^8 + (-1 : R) * x^9

def qU2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) * x + (2 : R) * x^3 + (1 : R) * x^4 + (1 : R) * x^6

def qV2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x^3 + (2 : R) * x^4

def qB2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) * x + (1 : R) * x^3 + (1 : R) * x^4 + (2 : R) * x^5 + (3 : R) * x^6 + (3 : R) * x^7 + (2 : R) * x^8 + (3 : R) * x^9 + (4 : R) * x^10 + (4 : R) * x^11 + (2 : R) * x^12

theorem qcub2 {R : Type*} [CommRing R] (x : R) :
    (qR1 x) ^ 3 = qR2 x + qf x * qZ2 x + 3 * qW2 x := by
  simp only [qR2, qf, qZ2, qW2, qR1]; ring

theorem qbez2 {R : Type*} [CommRing R] (x : R) :
    qU2 x * (qR2 x - x) + qV2 x * qf x = 1 + 3 * qB2 x := by
  simp only [qR2, qf, qU2, qV2, qB2]; ring

def qR3 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x + (2 : R) * x^2 + (1 : R) * x^3 + (2 : R) * x^4 + (2 : R) * x^5 + (1 : R) * x^6

def qZ3 {R : Type*} [CommRing R] (x : R) : R := (2 : R) * x + (1 : R) * x^4 + (1 : R) * x^5 + (2 : R) * x^6 + (1 : R) * x^9 + (1 : R) * x^10

def qW3 {R : Type*} [CommRing R] (x : R) : R := (-1 : R) * x + (-2 : R) * x^2 + (1 : R) * x^4 + (1 : R) * x^5 + (1 : R) * x^6 + (1 : R) * x^7 + (5 : R) * x^8 + (11 : R) * x^9 + (13 : R) * x^10 + (11 : R) * x^11 + (13 : R) * x^12 + (17 : R) * x^13 + (23 : R) * x^14 + (22 : R) * x^15 + (14 : R) * x^16 + (6 : R) * x^17 + (2 : R) * x^18

def qU3 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x^3 + (1 : R) * x^6 + (2 : R) * x^7

def qV3 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x + (2 : R) * x^2 + (2 : R) * x^3 + (1 : R) * x^4 + (2 : R) * x^5

def qB3 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (2 : R) * x + (4 : R) * x^2 + (4 : R) * x^3 + (3 : R) * x^4 + (4 : R) * x^5 + (4 : R) * x^6 + (6 : R) * x^7 + (7 : R) * x^8 + (7 : R) * x^9 + (6 : R) * x^10 + (6 : R) * x^11 + (5 : R) * x^12 + (2 : R) * x^13

theorem qcub3 {R : Type*} [CommRing R] (x : R) :
    (qR2 x) ^ 3 = qR3 x + qf x * qZ3 x + 3 * qW3 x := by
  simp only [qR3, qf, qZ3, qW3, qR2]; ring

theorem qbez3 {R : Type*} [CommRing R] (x : R) :
    qU3 x * (qR3 x - x) + qV3 x * qf x = 1 + 3 * qB3 x := by
  simp only [qR3, qf, qU3, qV3, qB3]; ring

def qR4 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (1 : R) * x^2 + (2 : R) * x^4 + (1 : R) * x^5

def qZ4 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x + (2 : R) * x^2 + (1 : R) * x^3 + (2 : R) * x^4 + (2 : R) * x^5 + (2 : R) * x^7 + (2 : R) * x^9 + (2 : R) * x^10

def qW4 {R : Type*} [CommRing R] (x : R) : R := (-1 : R) + (-1 : R) * x + (3 : R) * x^3 + (8 : R) * x^4 + (13 : R) * x^5 + (20 : R) * x^6 + (24 : R) * x^7 + (29 : R) * x^8 + (33 : R) * x^9 + (34 : R) * x^10 + (32 : R) * x^11 + (28 : R) * x^12 + (23 : R) * x^13 + (16 : R) * x^14 + (9 : R) * x^15 + (2 : R) * x^16 + (-2 : R) * x^17 + (-1 : R) * x^18

def qU4 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (2 : R) * x + (2 : R) * x^2 + (2 : R) * x^5 + (1 : R) * x^6 + (2 : R) * x^7

def qV4 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (2 : R) * x + (1 : R) * x^3 + (2 : R) * x^4

def qB4 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (3 : R) * x + (3 : R) * x^2 + (1 : R) * x^3 + (2 : R) * x^4 + (4 : R) * x^5 + (4 : R) * x^6 + (6 : R) * x^7 + (3 : R) * x^8 + (4 : R) * x^9 + (4 : R) * x^10 + (5 : R) * x^11 + (2 : R) * x^12

theorem qcub4 {R : Type*} [CommRing R] (x : R) :
    (qR3 x) ^ 3 = qR4 x + qf x * qZ4 x + 3 * qW4 x := by
  simp only [qR4, qf, qZ4, qW4, qR3]; ring

theorem qbez4 {R : Type*} [CommRing R] (x : R) :
    qU4 x * (qR4 x - x) + qV4 x * qf x = 1 + 3 * qB4 x := by
  simp only [qR4, qf, qU4, qV4, qB4]; ring

def eR1 {R : Type*} [CommRing R] (x : R) : R := (1 : R) * x^3

def eZ1 {R : Type*} [CommRing R] (x : R) : R := (0 : R) * x

def eW1 {R : Type*} [CommRing R] (x : R) : R := (0 : R) * x

def eU1 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (1 : R) * x + (2 : R) * x^3 + (1 : R) * x^4

def eV1 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x^2

def eB1 {R : Type*} [CommRing R] (x : R) : R := (-1 : R) * x + (1 : R) * x^2 + (1 : R) * x^4 + (1 : R) * x^6 + (1 : R) * x^7

theorem ecub1 {R : Type*} [CommRing R] (x : R) :
    (x) ^ 3 = eR1 x + ef x * eZ1 x + 3 * eW1 x := by
  simp only [eR1, ef, eZ1, eW1]; ring

theorem ebez1 {R : Type*} [CommRing R] (x : R) :
    eU1 x * (eR1 x - x) + eV1 x * ef x = 1 + 3 * eB1 x := by
  simp only [eR1, ef, eU1, eV1, eB1]; ring

def eR2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x + (1 : R) * x^2 + (2 : R) * x^4

def eZ2 {R : Type*} [CommRing R] (x : R) : R := (2 : R) + (1 : R) * x + (2 : R) * x^3 + (2 : R) * x^4

def eW2 {R : Type*} [CommRing R] (x : R) : R := (-1 : R) + (-2 : R) * x^2 + (-1 : R) * x^3 + (-1 : R) * x^4 + (-3 : R) * x^5 + (-2 : R) * x^6 + (-2 : R) * x^8 + (-1 : R) * x^9

def eU2 {R : Type*} [CommRing R] (x : R) : R := (2 : R) * x^2 + (2 : R) * x^3 + (2 : R) * x^4

def eV2 {R : Type*} [CommRing R] (x : R) : R := (1 : R) + (1 : R) * x + (2 : R) * x^2 + (1 : R) * x^3

def eB2 {R : Type*} [CommRing R] (x : R) : R := (2 : R) * x^2 + (1 : R) * x^3 + (3 : R) * x^4 + (2 : R) * x^5 + (3 : R) * x^6 + (3 : R) * x^7 + (2 : R) * x^8

theorem ecub2 {R : Type*} [CommRing R] (x : R) :
    (eR1 x) ^ 3 = eR2 x + ef x * eZ2 x + 3 * eW2 x := by
  simp only [eR2, ef, eZ2, eW2, eR1]; ring

theorem ebez2 {R : Type*} [CommRing R] (x : R) :
    eU2 x * (eR2 x - x) + eV2 x * ef x = 1 + 3 * eB2 x := by
  simp only [eR2, ef, eU2, eV2, eB2]; ring

theorem qf_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (qf x) = qf (f x) := by
  simp [qf, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]

theorem ef_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (ef x) = ef (f x) := by
  simp [ef, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]

/-- Facts about a root of an irreducible polynomial over `ZMod 3`. -/
theorem root_facts (g : (ZMod 3)[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : CommRing K) (φ : (ZMod 3)[X] →+* K), (1 : K) ≠ 0 ∧ (3 : K) = 0 ∧
      φ g = 0 ∧ (∀ p, g ∣ p → φ p = 0) ∧ φ X ^ (3 ^ g.natDegree) = φ X := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  have : Module.Finite (ZMod 3) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = 3 ^ g.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin]
    rfl
  refine ⟨AdjoinRoot g, inferInstance, AdjoinRoot.mk g, one_ne_zero, ?_, AdjoinRoot.mk_self, ?_, ?_⟩
  · have h := map_ofNat (algebraMap (ZMod 3) (AdjoinRoot g)) 3
    rw [← h]
    rw [show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]
  · intro p hp
    exact AdjoinRoot.mk_eq_zero.mpr hp
  · rw [AdjoinRoot.mk_X, ← hcard]
    exact FiniteField.pow_card _

theorem irreducible_of_noSmall (p : (ZMod 3)[X]) (n : ℕ) (hp : p.natDegree = n) (hn : 0 < n)
    (H : ∀ g, Irreducible g → g ∣ p → g.natDegree ≤ n / 2 → False) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
    omega
  rw [irreducible_iff]
  constructor
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    by_contra hcon
    obtain ⟨ha, hb⟩ := not_or.mp hcon
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hp0 (by simpa using hab)
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hp0 (by simpa using hab)
    have hdeg : a.natDegree + b.natDegree = n := by
      rw [← hp, hab, Polynomial.natDegree_mul ha0 hb0]
    have key : ∀ c : (ZMod 3)[X], c ∣ p → ¬IsUnit c → c ≠ 0 → c.natDegree ≤ n / 2 → False := by
      intro c hc hcu hc0 hcd
      obtain ⟨g, hg, hgc⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc0
      exact H g hg (dvd_trans hgc hc) (le_trans (Polynomial.natDegree_le_of_dvd hgc hc0) hcd)
    rcases le_total a.natDegree b.natDegree with h | h
    · exact key a (hab ▸ dvd_mul_right a b) ha ha0 (by omega)
    · exact key b (hab ▸ dvd_mul_left b a) hb hb0 (by omega)

theorem qbar_natDegree : (qf (X : (ZMod 3)[X])).natDegree = 8 := by
  unfold qf
  compute_degree!

theorem ebar_natDegree : (ef (X : (ZMod 3)[X])).natDegree = 5 := by
  unfold ef
  compute_degree!

theorem qbar_irreducible : Irreducible (qf (X : (ZMod 3)[X])) := by
  apply irreducible_of_noSmall _ 8 qbar_natDegree (by norm_num)
  intro g hg hdvd hdeg
  obtain ⟨K, _, φ, h10, h3, -, hdiv, hfrob⟩ := root_facts g hg
  have hq : qf (φ X) = 0 := by rw [← qf_map]; exact hdiv _ hdvd
  set α := φ X
  have hpos : 0 < g.natDegree := Irreducible.natDegree_pos hg
  have s1 : α ^ 3 = qR1 α := by linear_combination qcub1 α + qZ1 α * hq + qW1 α * h3
  have s2 : α ^ 9 = qR2 α := by
    linear_combination (α ^ 6 + α ^ 3 * qR1 α + qR1 α ^ 2) * s1 + qcub2 α + qZ2 α * hq + qW2 α * h3
  have s3 : α ^ 27 = qR3 α := by
    linear_combination (α ^ 18 + α ^ 9 * qR2 α + qR2 α ^ 2) * s2 + qcub3 α + qZ3 α * hq + qW3 α * h3
  have s4 : α ^ 81 = qR4 α := by
    linear_combination (α ^ 54 + α ^ 27 * qR3 α + qR3 α ^ 2) * s3 + qcub4 α + qZ4 α * hq + qW4 α * h3
  obtain ⟨d, hd⟩ : ∃ d, g.natDegree = d := ⟨_, rfl⟩
  rw [hd] at hfrob hpos hdeg
  interval_cases d
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * qbez1 α + qU1 α * hfrob - qU1 α * s1 + qV1 α * hq - qB1 α * h3)
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * qbez2 α + qU2 α * hfrob - qU2 α * s2 + qV2 α * hq - qB2 α * h3)
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * qbez3 α + qU3 α * hfrob - qU3 α * s3 + qV3 α * hq - qB3 α * h3)
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * qbez4 α + qU4 α * hfrob - qU4 α * s4 + qV4 α * hq - qB4 α * h3)

theorem ebar_irreducible : Irreducible (ef (X : (ZMod 3)[X])) := by
  apply irreducible_of_noSmall _ 5 ebar_natDegree (by norm_num)
  intro g hg hdvd hdeg
  obtain ⟨K, _, φ, h10, h3, -, hdiv, hfrob⟩ := root_facts g hg
  have hq : ef (φ X) = 0 := by rw [← ef_map]; exact hdiv _ hdvd
  set α := φ X
  have hpos : 0 < g.natDegree := Irreducible.natDegree_pos hg
  have s1 : α ^ 3 = eR1 α := by linear_combination ecub1 α + eZ1 α * hq + eW1 α * h3
  have s2 : α ^ 9 = eR2 α := by
    linear_combination (α ^ 6 + α ^ 3 * eR1 α + eR1 α ^ 2) * s1 + ecub2 α + eZ2 α * hq + eW2 α * h3
  obtain ⟨d, hd⟩ : ∃ d, g.natDegree = d := ⟨_, rfl⟩
  rw [hd] at hfrob hpos hdeg
  interval_cases d
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * ebez1 α + eU1 α * hfrob - eU1 α * s1 + eV1 α * hq - eB1 α * h3)
  · norm_num at hfrob
    exact h10 (by linear_combination (-1 : K) * ebez2 α + eU2 α * hfrob - eU2 α * s2 + eV2 α * hq - eB2 α * h3)


theorem irr_of_map (p : ℤ[X]) (hmap : Irreducible (p.map (Int.castRingHom (ZMod 3))))
    (hdeg : (p.map (Int.castRingHom (ZMod 3))).natDegree = p.natDegree) (hc : p.coeff 0 = 1) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hc
  set f := Int.castRingHom (ZMod 3)
  rw [irreducible_iff]
  refine ⟨fun hu => hmap.not_isUnit (by simpa using hu.map (Polynomial.mapRingHom f)), ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp0 (by simpa using hab)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hp0 (by simpa using hab)
  have hm : p.map f = a.map f * b.map f := by rw [hab, Polynomial.map_mul]
  have hma0 : a.map f ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact hmap.ne_zero hm
  have hmb0 : b.map f ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact hmap.ne_zero hm
  have e1 : p.natDegree = a.natDegree + b.natDegree := by rw [hab, natDegree_mul ha0 hb0]
  have e2 : (p.map f).natDegree = (a.map f).natDegree + (b.map f).natDegree := by
    rw [hm, natDegree_mul hma0 hmb0]
  have la : (a.map f).natDegree ≤ a.natDegree := natDegree_map_le
  have lb : (b.map f).natDegree ≤ b.natDegree := natDegree_map_le
  have ea : (a.map f).natDegree = a.natDegree := by omega
  have eb : (b.map f).natDegree = b.natDegree := by omega
  have hc' : a.coeff 0 * b.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hab, hc]
  rcases hmap.isUnit_or_isUnit hm with hu | hu
  · left
    have h0 : a.natDegree = 0 := by rw [← ea]; exact natDegree_eq_zero_of_isUnit hu
    rw [eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨_, hc'⟩)
  · right
    have h0 : b.natDegree = 0 := by rw [← eb]; exact natDegree_eq_zero_of_isUnit hu
    rw [eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr (isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact hc'⟩)

theorem qZ_natDegree : (qf (X : ℤ[X])).natDegree = 8 := by
  unfold qf
  compute_degree!

theorem eZ_natDegree : (ef (X : ℤ[X])).natDegree = 5 := by
  unfold ef
  compute_degree!

theorem qZ_map : (qf (X : ℤ[X])).map (Int.castRingHom (ZMod 3)) = qf (X : (ZMod 3)[X]) := by
  have := qf_map (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) (X : ℤ[X])
  simpa using this

theorem eZ_map : (ef (X : ℤ[X])).map (Int.castRingHom (ZMod 3)) = ef (X : (ZMod 3)[X]) := by
  have := ef_map (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) (X : ℤ[X])
  simpa using this

theorem qZ_irreducible : Irreducible (qf (X : ℤ[X])) := by
  apply irr_of_map
  · rw [qZ_map]; exact qbar_irreducible
  · rw [qZ_map, qbar_natDegree, qZ_natDegree]
  · unfold qf; simp

theorem eZ_irreducible : Irreducible (ef (X : ℤ[X])) := by
  apply irr_of_map
  · rw [eZ_map]; exact ebar_irreducible
  · rw [eZ_map, ebar_natDegree, eZ_natDegree]
  · unfold ef; simp

theorem qZ_coeff4 : (qf (X : ℤ[X])).coeff 4 = -1 := by
  unfold qf; simp [coeff_X, coeff_one, coeff_X_pow]

theorem qZ_coeff8 : (qf (X : ℤ[X])).coeff 8 = 2 := by
  unfold qf; simp [coeff_X, coeff_one, coeff_X_pow]

theorem no_bad_factor (A B : ℤ[X]) (h : A * B = qf X * ((1 + X) * ef X))
    (hA : ∀ n, 0 ≤ A.coeff n) (hdeg : A.natDegree = 4 ∨ A.natDegree = 8 ∨ A.natDegree = 11) :
    False := by
  set Q : ℤ[X] := qf X with hQdef
  set E : ℤ[X] := ef X with hEdef
  have hQi : Irreducible Q := qZ_irreducible
  have hEi : Irreducible E := eZ_irreducible
  have hQ : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
  have hE : Prime E := UniqueFactorizationMonoid.irreducible_iff_prime.mp hEi
  have dQ : Q.natDegree = 8 := qZ_natDegree
  have dE : E.natDegree = 5 := eZ_natDegree
  have hL0 : (1 + X : ℤ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have hR0 : Q * ((1 + X) * E) ≠ 0 := mul_ne_zero hQi.ne_zero (mul_ne_zero hL0 hEi.ne_zero)
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact hR0 (by rw [← h, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact hR0 (by rw [← h, mul_zero])
  have dL : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  have hsum : A.natDegree + B.natDegree = 14 := by
    rw [← natDegree_mul hA0 hB0, h, natDegree_mul hQi.ne_zero (mul_ne_zero hL0 hEi.ne_zero),
      natDegree_mul hL0 hEi.ne_zero, dQ, dE, dL]
  have dvdQ : Q ∣ A ∨ Q ∣ B := hQ.dvd_or_dvd (h ▸ dvd_mul_right Q _)
  have dvdE : E ∣ A ∨ E ∣ B :=
    hE.dvd_or_dvd (h ▸ dvd_mul_of_dvd_right (dvd_mul_left E (1 + X)) Q)
  have both : ∀ Y : ℤ[X], Y ≠ 0 → Q ∣ Y → E ∣ Y → 13 ≤ Y.natDegree := by
    intro Y hY0 hQY hEY
    obtain ⟨Y1, rfl⟩ := hQY
    have hY10 : Y1 ≠ 0 := by
      rintro rfl
      exact hY0 (mul_zero Q)
    rcases hE.dvd_or_dvd hEY with hEQ | hEY1
    · exfalso
      obtain ⟨R, hR⟩ := hEQ
      have hR0 : R ≠ 0 := by
        rintro rfl
        exact hQi.ne_zero (by rw [hR, mul_zero])
      rcases hQi.isUnit_or_isUnit hR with hu | hu
      · have := natDegree_eq_zero_of_isUnit hu
        omega
      · have h1 := natDegree_eq_zero_of_isUnit hu
        have h2 : Q.natDegree = E.natDegree + R.natDegree := by
          rw [hR, natDegree_mul hEi.ne_zero hR0]
        omega
    · have := natDegree_le_of_dvd hEY1 hY10
      rw [natDegree_mul hQi.ne_zero hY10]
      omega
  rcases hdeg with h4 | h8 | h11
  · rcases dvdQ with hQA | hQB
    · have := natDegree_le_of_dvd hQA hA0
      omega
    · rcases dvdE with hEA | hEB
      · have := natDegree_le_of_dvd hEA hA0
        omega
      · have := both B hB0 hQB hEB
        omega
  · rcases dvdQ with hQA | hQB
    · obtain ⟨A1, hA1⟩ := hQA
      have hA10 : A1 ≠ 0 := by
        rintro rfl
        exact hA0 (by rw [hA1, mul_zero])
      have hd1 : A1.natDegree = 0 := by
        have := natDegree_mul hQi.ne_zero hA10
        rw [← hA1] at this
        omega
      rw [eq_C_of_natDegree_eq_zero hd1] at hA1
      have c8 := hA 8
      have c4 := hA 4
      rw [hA1, mul_comm, coeff_C_mul, qZ_coeff8] at c8
      rw [hA1, mul_comm, coeff_C_mul, qZ_coeff4] at c4
      have hc : A1.coeff 0 = 0 := by omega
      rw [hc, C_0, mul_zero] at hA1
      exact hA0 hA1
    · have := natDegree_le_of_dvd hQB hB0
      omega
  · rcases dvdQ with hQA | hQB
    · rcases dvdE with hEA | hEB
      · have := both A hA0 hQA hEA
        omega
      · have := natDegree_le_of_dvd hEB hB0
        omega
    · have := natDegree_le_of_dvd hQB hB0
      omega

end SchutzRefute

namespace SchutzRefute
open Polynomial
open Boundless.Problems.Curated.SchutzenbergerFactorizationConjecture

/-- The length projection `ℤ⟨a,b⟩ → ℤ[t]`, sending each letter to `t`. -/
noncomputable def lam : Poly 2 →ₐ[ℤ] ℤ[X] :=
  MonoidAlgebra.lift ℤ ℤ[X] (FreeMonoid (Fin 2)) (FreeMonoid.lift (fun _ => (X : ℤ[X])))

theorem lam_single (l : List (Fin 2)) :
    lam (MonoidAlgebra.single (FreeMonoid.ofList l) 1) = X ^ l.length := by
  simp [lam, MonoidAlgebra.lift_single, FreeMonoid.lift_apply, List.map_const', List.prod_replicate]

theorem lam_charPoly (S : Finset (List (Fin 2))) :
    lam (charPoly S) = ∑ w ∈ S, (X : ℤ[X]) ^ w.length := by
  simp only [charPoly, map_sum, lam_single]

theorem lam_alphabet : lam (alphabet 2) = 2 * X := by
  simp [alphabet, lam, MonoidAlgebra.lift_single, Fin.sum_univ_two]
  ring

theorem lam_C : lam (charPoly Cw) - 1 = (2 * X - 1) * (qf X * ((1 + X) * ef X)) := by
  rw [lam_charPoly, Cw, List.sum_toFinset _ Cl_nodup]
  simp [Cl, qf, ef]
  ring

theorem coeff_lam_nonneg (S : Finset (List (Fin 2))) (n : ℕ) :
    0 ≤ (∑ w ∈ S, (X : ℤ[X]) ^ w.length).coeff n := by
  rw [finsetSum_coeff]
  apply Finset.sum_nonneg
  intro w _
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem coeff_lam_pos (S : Finset (List (Fin 2))) (w : List (Fin 2)) (hw : w ∈ S) :
    0 < (∑ v ∈ S, (X : ℤ[X]) ^ v.length).coeff w.length := by
  rw [finsetSum_coeff]
  have h1 : (fun v : List (Fin 2) => ((X : ℤ[X]) ^ v.length).coeff w.length) w = 1 := by
    simp [coeff_X_pow]
  calc (0 : ℤ) < 1 := one_pos
    _ = ((X : ℤ[X]) ^ w.length).coeff w.length := h1.symm
    _ ≤ ∑ v ∈ S, ((X : ℤ[X]) ^ v.length).coeff w.length :=
        Finset.single_le_sum (f := fun v : List (Fin 2) => ((X : ℤ[X]) ^ v.length).coeff w.length)
          (fun v _ => by rw [coeff_X_pow]; split_ifs <;> norm_num) hw

theorem exists_of_coeff_ne (S : Finset (List (Fin 2))) (n : ℕ)
    (h : (∑ v ∈ S, (X : ℤ[X]) ^ v.length).coeff n ≠ 0) : ∃ w ∈ S, w.length = n := by
  rw [finsetSum_coeff] at h
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, hw, ?_⟩
  rw [coeff_X_pow] at hne
  split_ifs at hne with hh
  · exact hh.symm
  · exact absurd rfl hne

theorem single_apply_ofList (u : FreeMonoid (Fin 2)) (w : List (Fin 2)) :
    (MonoidAlgebra.single u (1 : ℤ)).coeff (FreeMonoid.ofList w) = if u.toList = w then 1 else 0 := by
  classical
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : u.toList = w
  · have h' : u = FreeMonoid.ofList w := by rw [← h]
    simp [h']
  · have h' : u ≠ FreeMonoid.ofList w := fun h'' => h (by rw [h''])
    simp [h', h]

theorem charPoly_apply (S : Finset (List (Fin 2))) (w : List (Fin 2)) :
    (charPoly S).coeff (FreeMonoid.ofList w) = if w ∈ S then 1 else 0 := by
  rw [charPoly, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [single_apply_ofList]
  rw [Finset.sum_ite_eq']

theorem expand (P T : Finset (List (Fin 2))) :
    charPoly P * (alphabet 2 - 1) * charPoly T =
      ∑ t ∈ T, ((∑ a : Fin 2, ∑ p ∈ P,
          MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.of a * FreeMonoid.ofList t) (1 : ℤ)) -
        ∑ p ∈ P, MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.ofList t) (1 : ℤ)) := by
  simp only [charPoly, alphabet, mul_sub, sub_mul, mul_one, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single]

def flipB : Bool := Cl.all fun u => Cl.all fun v => (List.range 15).all fun r =>
  !(u.length == 15 && v.length == 15 && u.take r == v.take r && u.drop (r + 1) == v.drop (r + 1) &&
    u != v) || r == 4 || r == 8 || r == 11

theorem flipB_ok : flipB = true := by decide +kernel

theorem flip_check (u v : List (Fin 2)) (hu : u ∈ Cl) (hv : v ∈ Cl) (hu15 : u.length = 15)
    (hv15 : v.length = 15) (r : ℕ) (hr : r < 15) (h1 : u.take r = v.take r)
    (h2 : u.drop (r + 1) = v.drop (r + 1)) (h3 : u ≠ v) : r = 4 ∨ r = 8 ∨ r = 11 := by
  have h := flipB_ok
  simp only [flipB, List.all_eq_true, List.mem_range] at h
  have h' := h u hu v hv r hr
  simp only [hu15, hv15, h1, h2, beq_self_eq_true, Bool.true_and,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h'
  simp [h3] at h'
  omega

theorem no_factorization (P T : Finset (List (Fin 2)))
    (h : charPoly Cw - 1 = charPoly P * (alphabet 2 - 1) * charPoly T) : False := by
  set A : ℤ[X] := ∑ w ∈ P, (X : ℤ[X]) ^ w.length with hAdef
  set B : ℤ[X] := ∑ w ∈ T, (X : ℤ[X]) ^ w.length with hBdef
  have hl := congrArg lam h
  rw [map_sub, map_one, lam_C, map_mul, map_mul, map_sub, map_one, lam_alphabet, lam_charPoly,
    lam_charPoly] at hl
  have h2 : (2 * X - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have hAB : A * B = qf X * ((1 + X) * ef X) := by
    apply mul_left_cancel₀ h2
    rw [hl]
    ring
  have hA0 : A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hAB
    have := congrArg natDegree hAB
    rw [natDegree_zero] at this
    have hq := qZ_irreducible.ne_zero
    have he := eZ_irreducible.ne_zero
    have hL : (1 + X : ℤ[X]) ≠ 0 := by
      intro h1
      have := congrArg (fun p => p.coeff 0) h1
      simp at this
    exact mul_ne_zero hq (mul_ne_zero hL he) (by
      rw [← hAB])
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hAB
    have hq := qZ_irreducible.ne_zero
    have he := eZ_irreducible.ne_zero
    have hL : (1 + X : ℤ[X]) ≠ 0 := by
      intro h1
      have := congrArg (fun p => p.coeff 0) h1
      simp at this
    exact mul_ne_zero hq (mul_ne_zero hL he) hAB.symm
  have hsum : A.natDegree + B.natDegree = 14 := by
    rw [← natDegree_mul hA0 hB0, hAB]
    unfold qf ef
    compute_degree!
  -- longest words of `P` and `T`
  obtain ⟨p0, hp0, hp0len⟩ := exists_of_coeff_ne P A.natDegree (by
    rw [← hAdef]; exact (leadingCoeff_ne_zero.mpr hA0))
  obtain ⟨t0, ht0, ht0len⟩ := exists_of_coeff_ne T B.natDegree (by
    rw [← hBdef]; exact (leadingCoeff_ne_zero.mpr hB0))
  have hPle : ∀ p ∈ P, p.length ≤ A.natDegree := fun p hp =>
    le_natDegree_of_ne_zero (coeff_lam_pos P p hp).ne'
  have hTle : ∀ t ∈ T, t.length ≤ B.natDegree := fun t ht =>
    le_natDegree_of_ne_zero (coeff_lam_pos T t ht).ne'
  -- both one-letter variations at the cut lie in `C`
  have hmem : ∀ x : Fin 2, p0 ++ [x] ++ t0 ∈ Cl := by
    intro x
    set w := p0 ++ [x] ++ t0 with hw
    have hwlen : w.length = A.natDegree + B.natDegree + 1 := by
      simp [hw, hp0len, ht0len]; omega
    have hc : (charPoly Cw - 1).coeff (FreeMonoid.ofList w) =
        (charPoly P * (alphabet 2 - 1) * charPoly T).coeff (FreeMonoid.ofList w) := by rw [h]
    have hone : (1 : Poly 2).coeff (FreeMonoid.ofList w) = 0 := by
      rw [MonoidAlgebra.one_def, single_apply_ofList]
      rw [ite_eq_right]
      intro h0
      have := congrArg List.length h0
      simp [hw] at this
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, charPoly_apply, hone, sub_zero, expand,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
    simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
    have hpairs : ∀ p ∈ P, ∀ t ∈ T,
        (MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.ofList t) (1 : ℤ)).coeff
          (FreeMonoid.ofList w) = 0 := by
      intro p hp t ht
      rw [single_apply_ofList, ite_eq_right]
      intro h0
      have := congrArg List.length h0
      simp at this
      have := hPle p hp
      have := hTle t ht
      omega
    rw [Finset.sum_congr rfl (fun t ht => by
      rw [Finset.sum_eq_zero (fun p hp => hpairs p hp t ht), sub_zero])] at hc
    have hterm : ∀ t ∈ T, ∀ a : Fin 2, ∀ p ∈ P, 0 ≤
        (MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.of a * FreeMonoid.ofList t) (1 : ℤ)).coeff
          (FreeMonoid.ofList w) := by
      intro t _ a p _
      rw [single_apply_ofList]
      split_ifs <;> norm_num
    have e1 : (MonoidAlgebra.single (FreeMonoid.ofList p0 * FreeMonoid.of x * FreeMonoid.ofList t0)
        (1 : ℤ)).coeff (FreeMonoid.ofList w) = 1 := by
      rw [single_apply_ofList, ite_eq_left]
      simp [hw]
    have hge : 1 ≤ ∑ t ∈ T, ∑ a : Fin 2, ∑ p ∈ P,
        (MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.of a * FreeMonoid.ofList t) (1 : ℤ)).coeff
          (FreeMonoid.ofList w) := by
      calc (1 : ℤ) = _ := e1.symm
        _ ≤ ∑ p ∈ P, (MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.of x *
              FreeMonoid.ofList t0) (1 : ℤ)).coeff (FreeMonoid.ofList w) :=
            Finset.single_le_sum (f := fun p => (MonoidAlgebra.single (FreeMonoid.ofList p *
              FreeMonoid.of x * FreeMonoid.ofList t0) (1 : ℤ)).coeff (FreeMonoid.ofList w))
              (fun p hp => hterm t0 ht0 x p hp) hp0
        _ ≤ ∑ a : Fin 2, ∑ p ∈ P, (MonoidAlgebra.single (FreeMonoid.ofList p * FreeMonoid.of a *
              FreeMonoid.ofList t0) (1 : ℤ)).coeff (FreeMonoid.ofList w) :=
            Finset.single_le_sum (f := fun a => ∑ p ∈ P, (MonoidAlgebra.single (FreeMonoid.ofList p *
              FreeMonoid.of a * FreeMonoid.ofList t0) (1 : ℤ)).coeff (FreeMonoid.ofList w))
              (fun a _ => Finset.sum_nonneg (fun p hp => hterm t0 ht0 a p hp)) (Finset.mem_univ x)
        _ ≤ _ :=
            Finset.single_le_sum (f := fun t => ∑ a : Fin 2, ∑ p ∈ P, (MonoidAlgebra.single
              (FreeMonoid.ofList p * FreeMonoid.of a * FreeMonoid.ofList t) (1 : ℤ)).coeff
                (FreeMonoid.ofList w))
              (fun t ht => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
                (fun p hp => hterm t ht a p hp))) ht0
    rw [← hc] at hge
    by_contra hnot
    have : w ∉ Cw := by simpa [Cw] using hnot
    rw [ite_eq_right this] at hge
    omega
  have hlen15 : ∀ x : Fin 2, (p0 ++ [x] ++ t0).length = 15 := by
    intro x
    simp [hp0len, ht0len]
    omega
  have hcut := flip_check _ _ (hmem 0) (hmem 1) (hlen15 0) (hlen15 1) p0.length
    (by have := hlen15 0; simp at this; omega)
    (by simp) (by simp) (by simp)
  apply no_bad_factor A B hAB (fun n => coeff_lam_nonneg P n)
  rw [← hp0len]
  exact hcut

end SchutzRefute

theorem BR.solution : ¬ Boundless.Problems.Curated.SchutzenbergerFactorizationConjecture.Goal := by
  intro hG
  obtain ⟨P, T, hPT⟩ := hG 2 SchutzRefute.Cw SchutzRefute.maximal_C
  exact SchutzRefute.no_factorization P T hPT
