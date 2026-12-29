/-
Disproof of MATH-GE-DG-0023 (The Mondrian puzzle: PerfectMondrianPartition).

We exhibit the explicit 24-rectangle perfect Mondrian partition of the
4435200 x 4435200 integer square (each rectangle having equal area
819624960000 and pairwise noncongruent integer side lengths), following
Terence Tao (December 2026) and the platers/mondrian-problem 24-tile
construction.
-/

import Boundless.Problems.Curated.PerfectMondrianPartition

namespace MathGeDg0023Disproof

open Boundless.Problems.Curated.PerfectMondrianPartition
open BigOperators

private def N : ℕ := 4435200

private def targetArea : ℕ := 819624960000

private def rectFn (i : Fin 24) : Rect :=
  match i.val with
  | 0 => ⟨0, 211200, 0, 3880800⟩
  | 1 => ⟨211200, 563200, 0, 2328480⟩
  | 2 => ⟨563200, 4435200, 0, 211680⟩
  | 3 => ⟨563200, 950400, 211680, 2328480⟩
  | 4 => ⟨950400, 4435200, 211680, 446880⟩
  | 5 => ⟨950400, 1386000, 446880, 2328480⟩
  | 6 => ⟨1386000, 4435200, 446880, 715680⟩
  | 7 => ⟨1386000, 1894200, 715680, 2328480⟩
  | 8 => ⟨1894200, 4011700, 715680, 1102752⟩
  | 9 => ⟨4011700, 4435200, 715680, 2651040⟩
  | 10 => ⟨1894200, 3482325, 1102752, 1618848⟩
  | 11 => ⟨3482325, 4011700, 1102752, 2651040⟩
  | 12 => ⟨1894200, 3049200, 1618848, 2328480⟩
  | 13 => ⟨3049200, 3482325, 1618848, 3511200⟩
  | 14 => ⟨211200, 739200, 2328480, 3880800⟩
  | 15 => ⟨739200, 2587200, 2328480, 2772000⟩
  | 16 => ⟨2587200, 3049200, 2328480, 4102560⟩
  | 17 => ⟨3482325, 4435200, 2651040, 3511200⟩
  | 18 => ⟨739200, 1478400, 2772000, 3880800⟩
  | 19 => ⟨1478400, 1971200, 2772000, 4435200⟩
  | 20 => ⟨1971200, 2587200, 2772000, 4102560⟩
  | 21 => ⟨3049200, 4435200, 3511200, 4102560⟩
  | 22 => ⟨0, 1478400, 3880800, 4435200⟩
  | _ => ⟨1971200, 4435200, 4102560, 4435200⟩

private def inSquareB (n : ℕ) (r : Rect) : Bool :=
  decide (r.x₀ < r.x₁) && decide (r.x₁ ≤ n) &&
  decide (r.y₀ < r.y₁) && decide (r.y₁ ≤ n)

private lemma inSquare_of_bool {n : ℕ} {r : Rect} (h : inSquareB n r = true) :
    r.InSquare n := by
  simp only [inSquareB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private def interiorDisjointB (r s : Rect) : Bool :=
  decide (r.x₁ ≤ s.x₀) || decide (s.x₁ ≤ r.x₀) ||
  decide (r.y₁ ≤ s.y₀) || decide (s.y₁ ≤ r.y₀)

private lemma interiorDisjoint_of_bool {r s : Rect} (h : interiorDisjointB r s = true) :
    r.InteriorDisjoint s := by
  simp only [interiorDisjointB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private def nonCongruentB (r s : Rect) : Bool :=
  (!(decide (r.w = s.w) && decide (r.h = s.h))) &&
  (!(decide (r.w = s.h) && decide (r.h = s.w)))

private lemma not_congruent_of_bool {r s : Rect} (h : nonCongruentB r s = true) :
    ¬ r.Congruent s := by
  simp only [nonCongruentB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  rintro (⟨hw, hh⟩ | ⟨hw, hh⟩)
  · rcases h.1 with h1 | h2
    · exact h1 hw
    · exact h2 hh
  · rcases h.2 with h1 | h2
    · exact h1 hw
    · exact h2 hh

private lemma all_inSquare : ∀ i : Fin 24, (rectFn i).InSquare N := by
  have h : ∀ i : Fin 24, inSquareB N (rectFn i) = true := by decide
  intro i
  exact inSquare_of_bool (h i)

private lemma all_disjoint : ∀ i j : Fin 24, i ≠ j → (rectFn i).InteriorDisjoint (rectFn j) := by
  have h : ∀ i j : Fin 24, i ≠ j → interiorDisjointB (rectFn i) (rectFn j) = true := by decide
  intro i j hij
  exact interiorDisjoint_of_bool (h i j hij)

private lemma all_nonCongruent : ∀ i j : Fin 24, i ≠ j → ¬ (rectFn i).Congruent (rectFn j) := by
  have h : ∀ i j : Fin 24, i ≠ j → nonCongruentB (rectFn i) (rectFn j) = true := by decide
  intro i j hij
  exact not_congruent_of_bool (h i j hij)

private lemma each_area : ∀ i : Fin 24, (rectFn i).area = targetArea := by
  have h : ∀ i : Fin 24, decide ((rectFn i).area = targetArea) = true := by decide
  intro i
  exact of_decide_eq_true (h i)

private lemma sum_areas : (∑ i : Fin 24, (rectFn i).area) = N * N := by
  simp only [each_area, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rfl

private lemma perfect_witness : PerfectPartition N 24 rectFn := by
  refine ⟨by decide, all_inSquare, all_disjoint, sum_areas, all_nonCongruent, ?_⟩
  intro i j
  rw [each_area i, each_area j]

end MathGeDg0023Disproof

theorem BR.solution : ¬ Boundless.Problems.Curated.PerfectMondrianPartition.Goal := by
  intro hGoal
  exact hGoal 4435200 24 MathGeDg0023Disproof.rectFn MathGeDg0023Disproof.perfect_witness
