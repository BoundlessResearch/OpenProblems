/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B144db-TC836): does the canonical
LP relaxation of maximum independent set of axis-parallel rectangles (MISR) have integrality gap O(1)?

Source: W. Gálvez, A. Khan, M. Mari, T. Mömke, M. Reddy, A. Wiese, "A (2+ε)-Approximation Algorithm
for Maximum Independent Set of Rectangles" (arXiv:2106.00623), Introduction: "The LP is conjectured
to have an integrality gap of O(1) which is a long-standing open problem by itself, with interesting
connections to graph theory [14, 16]." Chalermsook and Chuzhoy rounded this LP to get an
O(log log n)-approximation. Ajwani, Gajjala, Raman and Ray (arXiv:2606.17854) construct families
with integrality gap at least 5/2 − ε.

The LP (point/clique LP): variables x_R ≥ 0 for the rectangles, and Σ_{R ∋ p} x_R ≤ 1 for every
point p of the plane (finitely many points, e.g. the corners of the arrangement, give the same LP).

What `Goal` states: there is a constant C > 0 such that for every finite family of rectangles and
every feasible LP solution x there is a pairwise disjoint subfamily S with Σ x_R ≤ C |S|; i.e. the
LP optimum is at most C times the maximum independent set.

Modelling choices: unweighted problem; rectangles are closed, [x₁, x₂] × [y₁, y₂] with x₁ ≤ x₂ and
y₁ ≤ y₂ (degenerate segments and points allowed); two rectangles are independent when they share no
point, so boundary contact counts as overlap, consistently with the LP constraints. These choices are
standard up to perturbation.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace Boundless.Problems.Curated.RectangleIndependentSetLpConstantGap

open scoped BigOperators Classical

/-- A closed axis-parallel rectangle `[x₁, x₂] × [y₁, y₂]`. -/
structure Rect where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  hx : x₁ ≤ x₂
  hy : y₁ ≤ y₂

/-- The point `p` lies in `R`. -/
def Rect.Contains (R : Rect) (p : ℝ × ℝ) : Prop :=
  R.x₁ ≤ p.1 ∧ p.1 ≤ R.x₂ ∧ R.y₁ ≤ p.2 ∧ p.2 ≤ R.y₂

/-- The rectangles indexed by `S` are pairwise disjoint. -/
def IsIndependent {n : Nat} (R : Fin n → Rect) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ ∃ p, (R i).Contains p ∧ (R j).Contains p

/-- `x` is feasible for the canonical LP: nonnegative, and total weight at most `1` at every point. -/
noncomputable def IsLpFeasible {n : Nat} (R : Fin n → Rect) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
  ∀ p : ℝ × ℝ, (∑ i ∈ Finset.univ.filter (fun i => (R i).Contains p), x i) ≤ 1

/-- The canonical MISR LP has constant integrality gap. -/
def Goal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : Nat) (R : Fin n → Rect) (x : Fin n → ℝ), IsLpFeasible R x →
    ∃ S : Finset (Fin n), IsIndependent R S ∧ ∑ i, x i ≤ C * S.card

end Boundless.Problems.Curated.RectangleIndependentSetLpConstantGap
