/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B132db-TC790):
Bérczi–Liu–Reis–Tarnawski Conjecture 5 on prefix-constrained matroid-basis discrepancy.

Question: Bérczi, Liu, Reis and Tarnawski, "Weighted Equitability and Matroid-Constrained
Discrepancy" (arXiv:2608.13983, Aug 2026), Conjecture 5: is there a universal constant `C > 0` such
that for every matroid `M` on `[n]`, nonnegative weights `w` and point `x` in the base polytope,
there is a basis `B` with every weighted prefix satisfying
`|∑_{i ≤ t} w_i (1{i ∈ B} - x_i)| ≤ C · max_i w_i`? They prove a bound `C = O(log n)` in general
(and `C = 1` for binary weights or uniform matroids); the universal-constant case is open.

What `Goal` states: there is a single constant `C > 0`, independent of `n`, such that for every
finite matroid, nonnegative weight vector and base-polytope point, some basis has all weighted prefix
sums within additive `C · max_i w_i`.

Formalisation / modelling choices:
* `FiniteMatroid` carries all three independence axioms; a basis is a maximal independent set; the
  base polytope is the set of convex combinations of basis indicator vectors.
* The constant `C` is quantified OUTSIDE `n`, so an `O(log n)` bound does NOT satisfy `Goal` — the
  conjecture asks for a universal constant.
* This is DISTINCT FROM the site entries CS-F-OPT-0012 and CS-F-OPT-0014 (prefix Komlós for unit
  vectors in `ℝ^d`): those are unit-vector prefix discrepancy, not matroid-constrained.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace Boundless.Problems.Curated.PrefixMatroidBasisDiscrepancy

/-- A finite matroid on `Fin n` carrying the three independence axioms. -/
structure FiniteMatroid (n : Nat) where
  indep : Finset (Fin n) → Prop
  empty_indep : indep ∅
  hereditary : ∀ A B, indep B → A ⊆ B → indep A
  exchange : ∀ A B, indep A → indep B → A.card < B.card →
    ∃ e ∈ B \ A, indep (insert e A)

/-- A basis is a maximal independent set. -/
def IsBasis {n : Nat} (M : FiniteMatroid n) (B : Finset (Fin n)) : Prop :=
  M.indep B ∧ ∀ I, M.indep I → B ⊆ I → B = I

/-- `x` lies in the matroid base polytope `P(M)`: a convex combination of basis indicators. -/
def InBasePolytope {n : Nat} (M : FiniteMatroid n) (x : Fin n → ℝ) : Prop :=
  ∃ (m : Nat) (Bs : Fin m → Finset (Fin n)) (lam : Fin m → ℝ),
    (∀ j, IsBasis M (Bs j)) ∧
    (∀ j, 0 ≤ lam j) ∧
    (Finset.univ.sum lam = 1) ∧
    (∀ i : Fin n, x i = Finset.univ.sum fun j => if i ∈ Bs j then lam j else 0)

/-- Maximum of a nonnegative weight vector. -/
noncomputable def maxNonnegWeight {n : Nat} (w : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 w

/-- **Bérczi–Liu–Reis–Tarnawski Conjecture 5**: a universal `C > 0` bounding, for every matroid,
    weight vector and base-polytope point, some basis's weighted prefix discrepancy. -/
def Goal : Prop :=
  ∃ C : ℝ, C > 0 ∧
    ∀ (n : Nat), n ≥ 1 →
      ∀ (M : FiniteMatroid n) (w : Fin n → ℝ),
        (∀ i, 0 ≤ w i) →
        ∀ (x : Fin n → ℝ),
          InBasePolytope M x →
          ∃ B : Finset (Fin n),
            IsBasis M B ∧
            ∀ t : Fin n,
              let pref := Finset.univ.filter fun i : Fin n => i.val ≤ t.val
              |pref.sum (fun i => if i ∈ B then w i else 0) -
                pref.sum (fun i => w i * x i)| ≤ C * maxNonnegWeight w

end Boundless.Problems.Curated.PrefixMatroidBasisDiscrepancy
