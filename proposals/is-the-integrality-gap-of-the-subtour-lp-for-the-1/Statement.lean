/-
Boundless Curated CS-F-OPT-0075: is the integrality gap of the subtour LP for the (1,2)-TSP at
most `10/9`?

Question: in the symmetric travelling salesman problem with all edge costs in `{1, 2}`, the subtour
elimination LP asks for `0 ≤ x_e ≤ 1` on the edges of the complete graph with `x(δ(v)) = 2` for
every vertex and `x(δ(S)) ≥ 2` for every nonempty proper vertex set `S`. Is the cost of an optimal
tour always at most `10/9` times the LP optimum?

Source: J. Qian, F. Schalekamp, D. P. Williamson and A. van Zuylen, "On the Integrality Gap of the
Subtour LP for the 1,2-TSP" (arXiv:1107.1630; Math. Program. 2015), abstract: "We conjecture that
when all edge costs c_ij ∈ {1,2}, the integrality gap is 10/9." They prove it when the optimal LP
solution has a certain structure, prove the unconditional bound `5/4` (their Theorem 4.4) and
verify `10/9` computationally for at most `12` cities. Instances with gap `10/9` are
known, so only the upper bound is open.

What `Goal` states: for every `n ≥ 3`, every `{1,2}`-cost function on `Fin n` (given by the
symmetric irreflexive relation `one` of cost-`1` pairs) and every feasible subtour LP solution `x`,
some Hamiltonian cycle costs at most `10/9` times the LP cost of `x`. Quantifying over all feasible
points is equivalent to bounding the LP optimum, which is attained.

Formalisation choices: vertices are `Fin (m + 3)`; an LP solution is a symmetric function
`x : V → V → ℝ` with zero diagonal, `x i j` being the value of edge `{i, j}`, so
`x(δ(S)) = ∑_{i ∈ S} ∑_{j ∉ S} x i j` and the LP cost is `∑_{i < j} c i j * x i j`; a Hamiltonian
cycle is a permutation `σ` of the vertices visited in the order `σ 0, σ 1, …` and closed by the
edge from the last vertex back to `σ 0` (`finRotate`).
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Boundless.Problems.Curated.OneTwoTspSubtourTenNinths

open Finset

/-- The `{1,2}` cost function determined by the relation `one` of cost-`1` pairs. -/
def cost {n : ℕ} (one : Fin n → Fin n → Bool) (i j : Fin n) : ℝ :=
  if one i j then 1 else 2

/-- The value `x(δ(S))` of the cut defined by `S`. -/
def cutValue {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j

/-- `x` is a feasible solution of the subtour elimination LP. -/
def SubtourFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i j ≤ 1) ∧ (∀ i j, x i j = x j i) ∧ (∀ i, x i i = 0) ∧
    (∀ v, ∑ j, x v j = 2) ∧
    (∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty → 2 ≤ cutValue x S)

/-- The LP cost `∑_{i < j} c i j * x i j`. -/
def lpCost {n : ℕ} (c x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then c i j * x i j else 0

/-- The cost of the Hamiltonian cycle visiting `σ 0, σ 1, …, σ (n - 1)` and returning to `σ 0`. -/
def tourCost {n : ℕ} (c : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, c (σ i) (σ (finRotate n i))

/-- Every feasible subtour LP solution of every `(1,2)`-instance is beaten, up to the factor `r`,
by a Hamiltonian cycle. -/
def GapAtMost (r : ℝ) : Prop :=
  ∀ m : ℕ, ∀ one : Fin (m + 3) → Fin (m + 3) → Bool,
    (∀ i j, one i j = one j i) → (∀ i, one i i = false) →
    ∀ x, SubtourFeasible x →
      ∃ σ : Equiv.Perm (Fin (m + 3)), tourCost (cost one) σ ≤ r * lpCost (cost one) x

/-- The Qian–Schalekamp–Williamson–van Zuylen conjecture: the gap is at most `10/9`. -/
def Goal : Prop := GapAtMost (10 / 9)

/-- Known (Qian–Schalekamp–Williamson–van Zuylen, Theorem 4.4): the gap is at most `5/4`. -/
def Upper : Prop := GapAtMost (5 / 4)

end Boundless.Problems.Curated.OneTwoTspSubtourTenNinths
