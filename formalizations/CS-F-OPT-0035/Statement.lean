import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Fintype.Fin

/-!
# CS-F-OPT-0035 — What is the extension complexity of the spanning tree polytope of $K_n$? Is it $o(n^3)$?

Let $P_n \subseteq \mathbb{R}^{E(K_n)}$ be the spanning tree polytope of the complete
graph $K_n$, i.e., the convex hull of the edge-incidence vectors of all spanning trees on
`Fin n`. The extension complexity $\mathrm{xc}(P_n)$ is the minimum number of linear
inequalities $r$ of a polyhedron $Q = \{y \in \mathbb{R}^d : A y \le b\}$ whose image
under a linear map $\pi : \mathbb{R}^d \to \mathbb{R}^{E(K_n)}$ equals $P_n$.
Wong (1980) and Martin (1991) gave $O(n^3)$ extended formulations; in December 2026,
Nico Pelleriti and Sebastian Pokutta posted AI-assisted, Lean-verified preprints proving
unconditional lower bounds of $\Omega(n^2 \log n)$ (`arXiv:2612.14834` v1) and
$\Omega(n^3 / (\ln n)^3)$ (`hexagon:2612.04008v1`). Whether $\mathrm{xc}(P_n) = o(n^3)$
remains open.

## References
- Richard T. Wong,
  *Integer programming formulations of the traveling salesman problem*,
  Proceedings of the IEEE International Conference on Circuits and Computers, pp. 149–152 (1980).
- R. Kipp Martin,
  *Using separation algorithms to generate mixed integer model reformulations*,
  Operations Research Letters 10(3), pp. 119–128 (1991).
- Kaveh Khoshkhah and Dirk Oliver Theis,
  *On the Combinatorial Lower Bound for the Extension Complexity of the Spanning Tree Polytope*,
  Operations Research Letters 46(3), pp. 352–355 (2018); arXiv:1702.01424.
- Sebastian Pokutta,
  *(Approximate) Symmetric Extension Complexity of the Spanning Tree Polytope*,
  arXiv:2606.17017 (2026).
- Nico Pelleriti and Sebastian Pokutta,
  *Unconditional Superquadratic / Near-Cubic Lower Bounds for the Extension Complexity of the Spanning Tree Polytope*,
  arXiv:2612.14834 / hexagon:2612.04008v1 (Dec 2026, AI-assisted Lean-verified preprints).
-/

namespace Boundless.Curated.CS_F_OPT_0035

/-- The $\binom{n}{2}$ undirected edges of the complete graph $K_n$ on `Fin n`. -/
abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- The $0/1$ edge-incidence vector in $\mathbb{R}^{E(K_n)}$ of a simple graph `T` on `Fin n`. -/
def treeIndicator {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] : Edge n → ℝ :=
  fun e => if T.Adj e.val.1 e.val.2 then 1 else 0

/-- The spanning tree polytope $P_n \subseteq \mathbb{R}^{E(K_n)}$: the convex hull of
the edge-incidence vectors of all spanning trees (`T.IsTree`) on `Fin n`. -/
def spanningTreePolytope (n : ℕ) : Set (Edge n → ℝ) :=
  convexHull ℝ
    { x : Edge n → ℝ |
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
        T.IsTree ∧ x = treeIndicator T }

/-- Predicate asserting that $P_n$ admits an extended formulation of size `r`: a
polyhedron $Q = \{y \in \mathbb{R}^d : A y \le b\}$ defined by `r` linear inequalities
and a linear projection $\pi : \mathbb{R}^d \to \mathbb{R}^{E(K_n)}$ such that
$\pi(Q) = P_n$. -/
def hasExtendedFormulation (n r : ℕ) : Prop :=
  ∃ (d : ℕ) (A : Matrix (Fin r) (Fin d) ℝ) (b : Fin r → ℝ)
    (π : (Fin d → ℝ) →ₗ[ℝ] (Edge n → ℝ)),
    π '' { y : Fin d → ℝ | ∀ i : Fin r, A.mulVec y i ≤ b i } =
      spanningTreePolytope n

/--
Is the extension complexity of the spanning tree polytope of $K_n$ strictly subcubic,
i.e., $\mathrm{xc}(P_n) = o(n^3)$?
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that, for every
$n \ge \max(N_0, 2)$, $P_n$ admits an extended formulation with $r \le \varepsilon n^3$
linear inequalities.
-/
def OpenProblem : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 ≤ n →
      ∃ r : ℕ, hasExtendedFormulation n r ∧ (r : ℝ) ≤ ε * (n : ℝ) ^ 3

end Boundless.Curated.CS_F_OPT_0035
