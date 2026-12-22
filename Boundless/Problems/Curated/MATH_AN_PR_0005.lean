import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem MATH-AN-PR-0005: Jerrum's Conjecture for Glauber Dynamics of q-Colorings

## Problem Statement
Let `G = (V, E)` be a finite loopless undirected graph on `n >= 1` vertices of maximum
degree at most `Delta`, and let `q >= Delta + 2`. The (heat-bath) Glauber dynamics on
proper `q`-colorings of `G` repeatedly picks a vertex `v in V` uniformly at random and
recolors `v` with a uniformly random color from `Fin q` not appearing among the neighbors
of `v`.

Jerrum's conjecture (Jerrum, 1995) asks whether this Markov chain mixes in time
polynomial in `n` (uniformly for all such `G`, `Delta`, and `q >= Delta + 2`), i.e.,
whether there exist universal constants `C, d : Nat` such that from every proper
`q`-coloring, the total variation distance to the uniform distribution on proper
`q`-colorings is at most `1/4` after `C * n ^ d` steps.

## References and December 2026 Status
- Mark Jerrum,
  *A very simple algorithm for estimating the number of k-colorings of a low-degree graph*,
  Random Structures & Algorithms 7(2), 157-165 (1995).
- Li and Oveis Gharan,
  arXiv:2610.37721 (October 2026; rapid mixing for q >= 1.7408 Delta and large Delta).
- Xiongxin Yang,
  *Glauber Dynamics for Sampling Colorings: Rapid Mixing above (1 + 1/e)Delta via Hidden Hard-Core Models*,
  arXiv:2611.04699 (November 2026; establishes spectral gap Omega(1/n) for q >= (1 + 1/e + gamma)Delta
  and sufficiently large Delta).
- Shuai Shao and Ke Shi,
  *A Proof of Jerrum's Conjecture on Rapid Mixing for Graph Colorings*,
  hexagon:2612.00325v2 (v1 3 Dec / v2 12 Dec 2026, https://hexagonmath.org/2612.00325v2;
  Lean 4 repository https://github.com/KeShih/proper-coloring-rapid-mixing):
  unrefereed, AI-assisted preprint claiming a complete Lean 4 proof for all q >= Delta + 2
  (not yet peer-reviewed or independently re-verified by OpenProblems).
- arXiv:2612.26738 (16 Dec 2026),
  *Optimal Mixing of Glauber Dynamics for Multi-spin Systems Near the Tree Uniqueness Threshold*
  (proves O_delta(n log(n/eps)) mixing for q >= (1 + delta)Delta and sufficiently large Delta,
  and notes Shao and Shi's announcement).
-/

namespace Boundless.Curated.MATH_AN_PR_0005

/-! ### Graphs of Bounded Maximum Degree and Proper q-Colorings -/

/-- `adj` represents a finite loopless undirected graph on `Fin n` whose maximum vertex
degree is at most `Δ`. -/
def hasMaxDegreeLe (n Δ : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u : Fin n, adj u u = false) ∧
  (∀ u v : Fin n, adj u v = adj v u) ∧
  (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj u v = true).card ≤ Δ)

/-- Boolean check for whether `σ : Fin n → Fin q` is a proper `q`-coloring of `(Fin n, adj)`. -/
def isProperColoring (n q : ℕ) (adj : Fin n → Fin n → Bool) (σ : Fin n → Fin q) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      !(adj u v) || decide (σ u ≠ σ v)

/-- The finite set `Ω` of all proper `q`-colorings of `(Fin n, adj)`. -/
def properColorings (n q : ℕ) (adj : Fin n → Fin n → Bool) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun σ => isProperColoring n q adj σ = true

/-- The set `A_v(σ)` of colors in `Fin q` absent from the neighborhood of vertex `v` under `σ`. -/
def availColors (n q : ℕ) (adj : Fin n → Fin n → Bool) (σ : Fin n → Fin q) (v : Fin n) :
    Finset (Fin q) :=
  Finset.univ.filter fun c =>
    (List.finRange n).all fun u => !(adj v u) || decide (σ u ≠ c)

/-! ### Heat-Bath Glauber Dynamics and Mixing Time -/

/-- One-step transition probability `P(σ, τ)` of the heat-bath Glauber dynamics:
pick `v ∈ Fin n` uniformly at random (`1 / n`) and recolor `v` uniformly from `A_v(σ)`.
For `τ = σ`, every vertex `v` contributes `(1 / n) * (1 / |A_v(σ)|)`; for `τ` differing
from `σ` at a single vertex `v`, only that vertex contributes. -/
noncomputable def glauberStep (n q : ℕ) (adj : Fin n → Fin n → Bool)
    (σ τ : Fin n → Fin q) : ℝ :=
  (1 / (n : ℝ)) * ∑ v : Fin n,
    if (∀ u : Fin n, u ≠ v → τ u = σ u) ∧ τ v ∈ availColors n q adj σ v then
      1 / ((availColors n q adj σ v).card : ℝ)
    else 0

/-- Distribution `P^t(σ₀, ·)` of the Glauber dynamics after `t` steps starting from `σ₀`. -/
noncomputable def glauberDist (n q : ℕ) (adj : Fin n → Fin n → Bool)
    (σ₀ : Fin n → Fin q) : ℕ → (Fin n → Fin q) → ℝ
  | 0 => fun τ => if τ = σ₀ then 1 else 0
  | t + 1 => fun τ =>
      ∑ σ ∈ properColorings n q adj,
        glauberDist n q adj σ₀ t σ * glauberStep n q adj σ τ

/-- Total variation distance `d_TV(P^t(σ₀, ·), π)` between the `t`-step Glauber
distribution and the uniform stationary distribution `π` on `properColorings n q adj`. -/
noncomputable def tvDistFromUniform (n q : ℕ) (adj : Fin n → Fin n → Bool)
    (σ₀ : Fin n → Fin q) (t : ℕ) : ℝ :=
  let Ω := properColorings n q adj
  (1 / 2 : ℝ) * ∑ τ ∈ Ω, |glauberDist n q adj σ₀ t τ - 1 / (Ω.card : ℝ)|

/-! ### Open Problem Statement -/

/-- **Open Problem MATH-AN-PR-0005 (Jerrum's Conjecture)**:
There exist universal constants `C, d : ℕ` such that for every `n ≥ 1`, every finite
loopless undirected graph `(Fin n, adj)` of maximum degree at most `Δ`, every `q ≥ Δ + 2`,
and every initial proper `q`-coloring `σ₀`, the heat-bath Glauber dynamics reaches total
variation distance at most `1/4` from the uniform distribution on proper `q`-colorings
within `C * n ^ d` steps. -/
def OpenProblem : Prop :=
  ∃ (C d : ℕ),
    ∀ (n Δ q : ℕ) (adj : Fin n → Fin n → Bool),
      1 ≤ n →
      hasMaxDegreeLe n Δ adj →
      Δ + 2 ≤ q →
      ∀ (σ₀ : Fin n → Fin q),
        σ₀ ∈ properColorings n q adj →
        tvDistFromUniform n q adj σ₀ (C * n ^ d) ≤ 1 / 4

end Boundless.Curated.MATH_AN_PR_0005
