/-
Curated Formal Open Problems (Drive), B178ai-AS1506: Gajjala's concluding conjecture on the
maximum expected cycle count of a random cycle-factor.

Question (Rishikesh Gajjala, "Counterexamples to an Extremal Conjecture for Random Cycle-Factors",
arXiv:2604.26101v2, 7 May 2026, Section 5): for a loopy `d`-regular digraph `G` on `n = k*d`
vertices, a cycle-factor is a permutation `σ` whose arcs `(v, σ v)` all lie in `G`; let `c(σ)` be
its number of cycles (fixed points counted as 1-cycles), and `M_d(n)` the maximum over such `G` of
the expected value of `c(σ)` for a uniformly random cycle-factor. After disproving the FOCS-2025
exact-maximiser conjecture, Gajjala conjectures that the additive excess over `k·H_d` is of lower
order: as `d → ∞`, `M_d(k·d) = k·H_d·(1 + o(1))` uniformly for `k ≥ 2`, where `H_d = ∑_{j=1}^d 1/j`.
The order `Θ(k·H_d)` is already known tight up to a constant (entropy method, arXiv:2507.19417);
only the sharp constant `1` is open.

What `Goal` states: the UPPER-BOUND direction of the conjecture. Since `k` disjoint copies of the
complete looped digraph `K_d^∘` already attain `k·H_d`, the conjecture is equivalent to the uniform
upper bound: for every `ε > 0` there is `d₀` such that for all `d ≥ d₀`, all `k ≥ 2`, and every
`d`-regular digraph `G` on `k*d` vertices with at least one cycle-factor, the expected cycle count
is at most `(1 + ε) * k * H_d`.

Modelling choices and caveats:
* A digraph on `Fin m` (loops allowed) is `G : Fin m → Fin m → Prop`; `IsDRegular G d` fixes both
  out- and in-degree of every vertex to `d`.
* `cycleFactors G` is the finite set of permutations with all arcs in `G`; `expCycles G` is the
  uniform average of `cycleCount` over it, where `cycleCount σ` sums the nontrivial cycles
  (`σ.cycleType.card`) and the fixed points.
* The statement encodes only the upper-bound direction (Faithfulness §6.2.5); the asymptotics are
  written in the standard "for every ε there is d₀ …" form.
* Every object is built from Mathlib `Equiv.Perm`/`cycleType`/`Finset`/`Real` primitives; there are
  no free structure fields.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.RandomCycleFactorAsymptotics

open Classical Finset

/-- A digraph on `Fin m` (loops permitted) is `d`-regular if every vertex has out-degree `d`
and in-degree `d`. -/
noncomputable def IsDRegular {m : ℕ} (G : Fin m → Fin m → Prop) (d : ℕ) : Prop :=
  (∀ u : Fin m, (Finset.univ.filter (fun v => G u v)).card = d) ∧
  (∀ v : Fin m, (Finset.univ.filter (fun u => G u v)).card = d)

/-- The finite set of cycle-factors (permutations whose arcs all lie in `G`). -/
noncomputable def cycleFactors {m : ℕ} (G : Fin m → Fin m → Prop) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ∀ u : Fin m, G u (σ u))

/-- Total number of cycles in the cycle decomposition of a permutation `σ`, counting both
nontrivial cycles (`σ.cycleType.card`) and fixed points (1-cycles). -/
noncomputable def cycleCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  σ.cycleType.card + (Finset.univ.filter (fun u : Fin m => σ u = u)).card

/-- Expected number of cycles in a uniformly random cycle-factor of `G`. -/
noncomputable def expCycles {m : ℕ} (G : Fin m → Fin m → Prop) : ℝ :=
  (∑ σ ∈ cycleFactors G, (cycleCount σ : ℝ)) / ((cycleFactors G).card : ℝ)

/-- The `d`-th harmonic number `H_d = ∑_{j=1}^d 1/j`. -/
noncomputable def harmonic (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, (1 : ℝ) / ((j : ℝ) + 1)

/-- Uniform Asymptotic Cycle-Factor Conjecture (upper-bound direction): for every `ε > 0`, there
exists `d₀` such that for every `d ≥ d₀`, every `k ≥ 2`, and every `d`-regular digraph `G` on
`k * d` vertices with at least one cycle-factor, `expCycles G ≤ (1 + ε) * k * harmonic d`. -/
def Goal : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ, 2 ≤ k →
      ∀ G : Fin (k * d) → Fin (k * d) → Prop,
        IsDRegular G d →
        (cycleFactors G).Nonempty →
        expCycles G ≤ (1 + ε) * (k : ℝ) * harmonic d

end Boundless.Problems.Curated.RandomCycleFactorAsymptotics
