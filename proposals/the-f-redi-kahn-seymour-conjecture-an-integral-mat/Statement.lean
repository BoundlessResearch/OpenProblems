/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B132db-TC788): the
Füredi–Kahn–Seymour conjecture on weighted hypergraph matching.

Question: Füredi, Kahn and Seymour (Combinatorica 13, 1993) conjectured that for every finite
hypergraph with nonnegative edge weights there is an integral matching `M` with
`∑_{e ∈ M} (|e| - 1 + 1/|e|) w(e) ≥ w*`, where `w*` is the optimal fractional matching value. Bansal
and Harris, "Some remarks on hypergraph matching and the Füredi–Kahn–Seymour conjecture"
(arXiv:2011.07097, RSA 2023), restate it and note "While the general conjecture remains open, we give
several new improved bounds." It is proved for uniform, intersecting, constant-weight and rank-3
hypergraphs; general rank `≥ 4` is open.

What `Goal` states: for every finite hypergraph on `Fin n` (`n ≥ 1`) with nonempty hyperedges and
nonnegative weights `w`, there is a matching `M` whose scaled weight
`∑_{e ∈ M} (|e| - 1 + 1/|e|) w(e)` is at least the value `∑_{e} w(e) x(e)` of every fractional
matching `x` (equivalently, at least the fractional optimum `w*`).

Formalisation / modelling choices:
* A matching is a set of pairwise-disjoint hyperedges; a fractional matching assigns nonnegative
  weights with per-vertex sum `≤ 1`. Stating "`≥` every fractional matching's value" captures
  "`≥ w*`" without having to exhibit the optimum. The `+1/|e|` term uses real division (edges are
  nonempty, so `|e| ≥ 1`).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.FurediKahnSeymourConjecture

/-- `M ⊆ E` is a matching if its hyperedges are pairwise disjoint. -/
def IsHypergraphMatching {n : Nat} (E M : Finset (Finset (Fin n))) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- A fractional matching: nonnegative weights with per-vertex sum `≤ 1`. -/
def IsFractionalMatching {n : Nat} (E : Finset (Finset (Fin n)))
    (x : Finset (Fin n) → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ x e) ∧
  ∀ v : Fin n, (E.filter fun e => v ∈ e).sum x ≤ 1

/-- **Füredi–Kahn–Seymour conjecture (1993)**: an integral matching whose scaled weight dominates
    every fractional matching's value. -/
def Goal : Prop :=
  ∀ (n : Nat), n ≥ 1 →
    ∀ (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.Nonempty) →
      ∀ (w : Finset (Fin n) → ℝ),
        (∀ e ∈ E, 0 ≤ w e) →
        ∃ M : Finset (Finset (Fin n)),
          IsHypergraphMatching E M ∧
          ∀ x : Finset (Fin n) → ℝ,
            IsFractionalMatching E x →
            E.sum (fun e => w e * x e) ≤
              M.sum (fun e => ((e.card : ℝ) - 1 + 1 / (e.card : ℝ)) * w e)

end Boundless.Problems.Curated.FurediKahnSeymourConjecture
