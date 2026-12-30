/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B166db-DB790): can every
similarity expressible by standard MaxSim late-interaction retrieval be approximated by a sparse
infinite-dimensional inner product?

Source: J. Killingback, V. Ingale, H. Zamani, C. Musco, "Quantifying and Expanding the Theoretical
Capacity of Late-Interaction Retrieval Models" (arXiv:2607.05803, 7 Jul 2026). The paper shows that
MaxSim can exactly replicate the inner product of sparse infinite-dimensional vectors (and that a
finite-dimensional standard inner product cannot); it then states as open: "it is an open question
whether all similarities expressible by MaxSim could be exactly expressed or closely approximated by
a sparse infinite-dimension inner product." This formalises the approximation ("closely
approximated") direction.

What `Goal` states: for every embedding dimension `d ≥ 1`, token count `m ≥ 1` and additive
tolerance `ε > 0`, there is a uniform sparsity bound `s : ℕ` and two feature maps
`φQ, φD : List (Fin d → ℝ) → SparseInfVec` sending `m`-token sets to finitely supported vectors in
`ℝ^ℕ`, each with at most `s` nonzero entries, such that the sparse inner product
`⟨φQ U, φD V⟩` approximates the standard MaxSim similarity `S(U,V) = Σ_{u∈U} max_{v∈V} ⟨u,v⟩`
within `ε` on every pair `(U, V)` of unit-ball `m`-token sets.

Modelling choices (carrying the batch caveats):
* `vecDot`/`maxInnerProd`/`maxSim` use explicit `List` folds over non-empty token sets (never `sSup`),
  so no junk/default values arise; `maxSim U V = Σ_{u∈U} max_{v∈V} ⟨u,v⟩`.
* A sparse infinite-dimensional vector is modelled as `SparseInfVec`: a finite list of `(index, value)`
  pairs over `ℕ`-indexed coordinates with distinct indices; `sparseInnerProd` is the exact inner
  product of two such vectors.
* The sparsity `s` is **uniform** (one bound for all inputs on both sides) and the tolerance `ε` is
  **additive**, as the open question's "closely approximated" reading demands.
* The domain is restricted to **unit-ball `m`-token sets** (`|U| = |V| = m`, every token `u` with
  `⟨u,u⟩ ≤ 1`), matching the normalised embeddings of late-interaction retrieval.
* This is the *approximation* question. It is distinct from the companion open question of the same
  paper — whether standard MaxSim is a rank-equivalent evaluator of all CNF formulas — which is on the
  site as `CS-E-IR-0049`. Niche information-retrieval / ML-theory problem.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.MaxSimApproxSparseInfInnerProduct

/-- Euclidean inner product of two real vectors in `ℝ^d`. -/
def vecDot {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sum (fun i => u i * v i)

/-- Maximum inner product of a query vector `u` over a (non-empty) list of document vectors `V`,
    computed by an explicit list fold so no default value is used on the non-empty lists of interest. -/
def maxInnerProd {d : Nat} (u : Fin d → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | [v] => vecDot u v
  | v :: vs => max (vecDot u v) (maxInnerProd u vs)

/-- Standard MaxSim late-interaction similarity `S(U, V) = Σ_{u ∈ U} max_{v ∈ V} ⟨u, v⟩`. -/
def maxSim {d : Nat} (U V : List (Fin d → ℝ)) : ℝ :=
  U.foldl (fun acc u => acc + maxInnerProd u V) 0

/-- A finitely supported ("sparse") vector in `ℝ^ℕ`, represented by a finite list of `(index, value)`
    pairs with pairwise distinct indices. -/
structure SparseInfVec where
  entries : List (Nat × ℝ)
  hNodup : (entries.map Prod.fst).Nodup

/-- Exact inner product of two finitely supported vectors in `ℝ^ℕ`. -/
def sparseInnerProd (a b : SparseInfVec) : ℝ :=
  a.entries.foldl (fun acc p =>
    match b.entries.find? (fun q => q.1 == p.1) with
    | some q => acc + p.2 * q.2
    | none => acc) 0

/--
**DB790 (Frontier 2026 — Killingback, Ingale, Zamani & Musco, 7 Jul 2026, arXiv:2607.05803v1)**:
Can every similarity expressible by standard MaxSim late-interaction retrieval be closely
approximated by a sparse infinite-dimensional inner product?

For every embedding dimension `d ≥ 1`, token count `m ≥ 1` and additive tolerance `ε > 0`, do there
exist a uniform sparsity bound `s` and sparse feature maps `φQ, φD` sending unit-ball `m`-token sets
in `ℝ^d` to finitely supported vectors in `ℝ^ℕ`, each with at most `s` nonzero entries, whose inner
product approximates standard MaxSim within `ε` on all such pairs?
-/
def Goal : Prop :=
  ∀ (d m : Nat) (ε : ℝ), 1 ≤ d → 1 ≤ m → 0 < ε →
    ∃ (s : Nat) (φQ φD : List (Fin d → ℝ) → SparseInfVec),
      (∀ U, (φQ U).entries.length ≤ s) ∧
      (∀ V, (φD V).entries.length ≤ s) ∧
      ∀ (U V : List (Fin d → ℝ)),
        U.length = m → V.length = m →
        (∀ u ∈ U, vecDot u u ≤ 1) →
        (∀ v ∈ V, vecDot v v ≤ 1) →
        |sparseInnerProd (φQ U) (φD V) - maxSim U V| ≤ ε

end Boundless.Problems.Curated.MaxSimApproxSparseInfInnerProduct
