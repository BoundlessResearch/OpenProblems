/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B163db-DB779): can standard
MaxSim late-interaction retrieval similarity act as a rank-equivalent evaluator of all Boolean CNF
formulas?

Source: J. Killingback, V. Ingale, H. Zamani, C. Musco, "Quantifying and Expanding the Theoretical
Capacity of Late-Interaction Retrieval Models" (arXiv:2607.05803, 7 Jul 2026), Conclusion (Sec. 8):
"Whether it is possible for standard MaxSim to act as a rank-equivalent evaluator of all CNFs
remains an open question." The paper proves that standard MaxSim is rank-equivalent for all positive
(monotone) CNF formulas (Thm 5.2); the general (non-monotone) case is left open. (The paper also
proposes a Signed MaxSim variant, but the open question quoted is about *standard* MaxSim.)

What `Goal` states: for every number of variables `m ≥ 1` there is a finite embedding dimension
`d ≥ 1`, a document embedding `D` sending each Boolean assignment to a non-empty finite set of
`d`-dimensional real vectors of size polynomial in `m`, and a query embedding `Q` sending each CNF
formula to a non-empty finite set of `d`-dimensional real vectors of size polynomial in `m` and the
number of clauses, such that for every CNF `φ` and assignments `x`, `y` with `φ(x)=true`,
`φ(y)=false`, the standard MaxSim similarity strictly separates them:
`maxSim (Q φ) (D x) > maxSim (Q φ) (D y)` (rank-equivalence).

Modelling choices:
* `maxInnerProd` and `maxSim` use explicit non-empty finite `List` folds (never `sSup`), so no
  junk/default values arise: `maxSim U V = Σ_{u∈U} max_{v∈V} ⟨u,v⟩` with the inner max over a list.
* Vectors are `Fin d → ℝ`; `vecDot` is the Euclidean inner product `Σ_i u i * v i`.
* Polynomial size is encoded by existential constants `c, p` with `|D x| ≤ c·(m+1)^p` and
  `|Q φ| ≤ c·(m+|φ.clauses|+1)^p`; both embeddings must be non-empty for every input.
* This is the standard-MaxSim (not Signed-MaxSim) question. Niche IR/ML-theory problem.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.MaxSimRankEquivalentCNF

/-- Euclidean inner product of two real vectors in `ℝ^d`. -/
def vecDot {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sum (fun i => u i * v i)

/-- Maximum inner product of a query vector `u` over a non-empty list of document vectors `V`. -/
def maxInnerProd {d : Nat} (u : Fin d → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | [v] => vecDot u v
  | v :: vs => max (vecDot u v) (maxInnerProd u vs)

/-- Standard MaxSim similarity `S(U, V) = Σ_{u ∈ U} max_{v ∈ V} ⟨u, v⟩`. -/
def maxSim {d : Nat} (U V : List (Fin d → ℝ)) : ℝ :=
  U.foldl (fun acc u => acc + maxInnerProd u V) 0

/-- A Boolean CNF formula over `m` variables: a conjunction of disjunctions of literals
`(var, isPositive)`. -/
structure CNFFormula (m : Nat) where
  clauses : List (List (Fin m × Bool))

/-- Evaluate a CNF formula on a Boolean assignment `x : Fin m → Bool`. -/
def evalCNF {m : Nat} (φ : CNFFormula m) (x : Fin m → Bool) : Bool :=
  φ.clauses.all (fun c => c.any (fun lit => x lit.1 == lit.2))

/-- **DB779 (Killingback–Ingale–Zamani–Musco, arXiv:2607.05803).** Can standard MaxSim act as a
rank-equivalent evaluator of all CNF formulas? -/
def Goal : Prop :=
  ∀ m : Nat, 1 ≤ m →
    ∃ (d c p : Nat), 1 ≤ d ∧ 1 ≤ c ∧
      ∃ (D : (Fin m → Bool) → List (Fin d → ℝ))
        (Q : CNFFormula m → List (Fin d → ℝ)),
        (∀ x, D x ≠ [] ∧ (D x).length ≤ c * (m + 1) ^ p) ∧
        (∀ φ, Q φ ≠ [] ∧ (Q φ).length ≤ c * (m + φ.clauses.length + 1) ^ p) ∧
        ∀ (φ : CNFFormula m) (x y : Fin m → Bool),
          evalCNF φ x = true → evalCNF φ y = false →
          maxSim (Q φ) (D x) > maxSim (Q φ) (D y)

end Boundless.Problems.Curated.MaxSimRankEquivalentCNF
