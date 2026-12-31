import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Open Problem TC1181: Super-Linear Non-Redundancy of the BoolBCK CSP Predicate

Primary source: Joshua Brakensiek, Venkatesan Guruswami, Bart M. P. Jansen, Victor Lagerkvist,
and Magnus Wahlström, "Separating Non-Redundancy via Hypergraph Projections" (IPEC 2026 Best Paper),
`arXiv:2605.19055v2` [cs.CC], Section 1 and Section 5.

The 9-ary Boolean predicate `BoolBCK ⊆ {0, 1}⁹` consists of the five non-identity `3 × 3`
permutation matrices read in row-major order:
`{010100001, 001010100, 100001010, 001100010, 010001100}`.
While adding the identity matrix `100010001` makes the predicate balanced (hence linear NRD `O(n)`),
`BoolBCK` itself is imbalanced via a 5-tuple alternating sum and has become the canonical testbed
for classifying Boolean predicates with near-linear vs. super-linear non-redundancy (`NRD`).

Primary open question (Section 5, `arXiv:2605.19055v2`): does `BoolBCK` exhibit a super-linear
non-redundancy lower bound `NRD(BoolBCK, n) = Ω(n^{1 + ε})` for some constant `ε > 0`?
(Note: subsequent work `arXiv:2610.38664v1` establishes the upper bound
`NRD(BoolBCK, n) = O(n^{3/2} log^{5/2} n)`, while super-linear lower bounds vs. `Ω(n)` remain open.)
-/

namespace DriveCurated.Batch231.TC1181

/-- Helper building a 9-bit Boolean tuple from nine explicit Boolean entries. -/
def row9 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Bool) : Fin 9 → Bool
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | 5 => a₅
  | 6 => a₆
  | 7 => a₇
  | 8 => a₈

/-- The 9-ary Boolean predicate `BoolBCK ⊆ {0, 1}⁹` (`arXiv:2605.19055v2`, Section 1):
    all five non-identity `3 × 3` permutation matrices in row-major order. -/
def boolBCK : Finset (Fin 9 → Bool) :=
  { row9 false true false true false false false false true,
    row9 false false true false true false true false false,
    row9 true false false false false true false true false,
    row9 false false true true false false false true false,
    row9 false true false false false true true false false }

/-- A collection `clauses` of `r`-ary constraints over `n` Boolean variables is non-redundant
    with respect to Boolean predicate `P` if every constraint `c ∈ clauses` is not implied
    by all other constraints: there exists an assignment `ψ : Fin n → Bool` falsifying `c`
    while satisfying every `c' ∈ clauses` with `c' ≠ c`. -/
def IsNonRedundant {r n : ℕ} (P : Finset (Fin r → Bool))
    (clauses : Finset (Fin r → Fin n)) : Prop :=
  ∀ c ∈ clauses, ∃ ψ : Fin n → Bool,
    (fun i => ψ (c i)) ∉ P ∧
    ∀ c' ∈ clauses, c' ≠ c → (fun i => ψ (c' i)) ∈ P

/-- **Open Problem TC1181** (Brakensiek, Guruswami, Jansen, Lagerkvist, and Wahlström
    `arXiv:2605.19055v2`, Sections 1 and 5): `BoolBCK` has super-linear non-redundancy,
    i.e., there exist constants `c, ε > 0` such that for all sufficiently large `n`, there
    exists a non-redundant `n`-variable `CSP(BoolBCK)` instance with at least `c * n^(1 + ε)`
    clauses. -/
def BoolBCKSuperlinearNRDConjecture : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ clauses : Finset (Fin 9 → Fin n),
      IsNonRedundant boolBCK clauses ∧ c * (n : ℝ) ^ (1 + ε) ≤ (clauses.card : ℝ)

/-- Sanity check on `boolBCK` and `IsNonRedundant`:
    1. `boolBCK` has cardinality `5`.
    2. The `3 × 3` identity permutation matrix `100010001` does not lie in `boolBCK`.
    3. The singleton clause `{id : Fin 9 → Fin 9}` on `9` variables is non-redundant. -/
theorem sanity_boolBCK_basic :
    boolBCK.card = 5 ∧
    row9 true false false false true false false false true ∉ boolBCK ∧
    IsNonRedundant boolBCK ({id} : Finset (Fin 9 → Fin 9)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro c hc
  simp only [Finset.mem_singleton] at hc
  subst hc
  refine ⟨fun _ => false, ?_, ?_⟩
  · decide
  · intro c' hc' hne
    simp only [Finset.mem_singleton] at hc'
    exact False.elim (hne hc')

end DriveCurated.Batch231.TC1181
