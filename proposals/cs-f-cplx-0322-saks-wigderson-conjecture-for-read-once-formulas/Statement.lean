/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B123db-TC752): the
Saks–Wigderson conjecture for read-once formulas: is the zero-error randomized decision tree
complexity of every read-once formula on `n` variables `Ω(n^α)` with `α = log₂((1 + √33)/4)`?

Source (Mika Göös and T. S. Jayram, "A Composition Theorem for Conical Juntas", CCC 2016, LIPIcs
50:5, Section 2.2): "For query complexity, Amano [1] has come close to settling this question,
known as the Saks–Wigderson conjecture [28] for the class of read-once formulas (a more general
version of the conjecture was recently disproved [4])." Saks and Wigderson (FOCS 1986) showed that
the complete binary NAND tree has zero-error randomized complexity `Θ(n^α)`, `α ≈ 0.7537`, and
conjectured that no function is easier relative to its deterministic complexity; for read-once
formulas (deterministic complexity `n`) this says that every read-once formula needs `Ω(n^α)`
expected queries. Heiman and Wigderson proved `Ω(n^0.51)`; Amano (SODA 2011) came close.

What `Goal` states (the conjectured direction): there is `c > 0` such that for every `n ≥ 1`,
every read-once formula `φ` on `n` variables and every zero-error randomized decision tree `R`
computing `φ`, some input forces at least `c · n^α` expected queries.

Modelling choices:
* Read-once formulas use binary AND/OR and NOT, every variable occurring exactly once; this is
  equivalent to read-once formulas with unbounded fan-in AND/OR gates.
* A zero-error (Las Vegas) randomized decision tree is a finite distribution with positive natural
  weights over deterministic decision trees, each computing `φ` exactly. Rational weights suffice:
  the optimal zero-error complexity is the value of a finite linear program with rational data, so
  it is attained by a rational distribution.
* The expected query count on `x` is `weightedQueries R x / totalWeight R`, compared without
  division.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.SaksWigdersonReadOnceFormulas

/-- Formulas over `n` variables with NOT and binary AND/OR. -/
inductive BoolFormula (n : Nat) where
  | var (i : Fin n)
  | not (φ : BoolFormula n)
  | and (φ ψ : BoolFormula n)
  | or (φ ψ : BoolFormula n)

/-- Value of a formula. -/
def evalFormula {n : Nat} : BoolFormula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .not φ, x => !(evalFormula φ x)
  | .and φ ψ, x => evalFormula φ x && evalFormula ψ x
  | .or φ ψ, x => evalFormula φ x || evalFormula ψ x

/-- Number of occurrences of variable `i`. -/
def varOccurrences {n : Nat} (i : Fin n) : BoolFormula n → Nat
  | .var j => if i = j then 1 else 0
  | .not φ => varOccurrences i φ
  | .and φ ψ => varOccurrences i φ + varOccurrences i ψ
  | .or φ ψ => varOccurrences i φ + varOccurrences i ψ

/-- Read-once: every variable occurs exactly once. -/
def IsReadOnce {n : Nat} (φ : BoolFormula n) : Prop :=
  ∀ i : Fin n, varOccurrences i φ = 1

/-- Deterministic decision trees. -/
inductive DecisionTree (n : Nat) where
  | leaf (b : Bool)
  | query (i : Fin n) (lo hi : DecisionTree n)

/-- Output of a decision tree. -/
def evalDT {n : Nat} : DecisionTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .query i lo hi, x => if x i then evalDT hi x else evalDT lo x

/-- Number of queries made on `x`. -/
def queriesDT {n : Nat} : DecisionTree n → (Fin n → Bool) → Nat
  | .leaf _, _ => 0
  | .query i lo hi, x => 1 + if x i then queriesDT hi x else queriesDT lo x

/-- Total weight of a weighted list of trees. -/
def totalWeight {n : Nat} (R : List (Nat × DecisionTree n)) : Nat :=
  (R.map Prod.fst).foldl (· + ·) 0

/-- Weighted number of queries on `x`. -/
def weightedQueries {n : Nat} (R : List (Nat × DecisionTree n)) (x : Fin n → Bool) : Nat :=
  (R.map fun p => p.1 * queriesDT p.2 x).foldl (· + ·) 0

/-- `R` is a zero-error randomized decision tree for `f`: positive total weight, and every tree of
positive weight computes `f`. -/
def IsZeroErrorRDT {n : Nat} (R : List (Nat × DecisionTree n)) (f : (Fin n → Bool) → Bool) :
    Prop :=
  0 < totalWeight R ∧ ∀ p ∈ R, 0 < p.1 → ∀ x : Fin n → Bool, evalDT p.2 x = f x

/-- The Saks–Wigderson exponent `log₂((1 + √33)/4) ≈ 0.7537`. -/
noncomputable def saksWigdersonExp : ℝ :=
  Real.log ((1 + Real.sqrt 33) / 4) / Real.log 2

/-- The Saks–Wigderson conjecture for read-once formulas. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ n : Nat, 1 ≤ n → ∀ φ : BoolFormula n, IsReadOnce φ →
      ∀ R : List (Nat × DecisionTree n), IsZeroErrorRDT R (evalFormula φ) →
        ∃ x : Fin n → Bool,
          c * (n : ℝ) ^ saksWigdersonExp * (totalWeight R : ℝ) ≤ (weightedQueries R x : ℝ)

end Boundless.Problems.Curated.SaksWigdersonReadOnceFormulas
