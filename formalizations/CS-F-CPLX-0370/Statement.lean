import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Open Problem CS-F-CPLX-0370: Polylogarithmic-Loss and Weak KRW Composition Conjectures

## Problem Statement
For total non-constant Boolean functions `f : {0,1}^m -> {0,1}` and `g : {0,1}^n -> {0,1}`,
let `f ◇ g : ({0,1}^n)^m -> {0,1}` denote their block composition
`(f ◇ g)(x_1, ..., x_m) = f(g(x_1), ..., g(x_m))`, and let `D(h)` denote the minimum depth of
a fan-in-two De Morgan formula (over `{∧, ∨}` with input literals and Boolean constants at
the leaves) computing `h`.

Following the December 2026 unconditional refutation of the tight additive and
sub-logarithmic-loss forms of the Karchmer-Raz-Wigderson (KRW) conjecture (including the
additive form `CS-F-CPLX-0029`, `D(f ◇ g) ≥ D(f) + D(g) - O(1)`, and every loss
`c log₂(mn) + C` with `c < 1`), do the remaining open complexity-theoretic formulations that
still suffice to separate `P` from `NC¹` hold for total Boolean functions? Specifically:

1. **Polylogarithmic-loss KRW conjecture (`PolylogLossKRW`)**: Do there exist constants
   `a ≥ 2` and `C > 0` such that for all non-constant total Boolean functions
   `f : {0,1}^m -> {0,1}` and `g : {0,1}^n -> {0,1}`,
   `D(f ◇ g) ≥ D(f) + D(g) - C * (log₂(mn))^a`?
2. **Weak (existential-inner) KRW conjecture (`WeakKRW`)**: Does there exist a constant
   `c > 0` such that for every non-constant total Boolean function `f : {0,1}^m -> {0,1}` and
   every `n ≥ 2`, there exists a total Boolean function `g : {0,1}^n -> {0,1}` satisfying
   `D(f ◇ g) ≥ D(f) + n - c * log₂(mn)`?

`OpenProblem` states the disjunction `PolylogLossKRW ∨ WeakKRW`, matching the title question
("Does the polylogarithmic-loss or weak KRW composition conjecture hold for total Boolean
functions?"). Proving either branch settles `OpenProblem` positively (and implies
`P ⊄ NC¹`); disproving `OpenProblem` refutes both remaining open forms simultaneously.

## Modelling Notes
- Including `const (b : Bool)` leaves at depth `0` ensures that the set of depths of De Morgan
  formulas computing `h` is nonempty for every total Boolean function `h : (Fin k -> Bool) -> Bool`
  (including constant functions), while coinciding identically with constant-free De Morgan
  formula depth on every non-constant Boolean function (as in `CS-F-CPLX-0029`).
- Quantifying `a : ℕ` with `2 ≤ a` in `PolylogLossKRW` is logically equivalent to quantifying
  over real exponents `a ≥ 2`, because `Real.logb 2 (m * n) ≥ 1` whenever `m * n ≥ 2` and
  `Real.logb 2 1 = 0`.
- Non-constancy of `f` (resp. `g`) implies `1 ≤ m` (resp. `1 ≤ n`), so `1 ≤ m * n` and
  `0 ≤ Real.logb 2 ((m * n : ℕ) : ℝ)` unconditionally.

## References
- Mauricio Karchmer, Ran Raz, and Avi Wigderson,
  *Super-logarithmic depth lower bounds via the direct sum in communication complexity*,
  Computational Complexity 5 (1995), 191-204.
- Dmitry Gavinsky, Or Meir, Omri Weinstein, and Avi Wigderson,
  *Toward Better Formula Lower Bounds: The Composition of a Function and a Universal Relation*,
  SIAM Journal on Computing 46 (2017), 114-131 (STOC 2014).
- Irit Dinur and Or Meir,
  *Toward the KRW Composition Conjecture: Cubic Formula Lower Bounds via Communication Complexity*,
  Computational Complexity 27 (2018), 375-462 (CCC 2016).
- Ivan Mihajlin and Alexander Smal,
  *Toward Better Depth Lower Bounds: The XOR-KRW Conjecture*,
  CCC 2021, LIPIcs Vol. 200, 38:1-38:24.
-/

namespace Boundless.Curated.CS_F_CPLX_0370

/-! ### Fan-in-Two De Morgan Formulas and Depth -/

/-- Fan-in-two De Morgan formulas over variable type `α`, with Boolean constants and signed
input literals at the leaves and binary `and` / `or` internal gates. -/
inductive DeMorganFormula (α : Type) : Type where
  | const (b : Bool) : DeMorganFormula α
  | lit (v : α) (positive : Bool) : DeMorganFormula α
  | and (φ ψ : DeMorganFormula α) : DeMorganFormula α
  | or (φ ψ : DeMorganFormula α) : DeMorganFormula α

/-- Evaluation of a De Morgan formula on a Boolean assignment `x : α → Bool`. -/
def DeMorganFormula.eval {α : Type} (x : α → Bool) : DeMorganFormula α → Bool
  | .const b => b
  | .lit v pos => if pos then x v else !(x v)
  | .and φ ψ => φ.eval x && ψ.eval x
  | .or φ ψ => φ.eval x || ψ.eval x

/-- Depth of a De Morgan formula: leaves have depth `0`, and each binary gate adds `1`. -/
def DeMorganFormula.depth {α : Type} : DeMorganFormula α → ℕ
  | .const _ => 0
  | .lit _ _ => 0
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1

/-- Minimum De Morgan formula depth `D(h)` of a total Boolean function `h : (α → Bool) → Bool`. -/
noncomputable def depthOf {α : Type} (h : (α → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ φ : DeMorganFormula α, φ.depth = d ∧ ∀ x, φ.eval x = h x}

/-! ### Block Composition and Non-Constancy -/

/-- Block composition `(f ◇ g)(x_1, ..., x_m) = f(g(x_1), ..., g(x_m))` on `Fin m × Fin n`. -/
def compose {m n : ℕ} (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool) :
    (Fin m × Fin n → Bool) → Bool :=
  fun x => f fun i => g fun j => x (i, j)

/-- A total Boolean function is non-constant if it takes two distinct output values. -/
def NonConstant {α : Type} (h : (α → Bool) → Bool) : Prop :=
  ∃ x y : α → Bool, h x ≠ h y

/-! ### Open KRW Conjecture Formulations -/

/-- **Polylogarithmic-Loss KRW Conjecture (total Boolean functions)**:
There exist constants `a ≥ 2` and `C > 0` such that for all non-constant total Boolean
functions `f : {0,1}^m → {0,1}` and `g : {0,1}^n → {0,1}`,
`D(f ◇ g) ≥ D(f) + D(g) - C * (log₂(mn))^a`. -/
def PolylogLossKRW : Prop :=
  ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
    ∀ (m n : ℕ) (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool),
      NonConstant f → NonConstant g →
      (depthOf f : ℝ) + (depthOf g : ℝ) ≤
        (depthOf (compose f g) : ℝ) + C * (Real.logb 2 ((m * n : ℕ) : ℝ)) ^ a

/-- **Weak (Existential-Inner) KRW Conjecture (total Boolean functions)**:
There exists a constant `c > 0` such that for every non-constant total Boolean function
`f : {0,1}^m → {0,1}` and every `n ≥ 2`, there exists a total Boolean function
`g : {0,1}^n → {0,1}` satisfying `D(f ◇ g) ≥ D(f) + n - c * log₂(mn)`. -/
def WeakKRW : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (m n : ℕ) (f : (Fin m → Bool) → Bool),
      NonConstant f → 2 ≤ n →
      ∃ g : (Fin n → Bool) → Bool,
        (depthOf f : ℝ) + (n : ℝ) ≤
          (depthOf (compose f g) : ℝ) + c * Real.logb 2 ((m * n : ℕ) : ℝ)

/-- **Open Problem CS-F-CPLX-0370**:
Does either the polylogarithmic-loss (`a ≥ 2`) or the weak (existential-inner) KRW
composition conjecture hold for total Boolean functions? -/
def OpenProblem : Prop :=
  PolylogLossKRW ∨ WeakKRW

end Boundless.Curated.CS_F_CPLX_0370
