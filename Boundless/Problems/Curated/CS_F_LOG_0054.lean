/-!
# Open Problem CS-F-LOG-0054: Does IΔ₀ Prove That There Are Infinitely Many Primes?

## Problem Statement
Let `IΔ₀` be the first-order theory of bounded arithmetic in the language `{0, 1, +, ·, <}`
consisting of the basic axioms of arithmetic (`PA⁻`: non-negative part of a discretely
ordered commutative ring) together with the induction scheme for all bounded (`Δ₀`)
formulas. Let `IP` be the sentence `∀ x, ∃ p > x, IsPrime(p)`.

Wilkie (Logic Colloquium '77, 1978) asked whether `IΔ₀ ⊢ IP`. Paris, Wilkie, and Woods
(J. Symbolic Logic 53, 1988) proved `IΔ₀ + Δ₀-WPHP ⊢ IP`, but whether `IΔ₀` alone proves
`IP` remains a longstanding open problem.

By Gödel's completeness theorem and the downward Löwenheim-Skolem theorem for countable
first-order theories, `IΔ₀ ⊢ IP` is equivalent to the semantic consequence: every
`{0, 1, +, ·, <}`-structure `M : Type` satisfying `PA⁻` and the `Δ₀`-induction scheme
also satisfies `IP`.

## References
- A. J. Wilkie,
  *Some results and problems on weak systems of arithmetic*,
  in Logic Colloquium '77, North-Holland (1978), 285-296.
- J. B. Paris, A. J. Wilkie, and A. R. Woods,
  *Provability of the pigeonhole principle and the existence of infinitely many primes*,
  Journal of Symbolic Logic 53(4) (1988), 1235-1244.
- Romeo Meštrović,
  *Euclid's theorem on the infinitude of primes: a historical survey of its proofs
  (300 B.C.--2022) and another new proof*,
  arXiv:1202.3670 (2012; rev. v4, 2023).
-/

namespace Boundless.Curated.CS_F_LOG_0054

/-! ### First-Order Language `{0, 1, +, ·, <}` and `Δ₀` Formulas -/

/-- First-order arithmetic terms over variables indexed by `Nat` in `{0, 1, +, ·}`. -/
inductive ArithTerm : Type where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | one : ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- Bounded (`Δ₀`) first-order formulas in `{0, 1, +, ·, <}`.
In `bddExists v bound φ`, the bounding term `bound` is evaluated in the outer environment
before binding `v` to a witness `< eval bound`, so `∃ v < bound, φ` is strictly bounded.
Bounded universal quantification `∀ v < bound, φ` is expressible as
`not (bddExists v bound (not φ))`. -/
inductive Delta0Formula : Type where
  | eq : ArithTerm → ArithTerm → Delta0Formula
  | lt : ArithTerm → ArithTerm → Delta0Formula
  | not : Delta0Formula → Delta0Formula
  | and : Delta0Formula → Delta0Formula → Delta0Formula
  | bddExists : Nat → ArithTerm → Delta0Formula → Delta0Formula

/-! ### First-Order Structures and `IΔ₀` Axioms -/

/-- A first-order structure in the language `{0, 1, +, ·, <}`. -/
structure ArithStruct (M : Type) where
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  lt : M → M → Prop

/-- Environment update `env[v ↦ a]`. -/
def updateEnv {M : Type} (env : Nat → M) (v : Nat) (a : M) : Nat → M :=
  fun u => if u = v then a else env u

/-- Evaluation of an arithmetic term in `S` under variable assignment `env`. -/
def evalTerm {M : Type} (S : ArithStruct M) (env : Nat → M) : ArithTerm → M
  | .var v => env v
  | .zero => S.zero
  | .one => S.one
  | .add t1 t2 => S.add (evalTerm S env t1) (evalTerm S env t2)
  | .mul t1 t2 => S.mul (evalTerm S env t1) (evalTerm S env t2)

/-- Tarski satisfaction of a `Δ₀` formula in `S` under variable assignment `env`. -/
def evalDelta0 {M : Type} (S : ArithStruct M) : (Nat → M) → Delta0Formula → Prop
  | env, .eq t1 t2 => evalTerm S env t1 = evalTerm S env t2
  | env, .lt t1 t2 => S.lt (evalTerm S env t1) (evalTerm S env t2)
  | env, .not φ => ¬ evalDelta0 S env φ
  | env, .and φ ψ => evalDelta0 S env φ ∧ evalDelta0 S env ψ
  | env, .bddExists v bound φ =>
      ∃ y : M, S.lt y (evalTerm S env bound) ∧ evalDelta0 S (updateEnv env v y) φ

/-- The basic axioms of arithmetic `PA⁻` (non-negative part of a discretely ordered
commutative ring) in `{0, 1, +, ·, <}`. -/
def SatisfiesPAMinus {M : Type} (S : ArithStruct M) : Prop :=
  (∀ x y z, S.add (S.add x y) z = S.add x (S.add y z)) ∧
  (∀ x y, S.add x y = S.add y x) ∧
  (∀ x, S.add x S.zero = x) ∧
  (∀ x y z, S.mul (S.mul x y) z = S.mul x (S.mul y z)) ∧
  (∀ x y, S.mul x y = S.mul y x) ∧
  (∀ x, S.mul x S.one = x) ∧
  (∀ x, S.mul x S.zero = S.zero) ∧
  (∀ x y z, S.mul x (S.add y z) = S.add (S.mul x y) (S.mul x z)) ∧
  (∀ x, ¬ S.lt x x) ∧
  (∀ x y z, S.lt x y → S.lt y z → S.lt x z) ∧
  (∀ x y, S.lt x y ∨ x = y ∨ S.lt y x) ∧
  (∀ x, ¬ S.lt x S.zero) ∧
  S.lt S.zero S.one ∧
  (∀ x, ¬ (S.lt S.zero x ∧ S.lt x S.one)) ∧
  (∀ x y z, S.lt x y → S.lt (S.add x z) (S.add y z)) ∧
  (∀ x y z, S.lt x y → S.lt S.zero z → S.lt (S.mul x z) (S.mul y z)) ∧
  (∀ x y, S.lt x y → ∃ z, S.add x z = y)

/-- The `Δ₀`-induction scheme: every `Δ₀`-definable subset (with parameters `env`)
containing `0` and closed under `+ 1` contains every element of `M`. -/
def SatisfiesIDelta0 {M : Type} (S : ArithStruct M) : Prop :=
  ∀ (φ : Delta0Formula) (v : Nat) (env : Nat → M),
    evalDelta0 S (updateEnv env v S.zero) φ →
    (∀ x : M, evalDelta0 S (updateEnv env v x) φ →
      evalDelta0 S (updateEnv env v (S.add x S.one)) φ) →
    ∀ x : M, evalDelta0 S (updateEnv env v x) φ

/-- Primality in `S`: `1 < p` and every factorization `a · b = p` has `a = 1` or `b = 1`. -/
def IsPrime {M : Type} (S : ArithStruct M) (p : M) : Prop :=
  S.lt S.one p ∧ ∀ a b : M, S.mul a b = p → a = S.one ∨ b = S.one

/-- The sentence `IP`: for every `x`, there exists a prime `p > x`. -/
def SatisfiesIP {M : Type} (S : ArithStruct M) : Prop :=
  ∀ x : M, ∃ p : M, S.lt x p ∧ IsPrime S p

/-! ### Open Problem Statement -/

/-- **Does `IΔ₀` prove `IP`?**:
Every first-order `{0, 1, +, ·, <}`-structure `M : Type` satisfying `PA⁻` and the
`Δ₀`-induction scheme satisfies `IP` (by Gödel's completeness theorem and the downward
Löwenheim-Skolem theorem, equivalent to `IΔ₀ ⊢ IP`). -/
def OpenProblem : Prop :=
  ∀ (M : Type) (S : ArithStruct M),
    SatisfiesPAMinus S → SatisfiesIDelta0 S → SatisfiesIP S

end Boundless.Curated.CS_F_LOG_0054
