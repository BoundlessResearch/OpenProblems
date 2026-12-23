/-!
# Open Problem CS-F-LOG-0164: Non-Collapse of Buss's Bounded Arithmetic Hierarchy T₂ⁱ

## Problem Statement
Let `T₂ⁱ` be Buss's first-order theory of bounded arithmetic in the language
`{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}` axiomatized by the open `BASIC` axioms together with the
induction scheme for `Sigma_i^b` formulas. Does Buss's hierarchy `T₂¹ ⊆ T₂² ⊆ ⋯` fail to
collapse, i.e., do there exist `i > j ≥ 1` such that `T₂ⁱ ≠ T₂ʲ` (some sentence is provable
in `T₂ⁱ` but not in `T₂ʲ`)?

By Gödel's completeness theorem and the downward Löwenheim-Skolem theorem for countable
first-order theories (and the inclusion `T₂ʲ ⊆ T₂ⁱ` for `j < i`), `T₂ⁱ ≠ T₂ʲ` is
equivalent to the existence of a `{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}`-structure `M : Type`
that models `T₂ʲ` (`BASIC` plus `Sigma_j^b`-induction) while failing `T₂ⁱ` (failing some
instance of `Sigma_i^b`-induction).

## References
- Samuel R. Buss,
  *Bounded Arithmetic*, Bibliopolis, Naples (1986).
- Jan Krajíček, Pavel Pudlák, and Gaisi Takeuti,
  *Bounded arithmetic and the polynomial hierarchy*,
  Annals of Pure and Applied Logic 52(1-2) (1991), 143-153.
- Igor C. Oliveira,
  *Meta-Mathematics of Computational Complexity Theory*,
  SIGACT News Complexity Theory Column, arXiv:2504.04416 (2025), Open Problem 5.5.
-/

namespace Boundless.Curated.CS_F_LOG_0164

/-! ### Buss's Language `{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}` and `Sigma_i^b` / `Pi_i^b` Hierarchy -/

/-- Terms in Buss's language `{0, S, +, ·, ⌊x/2⌋, |x|, #}`. -/
inductive BussTerm : Type where
  | var : Nat → BussTerm
  | zero : BussTerm
  | succ : BussTerm → BussTerm
  | add : BussTerm → BussTerm → BussTerm
  | mul : BussTerm → BussTerm → BussTerm
  | half : BussTerm → BussTerm
  | len : BussTerm → BussTerm
  | smash : BussTerm → BussTerm → BussTerm

/-- Bounded formulas in Buss's language `{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}`, distinguishing
ordinary bounded quantifiers (`∃ v ≤ t`, `∀ v ≤ t`) from sharply bounded quantifiers
(`∃ v ≤ |t|`, `∀ v ≤ |t|`). Bounding terms are evaluated in the outer environment before
binding `v`, enforcing strict boundedness. -/
inductive BussFormula : Type where
  | eq : BussTerm → BussTerm → BussFormula
  | le : BussTerm → BussTerm → BussFormula
  | not : BussFormula → BussFormula
  | and : BussFormula → BussFormula → BussFormula
  | or : BussFormula → BussFormula → BussFormula
  | bddExists : Nat → BussTerm → BussFormula → BussFormula
  | bddForall : Nat → BussTerm → BussFormula → BussFormula
  | sharpExists : Nat → BussTerm → BussFormula → BussFormula
  | sharpForall : Nat → BussTerm → BussFormula → BussFormula

/-- Mutual inductive classification of `Sigma_i^b` (`isPol = true`) and `Pi_i^b` (`isPol = false`)
formulas in Buss's bounded quantifier hierarchy:
- Level `0`: sharply bounded formulas (`Sigma_0^b = Pi_0^b`), built from atomic formulas using
  Boolean connectives and sharply bounded quantifiers `∃ v ≤ |t|`, `∀ v ≤ |t|`.
- Level `i + 1`: `Sigma_{i+1}^b` contains `Sigma_i^b ∪ Pi_i^b` and is closed under `∧`, `∨`,
  sharply bounded quantifiers, and bounded existential quantifiers `∃ v ≤ t` (and negation
  of `Pi_{i+1}^b` formulas); `Pi_{i+1}^b` is dual. -/
inductive IsBussClass : Bool → Nat → BussFormula → Prop where
  | eq (pol : Bool) (i : Nat) (t1 t2 : BussTerm) :
      IsBussClass pol i (.eq t1 t2)
  | le (pol : Bool) (i : Nat) (t1 t2 : BussTerm) :
      IsBussClass pol i (.le t1 t2)
  | liftSame {pol : Bool} {i : Nat} {φ : BussFormula} :
      IsBussClass pol i φ → IsBussClass pol (i + 1) φ
  | liftFlip {pol : Bool} {i : Nat} {φ : BussFormula} :
      IsBussClass (!pol) i φ → IsBussClass pol (i + 1) φ
  | not {pol : Bool} {i : Nat} {φ : BussFormula} :
      IsBussClass (!pol) i φ → IsBussClass pol i (.not φ)
  | and {pol : Bool} {i : Nat} {φ ψ : BussFormula} :
      IsBussClass pol i φ → IsBussClass pol i ψ → IsBussClass pol i (.and φ ψ)
  | or {pol : Bool} {i : Nat} {φ ψ : BussFormula} :
      IsBussClass pol i φ → IsBussClass pol i ψ → IsBussClass pol i (.or φ ψ)
  | sharpExists {pol : Bool} {i : Nat} (v : Nat) (t : BussTerm) {φ : BussFormula} :
      IsBussClass pol i φ → IsBussClass pol i (.sharpExists v t φ)
  | sharpForall {pol : Bool} {i : Nat} (v : Nat) (t : BussTerm) {φ : BussFormula} :
      IsBussClass pol i φ → IsBussClass pol i (.sharpForall v t φ)
  | bddExists {i : Nat} (v : Nat) (t : BussTerm) {φ : BussFormula} :
      IsBussClass true (i + 1) φ → IsBussClass true (i + 1) (.bddExists v t φ)
  | bddForall {i : Nat} (v : Nat) (t : BussTerm) {φ : BussFormula} :
      IsBussClass false (i + 1) φ → IsBussClass false (i + 1) (.bddForall v t φ)

/-- Formula `φ` belongs to Buss's class `Sigma_i^b`. -/
def isSigmaB (i : Nat) (φ : BussFormula) : Prop :=
  IsBussClass true i φ

/-! ### First-Order Structures, Buss's `BASIC` Axioms, and `T₂ⁱ` -/

/-- A first-order structure in Buss's language `{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}`. -/
structure BussStruct (M : Type) where
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M
  half : M → M
  len : M → M
  smash : M → M → M
  le : M → M → Prop

/-- Environment update `env[v ↦ a]`. -/
def updateEnv {M : Type} (env : Nat → M) (v : Nat) (a : M) : Nat → M :=
  fun u => if u = v then a else env u

/-- Evaluation of a `BussTerm` in `S` under variable assignment `env`. -/
def evalTerm {M : Type} (S : BussStruct M) (env : Nat → M) : BussTerm → M
  | .var v => env v
  | .zero => S.zero
  | .succ t => S.succ (evalTerm S env t)
  | .add t1 t2 => S.add (evalTerm S env t1) (evalTerm S env t2)
  | .mul t1 t2 => S.mul (evalTerm S env t1) (evalTerm S env t2)
  | .half t => S.half (evalTerm S env t)
  | .len t => S.len (evalTerm S env t)
  | .smash t1 t2 => S.smash (evalTerm S env t1) (evalTerm S env t2)

/-- Tarski satisfaction of a `BussFormula` in `S` under variable assignment `env`. -/
def evalFormula {M : Type} (S : BussStruct M) : (Nat → M) → BussFormula → Prop
  | env, .eq t1 t2 => evalTerm S env t1 = evalTerm S env t2
  | env, .le t1 t2 => S.le (evalTerm S env t1) (evalTerm S env t2)
  | env, .not φ => ¬ evalFormula S env φ
  | env, .and φ ψ => evalFormula S env φ ∧ evalFormula S env ψ
  | env, .or φ ψ => evalFormula S env φ ∨ evalFormula S env ψ
  | env, .bddExists v t φ =>
      ∃ y : M, S.le y (evalTerm S env t) ∧ evalFormula S (updateEnv env v y) φ
  | env, .bddForall v t φ =>
      ∀ y : M, S.le y (evalTerm S env t) → evalFormula S (updateEnv env v y) φ
  | env, .sharpExists v t φ =>
      ∃ y : M, S.le y (S.len (evalTerm S env t)) ∧ evalFormula S (updateEnv env v y) φ
  | env, .sharpForall v t φ =>
      ∀ y : M, S.le y (S.len (evalTerm S env t)) → evalFormula S (updateEnv env v y) φ

/-- Buss's open `BASIC` axioms for `{0, S, +, ·, ⌊x/2⌋, |x|, #, ≤}` (Buss 1986, Ch. 2). -/
def SatisfiesBASIC {M : Type} (S : BussStruct M) : Prop :=
  let one := S.succ S.zero
  let two := S.succ one
  (∀ x y, S.le y x → S.le y (S.succ x)) ∧
  (∀ x, x ≠ S.succ x) ∧
  (∀ x, S.le S.zero x) ∧
  (∀ x y, (S.le x y ∧ x ≠ y) ↔ S.le (S.succ x) y) ∧
  (∀ x, x ≠ S.zero → S.mul two x ≠ S.zero) ∧
  (∀ x y, S.le y x ∨ S.le x y) ∧
  (∀ x y, S.le x y → S.le y x → x = y) ∧
  (∀ x y z, S.le x y → S.le y z → S.le x z) ∧
  (S.len S.zero = S.zero) ∧
  (∀ x, x ≠ S.zero → S.len (S.mul two x) = S.succ (S.len x)) ∧
  (∀ x, S.len (S.succ (S.mul two x)) = S.succ (S.len x)) ∧
  (S.len one = one) ∧
  (∀ x y, S.le x y → S.le (S.len x) (S.len y)) ∧
  (∀ x y, S.len (S.smash x y) = S.succ (S.mul (S.len x) (S.len y))) ∧
  (∀ x, S.smash S.zero x = one) ∧
  (∀ x y, x ≠ S.zero → S.smash (S.mul two x) y = S.mul (S.smash one y) (S.smash x y)) ∧
  (∀ x y, S.smash (S.succ (S.mul two x)) y = S.mul (S.smash one y) (S.smash x y)) ∧
  (∀ x y, S.smash x y = S.smash y x) ∧
  (S.smash one one = two) ∧
  (∀ x y, S.le (S.len x) (S.len y) → S.le (S.smash x one) (S.smash y one)) ∧
  (∀ x y z, S.le x y → S.le (S.add x z) (S.add y z)) ∧
  (∀ x, S.add x S.zero = x) ∧
  (∀ x y, S.add x (S.succ y) = S.succ (S.add x y)) ∧
  (∀ x y, S.add x y = S.add y x) ∧
  (∀ x y z, S.add (S.add x y) z = S.add x (S.add y z)) ∧
  (∀ x, S.mul x S.zero = S.zero) ∧
  (∀ x y, S.mul x (S.succ y) = S.add (S.mul x y) x) ∧
  (∀ x y, S.mul x y = S.mul y x) ∧
  (∀ x y z, S.mul (S.mul x y) z = S.mul x (S.mul y z)) ∧
  (∀ x y z, S.mul x (S.add y z) = S.add (S.mul x y) (S.mul x z)) ∧
  (∀ x y z, S.le x y → S.le (S.mul x z) (S.mul y z)) ∧
  (S.half S.zero = S.zero) ∧
  (∀ x, S.half (S.mul two x) = x) ∧
  (∀ x, S.half (S.succ (S.mul two x)) = x) ∧
  (∀ x, x = S.mul two (S.half x) ∨ x = S.succ (S.mul two (S.half x)))

/-- Structure `S` models Buss's bounded arithmetic theory `T₂ⁱ` (`BASIC` plus full
`Sigma_i^b`-induction with arbitrary parameters). -/
def SatisfiesT2 (i : Nat) {M : Type} (S : BussStruct M) : Prop :=
  SatisfiesBASIC S ∧
  ∀ (φ : BussFormula) (v : Nat) (env : Nat → M),
    isSigmaB i φ →
    evalFormula S (updateEnv env v S.zero) φ →
    (∀ x : M, evalFormula S (updateEnv env v x) φ →
      evalFormula S (updateEnv env v (S.succ x)) φ) →
    ∀ x : M, evalFormula S (updateEnv env v x) φ

/-! ### Open Problem Statement -/

/-- **Non-Collapse of Buss's `T₂ⁱ` Hierarchy**:
There exist `i > j ≥ 1` such that `T₂ⁱ ≠ T₂ʲ` (equivalently, by Gödel's completeness
theorem and the downward Löwenheim-Skolem theorem, there exists a structure `M : Type`
modeling `T₂ʲ` that does not model `T₂ⁱ`). -/
def OpenProblem : Prop :=
  ∃ (i j : Nat), 1 ≤ j ∧ j < i ∧
    ∃ (M : Type) (S : BussStruct M),
      SatisfiesT2 j S ∧ ¬ SatisfiesT2 i S

end Boundless.Curated.CS_F_LOG_0164
