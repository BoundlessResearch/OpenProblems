import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.PNat.Basic

/-!
# SE981: The Supernatural Primes Conjecture

Source: Arnaud Mayeux, "Can a natural function take only prime values? The supernatural
primes conjecture", `arXiv:2608.08643v2` [cs.LO] (08 Dec 2026), Conjecture 2.1 of [Ma25]
and Problem 1 (Section 1).

Let `𝕀 = {1, 2, 3, ...}` be the positive integers and `ℙ` be the set of prime numbers.
Natural functions are the functions `𝕀 → 𝕀` built from the identity map `n ↦ n` and
positive integer constants `c ∈ 𝕀` using finitely many pointwise additions,
multiplications, and exponentiations. Every natural function is either constant or
strictly increasing. The Supernatural Primes Conjecture asserts that no non-constant
natural function takes only prime values.
-/

namespace DriveCurated.Batch230.SE981

/-- Symbolic expressions over `𝕀 = {1, 2, ...}` built from positive integer constants,
    the variable `n`, addition, multiplication, and exponentiation. -/
inductive NatExpr : Type
  | const : ℕ+ → NatExpr
  | var : NatExpr
  | add : NatExpr → NatExpr → NatExpr
  | mul : NatExpr → NatExpr → NatExpr
  | pow : NatExpr → NatExpr → NatExpr
  deriving DecidableEq

/-- Evaluate a `NatExpr` at a positive integer `n ∈ 𝕀`. -/
def NatExpr.eval : NatExpr → ℕ+ → ℕ
  | .const c, _ => c.1
  | .var, n => n.1
  | .add e₁ e₂, n => e₁.eval n + e₂.eval n
  | .mul e₁ e₂, n => e₁.eval n * e₂.eval n
  | .pow e₁ e₂, n => (e₁.eval n) ^ (e₂.eval n)

/-- Every natural expression evaluated on `𝕀` takes strictly positive values. -/
theorem NatExpr.eval_pos (e : NatExpr) (n : ℕ+) : 0 < e.eval n := by
  induction e with
  | const c => exact c.pos
  | var => exact n.pos
  | add e₁ _ ih₁ _ => exact Nat.add_pos_left ih₁ _
  | mul _ _ ih₁ ih₂ => exact Nat.mul_pos ih₁ ih₂
  | pow _ _ ih₁ _ => exact Nat.pow_pos ih₁

/-- A natural expression defines a non-constant natural function on `𝕀`. -/
def IsNonConstantNatExpr (e : NatExpr) : Prop :=
  ∃ m n : ℕ+, e.eval m ≠ e.eval n

/-- **Open Problem SE981** (Supernatural Primes Conjecture; Mayeux `arXiv:2608.08643v2`,
    Section 1, Problem 1 / Conjecture 2.1 of [Ma25]):
    Every non-constant natural function `f : 𝕀 → 𝕀` (built from constants in `𝕀` and `n`
    via `+`, `*`, and `^`) takes at least one non-prime value. -/
def SupernaturalPrimesConjecture : Prop :=
  ∀ e : NatExpr, IsNonConstantNatExpr e → ∃ n : ℕ+, ¬ Nat.Prime (e.eval n)

/-- Explicit expression for Euler's polynomial `n ↦ n^2 + n + 41` over `𝕀`. -/
def eulerPolyExpr : NatExpr :=
  .add (.add (.pow .var (.const ⟨2, by decide⟩)) .var) (.const ⟨41, by decide⟩)

/-- Sanity check: `eulerPolyExpr` is non-constant on `𝕀` and takes a composite value at
    `n = 41`. -/
theorem sanity_eulerPolyExpr :
    IsNonConstantNatExpr eulerPolyExpr ∧ ∃ n : ℕ+, ¬ Nat.Prime (eulerPolyExpr.eval n) := by
  constructor
  · refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ?_⟩
    simp [eulerPolyExpr, NatExpr.eval]
    decide
  · refine ⟨⟨41, by decide⟩, ?_⟩
    have hval : eulerPolyExpr.eval ⟨41, by decide⟩ = 41 * 43 := by
      simp [eulerPolyExpr, NatExpr.eval]
      decide
    rw [hval]
    exact Nat.not_prime_mul (by decide) (by decide)

end DriveCurated.Batch230.SE981
