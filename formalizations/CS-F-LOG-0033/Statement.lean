import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic

/-!
Open Problem CS-F-LOG-0033:
Is the first-order theory of the natural numbers with order and a predicate
for the primes decidable?

Primary sources:
- Paul T. Bateman, Carl G. Jockusch, Jr., and Alan R. Woods,
  "Decidability and undecidability of theories with a predicate for the primes",
  Journal of Symbolic Logic 58 (1993), no. 2, pp. 672-687.
- Joris Nieuwveld,
  "On Presburger Arithmetic Expanded with Prime Numbers", arXiv:2611.32977 (2026).
- Valérie Berthé, Toghrul Karimov, Joris Nieuwveld, Joël Ouaknine, Mihir Vahanwala, and James Worrell,
  "On the Decidability of Monadic Theories of Arithmetic Predicates", arXiv:2405.07953.

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_LOG_0033

/-- First-order formulas in the relational signature `{<, P}` (with equality `=`),
using de Bruijn variable indices `ℕ`. -/
inductive FOFormula where
  | eq : ℕ → ℕ → FOFormula
  | lt : ℕ → ℕ → FOFormula
  | isPrime : ℕ → FOFormula
  | not : FOFormula → FOFormula
  | imp : FOFormula → FOFormula → FOFormula
  | exists_ : FOFormula → FOFormula
  deriving DecidableEq

/-- A formula has all free variable indices strictly below `depth`. -/
def BoundedVars : ℕ → FOFormula → Prop
  | depth, FOFormula.eq i j => i < depth ∧ j < depth
  | depth, FOFormula.lt i j => i < depth ∧ j < depth
  | depth, FOFormula.isPrime i => i < depth
  | depth, FOFormula.not φ => BoundedVars depth φ
  | depth, FOFormula.imp φ ψ => BoundedVars depth φ ∧ BoundedVars depth ψ
  | depth, FOFormula.exists_ φ => BoundedVars (depth + 1) φ

/-- A closed first-order sentence has no free variables (`depth = 0`). -/
def IsSentence (φ : FOFormula) : Prop :=
  BoundedVars 0 φ

/-- Prepend a newly bound natural number to a de Bruijn variable assignment. -/
def extendEnv (a : ℕ) (env : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => env k

/-- Exact Tarski satisfaction of a first-order `{<, P}`-formula in the structure
`⟨ℕ; <, Nat.Prime⟩`. -/
def Holds (env : ℕ → ℕ) : FOFormula → Prop
  | FOFormula.eq i j => env i = env j
  | FOFormula.lt i j => env i < env j
  | FOFormula.isPrime i => Nat.Prime (env i)
  | FOFormula.not φ => ¬ Holds env φ
  | FOFormula.imp φ ψ => Holds env φ → Holds env ψ
  | FOFormula.exists_ φ => ∃ a : ℕ, Holds (extendEnv a env) φ

/-- Explicit injective Gödel numbering of `{<, P}`-formulas into `ℕ` via
Cantor pairing `Nat.pair`. -/
def encodeFormula : FOFormula → ℕ
  | FOFormula.eq i j => Nat.pair 0 (Nat.pair i j)
  | FOFormula.lt i j => Nat.pair 1 (Nat.pair i j)
  | FOFormula.isPrime i => Nat.pair 2 i
  | FOFormula.not φ => Nat.pair 3 (encodeFormula φ)
  | FOFormula.imp φ ψ => Nat.pair 4 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | FOFormula.exists_ φ => Nat.pair 5 (encodeFormula φ)

/-- Open Problem CS-F-LOG-0033: Is the first-order theory of `⟨ℕ; <, P⟩`
(where `P` is the set of prime numbers) algorithmically decidable? -/
def OpenProblem : Prop :=
  ∃ decide : ℕ → Bool,
    Computable decide ∧
    ∀ φ : FOFormula, IsSentence φ →
      (decide (encodeFormula φ) = true ↔ Holds (fun _ => 0) φ)

end Boundless.Curated.CS_F_LOG_0033
