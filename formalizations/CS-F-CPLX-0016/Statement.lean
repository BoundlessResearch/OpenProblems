import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-CPLX-0016: Does Frege p-Simulate Extended Frege?

## Problem Statement
Frege systems are standard textbook propositional proof systems with finitely many postulate
schemas and inference rules (Cook and Reckhow proved in 1979 that all Frege systems
p-simulate one another). An extended Frege (EF) system augments a Frege system with the
extension rule, allowing introduction of abbreviation postulates `p ↔ ψ` for fresh variables
`p` not appearing in `ψ`, any preceding proof line, or the final formula being proved.

Does Frege p-simulate extended Frege, i.e., does there exist a polynomial-time deterministic
Turing machine translating every extended Frege proof `π` of a formula `φ` into a Frege
proof `π'` of the same formula `φ`?

## References
- Stephen A. Cook and Robert A. Reckhow,
  *The relative efficiency of propositional proof systems*,
  Journal of Symbolic Logic 44 (1979), 36-50.
- Jeremy Avigad,
  *Plausibly Hard Combinatorial Tautologies*,
  in *Proof Complexity and Feasible Arithmetics*, DIMACS Series 39 (1998), 1-12.
-/

namespace Boundless.Curated.CS_F_CPLX_0016

/-! ### Propositional Formulas, Frege, and Extended Frege Proof Systems -/

/-- Propositional formulas over the complete basis `{¬, →}` with variables indexed by `ℕ`. -/
inductive Formula : Type where
  | var : ℕ → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula

/-- Biconditional `a ↔ b` encoded in `{¬, →}` as `¬ ((a → b) → ¬ (b → a))`. -/
def iffFormula (a b : Formula) : Formula :=
  Formula.neg (Formula.imp (Formula.imp a b) (Formula.neg (Formula.imp b a)))

/-- Predicate stating that propositional variable `v` occurs in formula `φ`. -/
def hasVar (v : ℕ) : Formula → Prop
  | Formula.var n => n = v
  | Formula.neg a => hasVar v a
  | Formula.imp a b => hasVar v a ∨ hasVar v b

/-- Lukasiewicz's complete Hilbert-style Frege postulate schemas over `{¬, →}`:
1. `A → (B → A)`;
2. `(A → (B → C)) → ((A → B) → (A → C))`;
3. `(¬ B → ¬ A) → (A → B)`. -/
def isFregeSchema (f : Formula) : Prop :=
  (∃ a b : Formula, f = Formula.imp a (Formula.imp b a)) ∨
  (∃ a b c : Formula,
    f = Formula.imp (Formula.imp a (Formula.imp b c))
          (Formula.imp (Formula.imp a b) (Formula.imp a c))) ∨
  (∃ a b : Formula,
    f = Formula.imp (Formula.imp (Formula.neg b) (Formula.neg a)) (Formula.imp a b))

/-- A valid Frege proof `π` of formula `φ`: a non-empty list ending in `φ` where every line
is either a Frege postulate or derived from two earlier lines by Modus Ponens. -/
def isFregeProof (π : List Formula) (φ : Formula) : Prop :=
  π ≠ [] ∧
  π.getLast? = some φ ∧
  ∀ (i : ℕ) (hi : i < π.length),
    isFregeSchema (π[i]'hi) ∨
    ∃ (j k : ℕ) (hj : j < i) (hk : k < i),
      π[k]'(Nat.lt_trans hk hi) = Formula.imp (π[j]'(Nat.lt_trans hj hi)) (π[i]'hi)

/-- A valid Extended Frege (EF) proof `π` of formula `φ`: a Frege proof that additionally
allows extension postulates `p ↔ ψ` where variable `p` does not occur in `ψ`, in any earlier
line of `π`, or in the target formula `φ`. -/
def isEFProof (π : List Formula) (φ : Formula) : Prop :=
  π ≠ [] ∧
  π.getLast? = some φ ∧
  ∀ (i : ℕ) (hi : i < π.length),
    isFregeSchema (π[i]'hi) ∨
    (∃ (j k : ℕ) (hj : j < i) (hk : k < i),
      π[k]'(Nat.lt_trans hk hi) = Formula.imp (π[j]'(Nat.lt_trans hj hi)) (π[i]'hi)) ∨
    (∃ (p : ℕ) (ψ : Formula),
      π[i]'hi = iffFormula (Formula.var p) ψ ∧
      ¬ hasVar p ψ ∧
      ¬ hasVar p φ ∧
      ∀ (j : ℕ) (hj : j < i), ¬ hasVar p (π[j]'(Nat.lt_trans hj hi)))

/-! ### Canonical Self-Delimiting Binary Encoding of Proofs -/

/-- Little-endian binary representation of a natural number. -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting bitstring encoding (`[true, b]` per bit, terminated by `[false, false]`). -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Prefix-free binary encoding of a propositional formula. -/
def encodeFormula : Formula → List Bool
  | Formula.var n => [false, false] ++ encodeNat n
  | Formula.neg a => [false, true] ++ encodeFormula a
  | Formula.imp a b => [true, false] ++ encodeFormula a ++ encodeFormula b

/-- Canonical injective binary encoding of a propositional proof. -/
def encodeProof (π : List Formula) : List Bool :=
  encodeNat π.length ++ π.flatMap encodeFormula

/-! ### Deterministic Single-Tape Turing Machine Transducer -/

/-- A deterministic single-tape Turing machine over tape alphabet `Fin 3`
(`0` = blank, `1` = `false`, `2` = `true`), with `numStates ≥ 2` states
(`0` = start, `1` = absorbing halt state). -/
structure DetTM where
  numStates : ℕ
  hStates : 2 ≤ numStates
  step : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Int
  hMove : ∀ q s, (step q s).2.2 = -1 ∨ (step q s).2.2 = 0 ∨ (step q s).2.2 = 1
  hHalt : ∀ s, step ⟨1, by omega⟩ s = (⟨1, by omega⟩, s, 0)

/-- Instantaneous configuration of `M`. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int → Fin 3

/-- Tape contents encoding a binary string `x` at cells `0, ..., x.length - 1` and blank
(`0`) everywhere else. -/
def stringTape (x : List Bool) (i : Int) : Fin 3 :=
  if h : 0 ≤ i ∧ i.toNat < x.length then
    if x[i.toNat]'(h.2) then 2 else 1
  else
    0

/-- Initial configuration of `M` on binary input `x`. -/
def DetTM.initConfig (M : DetTM) (x : List Bool) : TMConfig M where
  state := ⟨0, by have := M.hStates; omega⟩
  head := 0
  tape := stringTape x

/-- Single transition step of `M`. -/
def DetTM.tmStep (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  let (q', w, d) := M.step cfg.state (cfg.tape cfg.head)
  { state := q'
    head := cfg.head + d
    tape := fun i => if i = cfg.head then w else cfg.tape i }

/-- Configuration of `M` after `t` steps from `cfg`. -/
def DetTM.tmRun (M : DetTM) : ℕ → TMConfig M → TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => M.tmRun t (M.tmStep cfg)

/-- `M` halts within `T` steps on binary input `x` with output string `y` on the tape. -/
def DetTM.outputsIn (M : DetTM) (x y : List Bool) (T : ℕ) : Prop :=
  let finalCfg := M.tmRun T (M.initConfig x)
  finalCfg.state = ⟨1, by have := M.hStates; omega⟩ ∧
  finalCfg.tape = stringTape y

/-! ### Open Problem Statement -/

/-- **Frege p-Simulates Extended Frege**:
There exists a deterministic Turing machine `M` and polynomial time bound `tC * (|π| + 1)^tD`
such that for every propositional formula `φ` and every Extended Frege proof `π` of `φ`,
`M` translates `encodeProof π` within `tC * ((encodeProof π).length + 1)^tD` steps into
`encodeProof π'` for a valid Frege proof `π'` of `φ`. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (tC tD : ℕ),
    ∀ (φ : Formula) (π : List Formula),
      isEFProof π φ →
      ∃ (π' : List Formula),
        isFregeProof π' φ ∧
        M.outputsIn (encodeProof π) (encodeProof π')
          (tC * ((encodeProof π).length + 1) ^ tD)

end Boundless.Curated.CS_F_CPLX_0016
