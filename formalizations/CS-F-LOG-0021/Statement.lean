import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-LOG-0021: Decidability of FO² Over Presburger Arithmetic With Perfect Squares

## Problem Statement
Let `FO²⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩` be the set of first-order sentences over
the integers with addition, subtraction, order, modular congruences (`≡_m` for `m ≥ 2`),
and a unary predicate for the perfect squares (`∃ k : ℤ, k * k = t`), using at most two
distinct variables (variables may be requantified; quantifiers are unrestricted).

Bacik, Nieuwveld, Ouaknine, Vahanwala, Venkatesh, and Wieser (arXiv:2605.16985, May 2026)
prove decidability of the one-variable fragment and leave open whether the truth of
sentences in this two-variable fragment is decidable.

## References
- Bacik, Nieuwveld, Ouaknine, Vahanwala, Venkatesh, and Wieser,
  *On Variable-Bounded Non-Linear Expansions of Presburger Arithmetic*,
  arXiv:2605.16985 (May 2026).
-/

namespace Boundless.Curated.CS_F_LOG_0021

/-! ### Two-Variable First-Order Logic Over `⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩` -/

/-- Linear integer terms over the two variables `Bool` (`false` = `x`, `true` = `y`). -/
inductive LinTerm : Type where
  | var : Bool → LinTerm
  | zero : LinTerm
  | one : LinTerm
  | add : LinTerm → LinTerm → LinTerm
  | sub : LinTerm → LinTerm → LinTerm
  | neg : LinTerm → LinTerm

/-- Two-variable first-order formulas over `⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩`.
Modulus parameter `m` in `cong m t1 t2` represents congruence modulo `m + 2` (so every
modulus `≥ 2` is represented without an extra proof field). -/
inductive FO2Formula : Type where
  | eq : LinTerm → LinTerm → FO2Formula
  | lt : LinTerm → LinTerm → FO2Formula
  | cong : ℕ → LinTerm → LinTerm → FO2Formula
  | isSquare : LinTerm → FO2Formula
  | not : FO2Formula → FO2Formula
  | and : FO2Formula → FO2Formula → FO2Formula
  | existsVar : Bool → FO2Formula → FO2Formula

/-- Check whether variable `v : Bool` occurs in term `t`. -/
def termHasVar (v : Bool) : LinTerm → Bool
  | .var u => u == v
  | .zero => false
  | .one => false
  | .add t1 t2 => termHasVar v t1 || termHasVar v t2
  | .sub t1 t2 => termHasVar v t1 || termHasVar v t2
  | .neg t => termHasVar v t

/-- Check whether variable `v : Bool` occurs free in formula `φ`. -/
def hasFreeVar (v : Bool) : FO2Formula → Bool
  | .eq t1 t2 => termHasVar v t1 || termHasVar v t2
  | .lt t1 t2 => termHasVar v t1 || termHasVar v t2
  | .cong _ t1 t2 => termHasVar v t1 || termHasVar v t2
  | .isSquare t => termHasVar v t
  | .not φ => hasFreeVar v φ
  | .and φ ψ => hasFreeVar v φ || hasFreeVar v ψ
  | .existsVar u φ => if u == v then false else hasFreeVar v φ

/-- `φ` is a closed `FO²` sentence (neither variable occurs free). -/
def isSentence (φ : FO2Formula) : Prop :=
  hasFreeVar false φ = false ∧ hasFreeVar true φ = false

/-- Evaluate a linear term over `Int` under variable assignment `env : Bool → Int`. -/
def evalTerm (env : Bool → Int) : LinTerm → Int
  | .var v => env v
  | .zero => 0
  | .one => 1
  | .add t1 t2 => evalTerm env t1 + evalTerm env t2
  | .sub t1 t2 => evalTerm env t1 - evalTerm env t2
  | .neg t => - evalTerm env t

/-- Tarski satisfaction of an `FO²` formula over `⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩`. -/
def evalFO2 : (Bool → Int) → FO2Formula → Prop
  | env, .eq t1 t2 => evalTerm env t1 = evalTerm env t2
  | env, .lt t1 t2 => evalTerm env t1 < evalTerm env t2
  | env, .cong m t1 t2 =>
      ∃ q : Int, evalTerm env t1 - evalTerm env t2 = ((m + 2 : ℕ) : Int) * q
  | env, .isSquare t => ∃ k : Int, k * k = evalTerm env t
  | env, .not φ => ¬ evalFO2 env φ
  | env, .and φ ψ => evalFO2 env φ ∧ evalFO2 env ψ
  | env, .existsVar v φ =>
      ∃ a : Int, evalFO2 (fun u => if u = v then a else env u) φ

/-- Truth of a closed `FO²` sentence in `⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩`. -/
def holdsInZ (φ : FO2Formula) : Prop :=
  evalFO2 (fun _ => 0) φ

/-! ### Prefix-Free Binary Encoding and Deterministic Turing Machine Decidability -/

/-- Little-endian binary digits of a natural number. -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting bitstring encoding. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Prefix-free binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Canonical prefix-free injective binary encoding of a `LinTerm`. -/
def encodeTerm : LinTerm → List Bool
  | .var v => [false, false, false, v]
  | .zero => [false, false, true]
  | .one => [false, true, false]
  | .add t1 t2 => [false, true, true] ++ encodeTerm t1 ++ encodeTerm t2
  | .sub t1 t2 => [true, false, false] ++ encodeTerm t1 ++ encodeTerm t2
  | .neg t => [true, false, true] ++ encodeTerm t

/-- Canonical prefix-free injective binary encoding of an `FO2Formula`. -/
def encodeFO2 : FO2Formula → List Bool
  | .eq t1 t2 => [false, false, false] ++ encodeTerm t1 ++ encodeTerm t2
  | .lt t1 t2 => [false, false, true] ++ encodeTerm t1 ++ encodeTerm t2
  | .cong m t1 t2 => [false, true, false] ++ encodeNat m ++ encodeTerm t1 ++ encodeTerm t2
  | .isSquare t => [false, true, true] ++ encodeTerm t
  | .not φ => [true, false, false] ++ encodeFO2 φ
  | .and φ ψ => [true, false, true] ++ encodeFO2 φ ++ encodeFO2 ψ
  | .existsVar v φ => [true, true, false, v] ++ encodeFO2 φ

/-- Deterministic single-tape Turing machine over tape alphabet `Fin 3` (`0` = blank,
`1` = `false`, `2` = `true`), with `numStates ≥ 3` (`0` = start, `1` = accept,
`2` = reject) where accept and reject are absorbing. -/
structure DetTM where
  numStates : ℕ
  hStates : 3 ≤ numStates
  step : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Int
  hMove : ∀ q s, (step q s).2.2 = -1 ∨ (step q s).2.2 = 0 ∨ (step q s).2.2 = 1
  hAccept : ∀ s, (step ⟨1, by omega⟩ s).1 = ⟨1, by omega⟩
  hReject : ∀ s, (step ⟨2, by omega⟩ s).1 = ⟨2, by omega⟩

/-- Instantaneous configuration of `M`. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int → Fin 3

/-- Initial configuration with binary input `x` placed at cells `0, ..., x.length - 1`. -/
def DetTM.initConfig (M : DetTM) (x : List Bool) : TMConfig M where
  state := ⟨0, by have := M.hStates; omega⟩
  head := 0
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < x.length then
      if x[i.toNat]'(h.2) then 2 else 1
    else
      0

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

/-- `M` accepts binary input `x` within `T` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨1, by have := M.hStates; omega⟩

/-- `M` rejects binary input `x` within `T` steps. -/
def DetTM.rejectsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨2, by have := M.hStates; omega⟩

/-! ### Open Problem Statement -/

/-- **Decidability of `FO²⟨ℤ; 0, 1, +, -, <, (≡_m)_{m ≥ 2}, ℤ²⟩`**:
There exists a deterministic Turing machine `M` that decides truth in `ℤ` for every
closed two-variable first-order sentence over Presburger arithmetic expanded with the
perfect-square predicate. -/
def OpenProblem : Prop :=
  ∃ M : DetTM, ∀ φ : FO2Formula, isSentence φ →
    (holdsInZ φ → ∃ T : ℕ, M.acceptsIn (encodeFO2 φ) T) ∧
    (¬ holdsInZ φ → ∃ T : ℕ, M.rejectsIn (encodeFO2 φ) T)

end Boundless.Curated.CS_F_LOG_0021
