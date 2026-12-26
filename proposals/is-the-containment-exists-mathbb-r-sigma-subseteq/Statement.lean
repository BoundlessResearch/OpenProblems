/-
Boundless Curated (Curated Formal Open Problems (Drive), B172db-SE807): is the containment of the
existential theory of the reals with summation operators in `PSPACE` strict,
`∃ℝ^Σ ⊊ PSPACE`?

Source: Markus Bläser, Julian Dörfler, Maciej Liśkiewicz, Benito van der Zander, "The Existential
Theory of the Reals with Summation Operators" (arXiv:2405.04697, May 2024; ISAAC 2024). The class
`∃ℝ^Σ` adds exponential (Boolean) summation operators to the existential theory of the reals; the
paper proves `∃ℝ^Σ ⊆ PSPACE` and conjectures, verbatim: "We conjecture that this inclusion is
strict, as this class is equivalent to adding a VNP-oracle to a polynomial time nondeterministic
real RAM."

What `Goal` states: the separation `∃ℝ^Σ ⊊ PSPACE`, modelled as the non-existence of a polynomial
-time many-one (Word-RAM) reduction from `TQBF` (the canonical `PSPACE`-complete language) to the
`∃ℝ^Σ`-complete satisfiability language `SumETR_SAT(R)`, for every real closed field `R`. If such a
reduction existed for some `R`, then `PSPACE ⊆ ∃ℝ^Σ` and the containment would not be strict; its
non-existence for every `R` is exactly the strict-separation claim.

Modelling choices:
* `SumETR_SAT(R)` is satisfiability of quantifier-free Boolean combinations of polynomial(-with-
  summation) (in)equalities over a real closed field `R`, evaluated exactly via an abstract
  `RealClosedField` structure (ordered field + square roots of nonnegatives). This avoids importing
  `Real` while staying exact over every real closed field, e.g. `ℝ`.
* The reduction runs on a deterministic Word-RAM with indirect addressing and masked `w`-bit
  arithmetic (the shared Word-RAM model), producing the output list of words.
* CAVEAT: this is an abstract reduction model. The word width `stdWordWidth(len) = max 64 (2·log₂)`
  truncates formula rational constants modulo `2^w`; this cannot falsify a negative / separation
  statement (the Goal asserts that *no* reduction exists), so the truncation is harmless here.
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Defs

namespace Boundless.Problems.Curated.SumEtrStrictlyInPspace

/-! ### Word-RAM model (w-bit registers, indirect addressing, total halting) -/

/-- Word-RAM instructions operating on `w`-bit unsigned words (`mod 2^w`). -/
inductive WordRAMInstr where
  | loadConst (dst : Nat) (val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)
  deriving DecidableEq

/-- A uniform word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit word-RAM with binary input words in `mem[0..n-1]` and length `n`
in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit word-RAM. -/
def stepWordRAM (w : Nat) (prog : WordRAMProg) (st : WordRAMState) : WordRAMState :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w v else st.regs r }
    | .mov d s =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.regs s else st.regs r }
    | .loadInd d a =>
        let addr := st.regs a
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem addr else st.regs r }
    | .storeInd a s =>
        let addr := st.regs a
        { st with pc := st.pc + 1, mem := fun m => if m = addr then st.regs s else st.mem m }
    | .add d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a + st.regs b) else st.regs r }
    | .sub d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a - st.regs b) else st.regs r }
    | .mul d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a * st.regs b) else st.regs r }
    | .div d a b =>
        let bv := st.regs b
        let q := if bv = 0 then 0 else st.regs a / bv
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w q else st.regs r }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a &&& st.regs b) else st.regs r }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ||| st.regs b) else st.regs r }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ^^^ st.regs b) else st.regs r }
    | .shl d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a <<< shift) else st.regs r }
    | .shr d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a >>> shift) else st.regs r }
    | .jz reg tgt =>
        { st with pc := if st.regs reg = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt outReg =>
        { st with halted := true, output := st.regs outReg }

/-- Iterate `stepWordRAM` for `steps` deterministic steps. -/
def runWordRAMSteps (w : Nat) (prog : WordRAMProg) : Nat → WordRAMState → WordRAMState
  | 0, st => st
  | n + 1, st => runWordRAMSteps w prog n (stepWordRAM w prog st)

/-- Execute a `w`-bit word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Standard logarithmic word-width schedule for Word-RAM computations. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-! ### `∃ℝ^Σ`: existential theory of the reals with summation operators -/

/-- Arithmetic expressions with exponential summation operators `∑_{b ∈ {0,1}} e` over real-valued
variables `x₀, …` and Boolean summation variables `b₀, …`. -/
inductive SumETRExpr : Type where
  | const : Rat → SumETRExpr
  | realVar : Nat → SumETRExpr
  | boolVar : Nat → SumETRExpr
  | add : SumETRExpr → SumETRExpr → SumETRExpr
  | sub : SumETRExpr → SumETRExpr → SumETRExpr
  | mul : SumETRExpr → SumETRExpr → SumETRExpr
  | sumBool : Nat → SumETRExpr → SumETRExpr

/-- Quantifier-free Boolean combination of polynomial-with-summation (in)equalities. -/
inductive SumETRFormula : Type where
  | eqExpr : SumETRExpr → SumETRExpr → SumETRFormula
  | leExpr : SumETRExpr → SumETRExpr → SumETRFormula
  | neg : SumETRFormula → SumETRFormula
  | conj : SumETRFormula → SumETRFormula → SumETRFormula
  | disj : SumETRFormula → SumETRFormula → SumETRFormula

/-- An abstract real closed field carrier (ordered field with square roots of nonnegatives),
avoiding `Real` while remaining exact over every real closed field `R`, e.g. `ℝ`. -/
structure RealClosedField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  le : Carrier → Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add : ∀ a b c, le a b → le (add a c) (add b c)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  exists_sqrt : ∀ a, le zero a → ∃ r, mul r r = a

/-- Embed `Nat` into any `RealClosedField`. -/
def rcfOfNat (R : RealClosedField) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (rcfOfNat R n) R.one

/-- Embed `Int` into any `RealClosedField`. -/
def rcfOfInt (R : RealClosedField) (z : Int) : R.Carrier :=
  if z ≥ 0 then rcfOfNat R z.natAbs else R.neg (rcfOfNat R z.natAbs)

/-- Embed `Rat` into any `RealClosedField`. -/
def rcfOfRat (R : RealClosedField) (q : Rat) : R.Carrier :=
  R.mul (rcfOfInt R q.num) (R.inv (rcfOfNat R q.den))

/-- Evaluate a `SumETRExpr` in `R` under real assignment `rv` and Boolean assignment `bv`. -/
def evalSumETRExpr (R : RealClosedField) (rv : Nat → R.Carrier) (bv : Nat → Bool) :
    SumETRExpr → R.Carrier
  | .const q => rcfOfRat R q
  | .realVar i => rv i
  | .boolVar j => if bv j then R.one else R.zero
  | .add e₁ e₂ => R.add (evalSumETRExpr R rv bv e₁) (evalSumETRExpr R rv bv e₂)
  | .sub e₁ e₂ => R.add (evalSumETRExpr R rv bv e₁) (R.neg (evalSumETRExpr R rv bv e₂))
  | .mul e₁ e₂ => R.mul (evalSumETRExpr R rv bv e₁) (evalSumETRExpr R rv bv e₂)
  | .sumBool j e =>
      R.add (evalSumETRExpr R rv (fun k => if k = j then false else bv k) e)
            (evalSumETRExpr R rv (fun k => if k = j then true else bv k) e)

/-- Evaluate a `SumETRFormula` in `R`. -/
def evalSumETRFormula (R : RealClosedField) (rv : Nat → R.Carrier) : SumETRFormula → Prop
  | .eqExpr e₁ e₂ => evalSumETRExpr R rv (fun _ => false) e₁ = evalSumETRExpr R rv (fun _ => false) e₂
  | .leExpr e₁ e₂ => R.le (evalSumETRExpr R rv (fun _ => false) e₁) (evalSumETRExpr R rv (fun _ => false) e₂)
  | .neg φ => ¬ evalSumETRFormula R rv φ
  | .conj φ ψ => evalSumETRFormula R rv φ ∧ evalSumETRFormula R rv ψ
  | .disj φ ψ => evalSumETRFormula R rv φ ∨ evalSumETRFormula R rv ψ

/-- Canonical prefix-free encoding of `SumETRExpr` as `List Nat`. -/
def encodeSumETRExpr : SumETRExpr → List Nat
  | .const q => [0, if q.num < 0 then 1 else 0, q.num.natAbs, q.den]
  | .realVar i => [1, i]
  | .boolVar j => [2, j]
  | .add e₁ e₂ => 3 :: (encodeSumETRExpr e₁ ++ encodeSumETRExpr e₂)
  | .sub e₁ e₂ => 4 :: (encodeSumETRExpr e₁ ++ encodeSumETRExpr e₂)
  | .mul e₁ e₂ => 5 :: (encodeSumETRExpr e₁ ++ encodeSumETRExpr e₂)
  | .sumBool j e => 6 :: j :: encodeSumETRExpr e

/-- Canonical prefix-free encoding of `SumETRFormula` as `List Nat`. -/
def encodeSumETRFormula : SumETRFormula → List Nat
  | .eqExpr e₁ e₂ => 0 :: (encodeSumETRExpr e₁ ++ encodeSumETRExpr e₂)
  | .leExpr e₁ e₂ => 1 :: (encodeSumETRExpr e₁ ++ encodeSumETRExpr e₂)
  | .neg φ => 2 :: encodeSumETRFormula φ
  | .conj φ ψ => 3 :: (encodeSumETRFormula φ ++ encodeSumETRFormula ψ)
  | .disj φ ψ => 4 :: (encodeSumETRFormula φ ++ encodeSumETRFormula ψ)

/-- The `∃ℝ^Σ`-complete language `SumETR_SAT(R)`: satisfiability of a `SumETRFormula` over `R`. -/
def SumETRSatLang (R : RealClosedField) : List Nat → Prop :=
  fun code => ∃ φ : SumETRFormula, code = encodeSumETRFormula φ ∧
    ∃ rv : Nat → R.Carrier, evalSumETRFormula R rv φ

/-- Polynomial-time many-one reduction on the Word-RAM: a program producing, in polynomial time,
an output list `y` with `L₁ x ↔ L₂ y`. -/
def WordRAMPolyReduces (L₁ L₂ : List Nat → Prop) : Prop :=
  ∃ (red : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    ∀ x : List Nat,
      let stLen := runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) (0 :: x)
      stLen.halted = true ∧
      stLen.output ≤ c * (x.length + 1) ^ d ∧
      let y := (List.range stLen.output).map (fun i =>
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).output)
      (∀ i < stLen.output,
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).halted = true) ∧
      (L₁ x ↔ L₂ y)

/-- Quantified Boolean Formulas (QBF) — the canonical `PSPACE`-complete language. -/
inductive QBF : Type where
  | var : Nat → QBF
  | neg : QBF → QBF
  | conj : QBF → QBF → QBF
  | disj : QBF → QBF → QBF
  | ex : Nat → QBF → QBF
  | fa : Nat → QBF → QBF

/-- Evaluate a QBF under a Boolean environment. -/
def evalQBF (env : Nat → Bool) : QBF → Prop
  | .var i => env i = true
  | .neg φ => ¬ evalQBF env φ
  | .conj φ ψ => evalQBF env φ ∧ evalQBF env ψ
  | .disj φ ψ => evalQBF env φ ∨ evalQBF env ψ
  | .ex i φ => ∃ b : Bool, evalQBF (fun k => if k = i then b else env k) φ
  | .fa i φ => ∀ b : Bool, evalQBF (fun k => if k = i then b else env k) φ

/-- Canonical prefix-free encoding of a QBF as `List Nat`. -/
def encodeQBF : QBF → List Nat
  | .var i => [0, i]
  | .neg φ => 1 :: encodeQBF φ
  | .conj φ ψ => 2 :: (encodeQBF φ ++ encodeQBF ψ)
  | .disj φ ψ => 3 :: (encodeQBF φ ++ encodeQBF ψ)
  | .ex i φ => 4 :: i :: encodeQBF φ
  | .fa i φ => 5 :: i :: encodeQBF φ

/-- The true-QBF language `TQBF` (closed QBFs that evaluate to true). -/
def TQBF_Lang : List Nat → Prop :=
  fun code => ∃ φ : QBF, code = encodeQBF φ ∧ evalQBF (fun _ => false) φ

/-- **Open problem (Bläser, Dörfler, Liśkiewicz & van der Zander, arXiv:2405.04697, May 2024;
ISAAC 2024).** Is the containment `∃ℝ^Σ ⊆ PSPACE` strict — equivalently, does `TQBF` fail to
polynomial-time many-one reduce to `SumETR_SAT(R)` over every real closed field `R`? -/
def Goal : Prop :=
  ∀ R : RealClosedField, ¬ WordRAMPolyReduces TQBF_Lang (SumETRSatLang R)

end Boundless.Problems.Curated.SumEtrStrictlyInPspace
