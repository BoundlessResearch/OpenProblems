/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B163ai-AS1358): does the
`Õ(k^ω + n²κ)` running time for `(n, k, 0, κ)` linear systems extend to the Word-RAM model?

Source: Amsel et al., "Linear Systems and Eigenvalue Problems: Open Questions from a Simons
Workshop" (arXiv:2602.05394v3), Section 2.4, Problem 2.9: "does the Õ(k^ω + n²κ) running time
for (n,k,0,κ) systems extend to the Word-RAM model?" An `(n, k, l, κ)` matrix (Definition 2.4) has
singular values `σ₁ ≥ … ≥ σₙ > 0` with `k + l < n` and `σ_{k+1}/σ_{n−l} ≤ κ`. The `Õ(k^ω + n²κ)`
bound ([DS25], Dereziński et al.) is a randomized sketching algorithm in exact arithmetic that
solves such systems "to high precision". Report update (20 August 2026): Liu, Nguyen, Peng and Yang
("Faster Solvers for Sparse Systems with Large Spectral Outliers", 2026) obtain bit complexity
`n^{o(1)} Õ(k^{ω+η} + n²)` only for dense normal equations `BᵀBx = b` with explicit `B` and
`σ_{k+1}(B)/σₙ(B) = O(1)`; the general case (only `A` given, or non-constant `κ`) remains open.

What `Goal` states: for every `η > 0` there is one randomized word-RAM program and constants
`c_w ≥ 1`, `c`, `C` such that for every instance — `n ≥ 1`, `0 ≤ k < n`, an invertible integer matrix
`A` and integer vector `b` with entries of absolute value `< 2^L`, a precision `p ≥ 1`, and natural
numbers `1 ≤ κ̄ ≤ K̄` with `σ_{k+1}(A) ≤ κ̄ σₙ(A)` and `σ₁(A) ≤ K̄ σₙ(A)` — with probability at least
`2/3` over its random words the program halts within
`⌈C (k^{ω+η} + n² κ̄) Λ^c⌉` steps, `Λ = ⌊log₂ n⌋ + L + p + ⌊log₂ K̄⌋ + 2`, on `c_w Λ`-bit words and
outputs `x̂` with `‖x̂ − A⁻¹b‖₂ ≤ 2^{−p} ‖A⁻¹b‖₂`.

Modelling choices (the source fixes none of these; each follows the usual reading of `Õ` in
bit-complexity results for linear solvers):
* Word-RAM: the instruction set of the repo's shared word-RAM (as in
  `SubsetSumDeterministicNearLinear`: `w`-bit words, arithmetic mod `2^w`, indirect addressing,
  `+ − × ÷`, bitwise operations, shifts, conditional jumps) plus `rand d`, which loads the next
  uniformly random `w`-bit word (randomness is needed: [DS25] uses random sketches). Success
  probability is the fraction of random-word sequences of length = step budget on which the run
  halts with a correct output.
* Word size `Θ(Λ) = Θ(log n + log(entry size) + log(1/ε) + log κ(A))`, so every input entry and
  the target precision fit in `O(1)` words; the time bound allows a factor polylogarithmic in
  `n`, the entry size, `1/ε = 2^p` and the full condition number `K̄ ≥ σ₁/σₙ` (this is what `Õ`
  hides; `Λ^c` is such a factor).
* `ω` is the exponent of matrix multiplication, defined as the infimum of `τ` with
  `R(n) = O(n^τ)` for the bilinear rank `R(n)` of `n × n` real matrix multiplication; `Õ(k^ω)` is
  read as `O(k^{ω+η})` for every `η > 0`, the algorithm allowed to depend on `η`.
* Integer input (rational input reduces to it by scaling). Input words, as two's-complement
  `w`-bit words: `n, k, κ̄, K̄, p`, then `A` row by row, then `b`; `regs[0]` holds their number.
  Supplying `k`, `κ̄`, `K̄` makes `Goal` (an upper bound) no harder; any valid `κ̄`, `K̄` may be
  given, so taking them tight recovers the bound in terms of `κ` and `κ(A)`.
* Output: at halt, `mem[2i]` and `mem[2i+1]` are two's-complement words `m_i, e_i` and
  `x̂_i = m_i 2^{e_i}` (floating point with a one-word mantissa and exponent).
* Accuracy: relative forward error `2^{−p}` in the Euclidean norm ("high precision" in the
  source, with `log(1/ε)` inside `Õ`).
* Singular-value conditions without an explicit SVD, via Eckart–Young and the min–max
  characterisation: `σ_{k+1}(A) ≤ κ̄ σₙ(A)` iff some real `E` of rank `≤ k` has
  `‖(A − E)u‖ ‖v‖ ≤ κ̄ ‖u‖ ‖Av‖` for all `u, v`; `σ₁(A) ≤ K̄ σₙ(A)` iff `‖Au‖ ‖v‖ ≤ K̄ ‖u‖ ‖Av‖`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.OutlyingSolveWordRam

open Matrix

/-! ## Randomized word-RAM -/

/-- Word-RAM instructions on `w`-bit words; `rand d` loads the next random word. -/
inductive Instr where
  | loadConst (dst val : Nat)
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
  | rand (dst : Nat)
  | halt

/-- A program is a fixed finite list of instructions. -/
abbrev Prog := List Instr

/-- Machine state; `coin` counts the random words used so far. -/
structure State where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  coin : Nat
  halted : Bool

/-- Truncate to a `w`-bit word. -/
def maskWord (w x : Nat) : Nat := x % 2 ^ w

/-- Initial state: input words in `mem[0..]`, their number in `regs[0]`. -/
def init (w : Nat) (input : List Nat) : State :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w input.length else 0
    mem := fun a => maskWord w (input.getD a 0)
    coin := 0
    halted := false }

/-- Update one register. -/
def setReg (st : State) (d v : Nat) : State :=
  { st with pc := st.pc + 1, regs := fun r => if r = d then v else st.regs r }

/-- One step, reading random words from `coins` (a missing instruction halts). -/
def step (w : Nat) (prog : Prog) (coins : Nat → Nat) (st : State) : State :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true }
  | some ins =>
    match ins with
    | .loadConst d v => setReg st d (maskWord w v)
    | .mov d s => setReg st d (st.regs s)
    | .loadInd d a => setReg st d (st.mem (st.regs a))
    | .storeInd a s =>
        { st with pc := st.pc + 1, mem := fun m => if m = st.regs a then st.regs s else st.mem m }
    | .add d a b => setReg st d (maskWord w (st.regs a + st.regs b))
    | .sub d a b => setReg st d (maskWord w (st.regs a - st.regs b))
    | .mul d a b => setReg st d (maskWord w (st.regs a * st.regs b))
    | .div d a b => setReg st d (maskWord w (if st.regs b = 0 then 0 else st.regs a / st.regs b))
    | .bitAnd d a b => setReg st d (maskWord w (st.regs a &&& st.regs b))
    | .bitOr d a b => setReg st d (maskWord w (st.regs a ||| st.regs b))
    | .bitXor d a b => setReg st d (maskWord w (st.regs a ^^^ st.regs b))
    | .shl d a b => setReg st d (maskWord w (st.regs a <<< min w (st.regs b)))
    | .shr d a b => setReg st d (maskWord w (st.regs a >>> min w (st.regs b)))
    | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .rand d =>
        { setReg st d (maskWord w (coins st.coin)) with coin := st.coin + 1 }
    | .halt => { st with halted := true }

/-- Iterate `step`. -/
def runSteps (w : Nat) (prog : Prog) (coins : Nat → Nat) : Nat → State → State
  | 0, st => st
  | t + 1, st => runSteps w prog coins t (step w prog coins st)

/-- Two's-complement encoding of an integer in a `w`-bit word. -/
def encInt (w : Nat) (z : ℤ) : Nat := (z % (2 ^ w : ℤ)).toNat

/-- Two's-complement decoding of a `w`-bit word. -/
def decInt (w x : Nat) : ℤ := if x < 2 ^ (w - 1) then (x : ℤ) else (x : ℤ) - 2 ^ w

/-! ## Linear-algebra side -/

/-- Squared Euclidean norm. -/
def nsq {n : Nat} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Real version of an integer matrix. -/
def toReal {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  A.map (fun z => (z : ℝ))

/-- `σ_{k+1}(A) ≤ κ σₙ(A)` (Eckart–Young: some rank-`≤ k` `E` has `‖A − E‖₂ ≤ κ σₙ(A)`). -/
def BulkCondBound {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (k : Nat) (κ : ℝ) : Prop :=
  ∃ E : Matrix (Fin n) (Fin n) ℝ, E.rank ≤ k ∧
    ∀ u v : Fin n → ℝ, nsq ((A - E) *ᵥ u) * nsq v ≤ κ ^ 2 * nsq u * nsq (A *ᵥ v)

/-- `σ₁(A) ≤ K σₙ(A)`. -/
def FullCondBound {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop :=
  ∀ u v : Fin n → ℝ, nsq (A *ᵥ u) * nsq v ≤ K ^ 2 * nsq u * nsq (A *ᵥ v)

/-- Bilinear rank of `n × n` real matrix multiplication. -/
noncomputable def matMulRank (n : Nat) : Nat :=
  sInf {r : Nat | ∃ U V W : Fin r → Matrix (Fin n) (Fin n) ℝ,
    ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      X * Y = ∑ t, ((∑ i, ∑ j, U t i j * X i j) * (∑ i, ∑ j, V t i j * Y i j)) • W t}

/-- The matrix multiplication exponent `ω`. -/
noncomputable def omega : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, ∀ n : Nat, 1 ≤ n → (matMulRank n : ℝ) ≤ C * (n : ℝ) ^ τ}

/-! ## The problem -/

/-- Input words: `n, k, κ̄, K̄, p`, then `A` row by row, then `b`. -/
def inputWords (w n k κb Kb p : Nat) (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) :
    List Nat :=
  [n, k, κb, Kb, p] ++ (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => encInt w (A i j)))).flatten
    ++ List.ofFn (fun i : Fin n => encInt w (b i))

/-- Output vector read from memory: `x̂_i = m_i 2^{e_i}`. -/
noncomputable def outputVec (w n : Nat) (st : State) : Fin n → ℝ :=
  fun i => (decInt w (st.mem (2 * i.val)) : ℝ) * (2 : ℝ) ^ (decInt w (st.mem (2 * i.val + 1)))

/-- The run with random words `c` halts within `T` steps with relative error `≤ 2^{−p}`. -/
def GoodRun {n : Nat} (w T : Nat) (prog : Prog) (input : List Nat)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (p : Nat) (c : Fin T → Fin (2 ^ w)) : Prop :=
  let coins : Nat → Nat := fun t => if h : t < T then (c ⟨t, h⟩ : Nat) else 0
  let st := runSteps w prog coins T (init w input)
  st.halted = true ∧
    ∀ x : Fin n → ℝ, toReal A *ᵥ x = (fun i => (b i : ℝ)) →
      ((2 : ℝ) ^ p) ^ 2 * nsq (fun i => outputVec w n st i - x i) ≤ nsq x

open Classical in
/-- At least `2/3` of the random-word sequences give a good run. -/
def SucceedsWHP {n : Nat} (w T : Nat) (prog : Prog) (input : List Nat)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (p : Nat) : Prop :=
  3 * (Finset.univ.filter (fun c : Fin T → Fin (2 ^ w) => GoodRun w T prog input A b p c)).card
    ≥ 2 * (2 ^ w) ^ T

/-- Problem 2.9: an `Õ(k^ω + n²κ)` randomized word-RAM solver for `(n, k, 0, κ)` systems. -/
def Goal : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (prog : Prog) (cw c : Nat) (C : ℝ), 1 ≤ cw ∧
    ∀ (n k κb Kb L p : Nat) (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ),
      1 ≤ n → k < n → 1 ≤ L → 1 ≤ p → 1 ≤ κb → κb ≤ Kb →
      (∀ i j, |A i j| < 2 ^ L) → (∀ i, |b i| < 2 ^ L) → A.det ≠ 0 →
      BulkCondBound (toReal A) k κb → FullCondBound (toReal A) Kb →
      let Λ := Nat.log2 n + L + p + Nat.log2 Kb + 2
      let w := cw * Λ
      let T := Nat.ceil (C * ((k : ℝ) ^ (omega + η) + (n : ℝ) ^ 2 * κb) * (Λ : ℝ) ^ c)
      SucceedsWHP w T prog (inputWords w n k κb Kb p A b) A b p

end Boundless.Problems.Curated.OutlyingSolveWordRam
