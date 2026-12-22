import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CS-F-CPLX-0199 — Beyond the cubic barrier: does some explicit Boolean function need De Morgan formulas of size $n^{3+\varepsilon}$?

A De Morgan formula over $n$ Boolean variables is a formula built from variables using
negation $\neg$ and fan-in-2 conjunction $\wedge$ and disjunction $\vee$; its size is its
number of leaves. Is there an explicit (polynomial-time computable) sequence of Boolean
functions $f_n : \{0, 1\}^n \to \{0, 1\}$ and a constant $\varepsilon > 0$ such that every
De Morgan formula computing $f_n$ has leaf size at least $n^{3 + \varepsilon}$ for all
sufficiently large $n$?

## References
- Johan Håstad,
  *The shrinkage exponent of de Morgan formulas is 2*,
  SIAM Journal on Computing 27(1), pp. 48–64 (1998).
- Yuval Filmus, Or Meir, and Avishay Tal,
  *Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$*,
  arXiv:2012.02210 (2020).
-/

namespace Boundless.Curated.CS_F_CPLX_0199

/-- A De Morgan formula over `n` Boolean variables (`Fin n`) with fan-in-2 `and`/`or`
gates and unary `neg`. -/
inductive DeMorganFormula (n : ℕ) where
  | var : Fin n → DeMorganFormula n
  | neg : DeMorganFormula n → DeMorganFormula n
  | and : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n
  | or : DeMorganFormula n → DeMorganFormula n → DeMorganFormula n

/-- Leaf size of a De Morgan formula (negations do not add leaves, matching pushing
negations to the leaves by De Morgan's laws). -/
def DeMorganFormula.leafSize {n : ℕ} : DeMorganFormula n → ℕ
  | .var _ => 1
  | .neg φ => φ.leafSize
  | .and φ ψ => φ.leafSize + ψ.leafSize
  | .or φ ψ => φ.leafSize + ψ.leafSize

/-- Boolean evaluation of a De Morgan formula on an assignment `x : Fin n → Bool`. -/
def DeMorganFormula.eval {n : ℕ} : DeMorganFormula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .neg φ, x => !(φ.eval x)
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

/-- Encode a Boolean input string `x : Fin n → Bool` using tape symbols `1` (`false`)
and `2` (`true`), with `0` reserved for blank. -/
def encodeBits (n : ℕ) (x : Fin n → Bool) : List ℕ :=
  (List.finRange n).map fun i => if x i then 2 else 1

/-- Tape head movement direction on a deterministic multitape Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape Turing machine with tape alphabet `{0, ..., alphabetSize - 1}`,
where `0` is blank and `1, 2` encode Boolean bits. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 3 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a deterministic multitape Turing machine. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` on tape `0` at cells `0, ..., input.length - 1` and
all other cells blank (`0`). -/
def DetTM.initConfig (M : DetTM) (input : List ℕ) : Config M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else 0
  heads := fun _ => 0

/-- Single deterministic step of `M` (idempotent once halted). -/
def DetTM.step (M : DetTM) (cfg : Config M) : Config M :=
  if M.isHalt cfg.state then
    cfg
  else
    let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
      let sym := cfg.tapes t (cfg.heads t)
      if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, actions) := M.transition cfg.state readSyms
    { state := nextState
      tapes := fun t pos =>
        if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
      heads := fun t => cfg.heads t + (actions t).2.delta }

/-- Run `M` on `input` for `t` steps. -/
def DetTM.run (M : DetTM) (input : List ℕ) : ℕ → Config M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/--
Beyond the cubic barrier for De Morgan formulas:
There exist a polynomial-time deterministic multitape Turing machine `M` (halting within
$C \cdot (n + 1)^d$ steps on every $n$-bit input `encodeBits n x`), a constant
$\varepsilon > 0$, and a threshold $N_0 \in \mathbb{N}$ such that, for every
$n \ge \max(N_0, 1)$, every De Morgan formula `φ : DeMorganFormula n` computing the same
Boolean function as `M` on `{0, 1}^n` has leaf size at least $n^{3 + \varepsilon}$.
-/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ) (ε : ℝ) (N₀ : ℕ),
    0 < C ∧ 0 < ε ∧
    (∀ (n : ℕ) (x : Fin n → Bool),
      ∃ t ≤ C * (n + 1) ^ d, M.isHalt (M.run (encodeBits n x) t).state = true) ∧
    (∀ n : ℕ, N₀ ≤ n → 1 ≤ n →
      ∀ φ : DeMorganFormula n,
        (∀ (x : Fin n → Bool) (t : ℕ),
          M.isHalt (M.run (encodeBits n x) t).state = true →
          ((M.run (encodeBits n x) t).tapes ⟨0, M.hTapes⟩ 0 = 2 ↔ φ.eval x = true)) →
        (n : ℝ) ^ (3 + ε) ≤ (φ.leafSize : ℝ))

end Boundless.Curated.CS_F_CPLX_0199
