import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-ALGC-0002 — Edmonds' problem: is symbolic determinant identity testing in deterministic polynomial time?

Given $A_1, \dots, A_s \in \mathbb{Q}^{n \times n}$ encoded in binary, is there a
deterministic algorithm running in time polynomial in the binary input length that decides
whether $\det(x_1 A_1 + \dots + x_s A_s)$ is the zero polynomial in commuting variables
$x_1, \dots, x_s$?

## References
- J. Edmonds, *Systems of distinct representatives and linear algebra*,
  Journal of Research of the National Bureau of Standards Section B 71B (1967), 241–245.
- Gábor Ivanyos, Marek Karpinski, Youming Qiao, and Miklos Santha,
  *Generalized Wong sequences and their applications to Edmonds' problems*,
  arXiv:1307.6429 (2013).
- Calin Chindris and Daniel Kline,
  *Edmonds' problem and the membership problem for orbit semigroups of quiver representations*,
  arXiv:2008.13648 (2020).
-/

namespace Boundless.Curated.CS_F_ALGC_0002

/-- The linear symbolic matrix pencil $x_1 A_1 + \dots + x_s A_s$ over the commutative
polynomial ring $\mathbb{Q}[x_1, \dots, x_s]$. -/
noncomputable def symbolicPencil (n s : ℕ) (A : Fin s → Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) ℚ) :=
  fun i j => ∑ k : Fin s, MvPolynomial.X k * MvPolynomial.C (A k i j)

/-- Exact symbolic determinant identity predicate: $\det(x_1 A_1 + \dots + x_s A_s) = 0$
in $\mathbb{Q}[x_1, \dots, x_s]$. -/
def isSymbolicDetZero (n s : ℕ) (A : Fin s → Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (symbolicPencil n s A).det = 0

/-- Binary encoding of a natural number using tape symbols `1` (bit 0) and `2` (bit 1),
with LSB-first bit order and `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Binary encoding of an integer using `4` as the minus-sign symbol. -/
def encodeIntBin (z : ℤ) : List ℕ :=
  if z < 0 then 4 :: encodeNatBin z.natAbs else encodeNatBin z.natAbs

/-- Binary encoding of a rational number `q = num / den` in lowest terms using `5` as `/`. -/
def encodeRatBin (q : ℚ) : List ℕ :=
  encodeIntBin q.num ++ [5] ++ encodeNatBin q.den

/-- Delimited binary encoding of a matrix $M \in \mathbb{Q}^{n \times n}$ using `3` between
entries. -/
def encodeMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : List ℕ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      encodeRatBin (M i j) ++ [3]

/-- Canonical binary encoding of an instance $(n, s, A_1, \dots, A_s)$ using `6` as the
block delimiter. The tape symbol `0` is reserved strictly for blank cells. -/
def encodeInstance (n s : ℕ) (A : Fin s → Matrix (Fin n) (Fin n) ℚ) : List ℕ :=
  encodeNatBin n ++ [6] ++ encodeNatBin s ++
    (List.finRange s).flatMap fun k => 6 :: encodeMatrix n (A k)

/-- Tape head movement direction on a multitape Turing machine. -/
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

/-- A deterministic multitape Turing machine with finite state space and tape alphabet
`{0, ..., alphabetSize - 1}`, where `0` is blank and symbols `1..6` encode inputs and
outputs. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 7 ≤ alphabetSize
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

/-- Initial configuration with `input` written on tape `0` at positions `0, ..., len - 1`,
all other cells blank (`0`), and all heads at position `0`. -/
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

/-- Single deterministic step of `M` (idempotent once a halting state is reached). -/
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

/-- Run `M` for `steps` steps from the initial configuration on `input`. -/
def DetTM.run (M : DetTM) (input : List ℕ) : ℕ → Config M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/--
Edmonds' problem (symbolic determinant identity testing, SDIT):
Is there a deterministic multitape Turing machine `M` and polynomial time bound
$C \cdot (|\mathrm{input}| + 1)^d$ such that, for every $n \ge 1$, $s \ge 1$, and
$A_1, \dots, A_s \in \mathbb{Q}^{n \times n}$, `M` halts within $C \cdot (|\mathrm{input}| + 1)^d$
steps on the binary encoding of $(n, s, A_1, \dots, A_s)$ and writes `2` on cell `0` of
tape `0` if and only if $\det(x_1 A_1 + \dots + x_s A_s) = 0$ in $\mathbb{Q}[x_1, \dots, x_s]$?
-/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ), 0 < C ∧
    ∀ (n s : ℕ), 1 ≤ n → 1 ≤ s →
      ∀ (A : Fin s → Matrix (Fin n) (Fin n) ℚ),
        let inp := encodeInstance n s A
        ∃ t ≤ C * (inp.length + 1) ^ d,
          let cfg := M.run inp t
          M.isHalt cfg.state = true ∧
          (cfg.tapes ⟨0, M.hTapes⟩ 0 = 2 ↔ isSymbolicDetZero n s A)

end Boundless.Curated.CS_F_ALGC_0002
