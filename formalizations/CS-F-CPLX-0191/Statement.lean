import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# CS-F-CPLX-0191 — Is $\mathrm{P}_{\mathbb{R}} = \mathrm{NP}_{\mathbb{R}}$ in the Blum–Shub–Smale model of computation over the reals?

In the Blum–Shub–Smale (BSS) model over $\mathbb{R}$ (machines with finitely many real
constants performing $+, -, \times, \div$ and ordered comparisons $\ge 0$ at unit cost on
inputs in $\mathbb{R}^\infty$), Blum, Shub, and Smale (1989) proved that deciding
feasibility of a system of real polynomial equations of degree at most $4$ (`4-FEAS`) is
$\mathrm{NP}_{\mathbb{R}}$-complete. Hence $\mathrm{P}_{\mathbb{R}} = \mathrm{NP}_{\mathbb{R}}$
if and only if there exists a polynomial-time BSS machine deciding `4-FEAS`.

## References
- Lenore Blum, Mike Shub, and Steve Smale,
  *On a theory of computation and complexity over the real numbers: NP-completeness,
  recursive functions and universal machines*,
  Bulletin of the AMS 21(1), pp. 1–46 (1989).
- Joshua A. Grochow and Korben Rusek,
  *Report on "Mathematical Aspects of P vs. NP and its Variants."*,
  arXiv:1203.2888 (2012).
- Marcus Schaefer, Jean Cardinal, and Tillmann Miltzow,
  *The Existential Theory of the Reals as a Complexity Class: A Compendium*,
  arXiv:2407.18006 (2024).
-/

namespace Boundless.Curated.CS_F_CPLX_0191

/-- A real polynomial of total degree at most $4$ in $n$ variables, specified by its
coefficient tensors for degrees $0, 1, 2, 3, 4$. -/
structure Deg4Poly (n : ℕ) where
  c0 : ℝ
  c1 : Fin n → ℝ
  c2 : Fin n → Fin n → ℝ
  c3 : Fin n → Fin n → Fin n → ℝ
  c4 : Fin n → Fin n → Fin n → Fin n → ℝ

/-- Exact evaluation of a degree-$\le 4$ polynomial at `x : Fin n → ℝ`. -/
def Deg4Poly.eval {n : ℕ} (f : Deg4Poly n) (x : Fin n → ℝ) : ℝ :=
  f.c0
  + ∑ i : Fin n, f.c1 i * x i
  + ∑ i : Fin n, ∑ j : Fin n, f.c2 i j * x i * x j
  + ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f.c3 i j k * x i * x j * x k
  + ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      f.c4 i j k l * x i * x j * x k * x l

/-- Flatten the $1 + n + n^2 + n^3 + n^4$ real coefficients of `f : Deg4Poly n` into a
canonical list in $\mathbb{R}^\infty$. -/
def encodePoly4 (n : ℕ) (f : Deg4Poly n) : List ℝ :=
  [f.c0]
  ++ (List.finRange n).map f.c1
  ++ (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => f.c2 i j))
  ++ (List.finRange n).flatMap (fun i =>
      (List.finRange n).flatMap (fun j =>
        (List.finRange n).map (fun k => f.c3 i j k)))
  ++ (List.finRange n).flatMap (fun i =>
      (List.finRange n).flatMap (fun j =>
        (List.finRange n).flatMap (fun k =>
          (List.finRange n).map (fun l => f.c4 i j k l))))

/-- Canonical encoding in $\mathbb{R}^\infty$ of a system of `m` degree-$\le 4$
polynomials in `n` variables, prefixed by `(n : ℝ)` and `(m : ℝ)`. -/
def encodeSystem (n m : ℕ) (sys : Fin m → Deg4Poly n) : List ℝ :=
  [(n : ℝ), (m : ℝ)] ++ (List.finRange m).flatMap (fun r => encodePoly4 n (sys r))

/-- Instruction set of a Blum–Shub–Smale (BSS) machine over $\mathbb{R}^\infty$ with
finitely many states (`Fin numStates`) and finitely many real constants
(`Fin numConsts`). -/
inductive BSSInstr (numStates numConsts : ℕ) where
  | halt (accept : Bool)
  | loadConst (k : Fin numConsts) (next : Fin numStates)
  | add (next : Fin numStates)
  | sub (next : Fin numStates)
  | mul (next : Fin numStates)
  | div (next : Fin numStates)
  | branch (geZero ltZero : Fin numStates)
  | copyITo0 (next : Fin numStates)
  | copy0ToI (next : Fin numStates)
  | copyITo1 (next : Fin numStates)
  | copyIToJ (next : Fin numStates)
  | incI (next : Fin numStates)
  | decI (next : Fin numStates)
  | resetI (next : Fin numStates)
  | incJ (next : Fin numStates)
  | decJ (next : Fin numStates)
  | resetJ (next : Fin numStates)

/-- A Blum–Shub–Smale machine over $\mathbb{R}^\infty$ with finitely many states,
finitely many real machine constants, and unit-cost arithmetic/comparison/shift
instructions. -/
structure BSSMachine where
  numStates : ℕ
  hStates : 0 < numStates
  numConsts : ℕ
  consts : Fin numConsts → ℝ
  initState : Fin numStates
  instr : Fin numStates → BSSInstr numStates numConsts

/-- Runtime configuration of a BSS machine: current state, two-sided real register tape
`mem : ℤ → ℝ`, integer index registers `idxI, idxJ : ℤ`, and `aborted` flag (set on
division by zero). -/
structure BSSConfig (M : BSSMachine) where
  state : Fin M.numStates
  mem : ℤ → ℝ
  idxI : ℤ
  idxJ : ℤ
  aborted : Bool

/-- Whether state `s` is a halting state. -/
def BSSMachine.isHalt (M : BSSMachine) (s : Fin M.numStates) : Bool :=
  match M.instr s with
  | .halt _ => true
  | _ => false

/-- Whether state `s` is an accepting halting state. -/
def BSSMachine.isAccept (M : BSSMachine) (s : Fin M.numStates) : Bool :=
  match M.instr s with
  | .halt true => true
  | _ => false

/-- Initial configuration loading `input : List ℝ` into cells `0, ..., input.length - 1`
and `0` elsewhere, with `idxI = idxJ = 0`. -/
def BSSMachine.initConfig (M : BSSMachine) (input : List ℝ) : BSSConfig M where
  state := M.initState
  mem := fun pos =>
    if 0 ≤ pos then
      match input[pos.toNat]? with
      | some v => v
      | none => 0
    else 0
  idxI := 0
  idxJ := 0
  aborted := false

/-- Single unit-cost step of a BSS machine (idempotent once halted or aborted; dividing
by zero sets `aborted := true`). -/
noncomputable def BSSMachine.step (M : BSSMachine) (cfg : BSSConfig M) : BSSConfig M :=
  open Classical in
  if cfg.aborted then
    cfg
  else
    match M.instr cfg.state with
    | .halt _ => cfg
    | .loadConst k next =>
      { cfg with state := next, mem := fun p => if p = 0 then M.consts k else cfg.mem p }
    | .add next =>
      { cfg with
        state := next
        mem := fun p => if p = 0 then cfg.mem 0 + cfg.mem 1 else cfg.mem p }
    | .sub next =>
      { cfg with
        state := next
        mem := fun p => if p = 0 then cfg.mem 0 - cfg.mem 1 else cfg.mem p }
    | .mul next =>
      { cfg with
        state := next
        mem := fun p => if p = 0 then cfg.mem 0 * cfg.mem 1 else cfg.mem p }
    | .div next =>
      if cfg.mem 1 = 0 then
        { cfg with aborted := true }
      else
        { cfg with
          state := next
          mem := fun p => if p = 0 then cfg.mem 0 / cfg.mem 1 else cfg.mem p }
    | .branch geZero ltZero =>
      { cfg with state := if 0 ≤ cfg.mem 0 then geZero else ltZero }
    | .copyITo0 next =>
      { cfg with state := next, mem := fun p => if p = 0 then cfg.mem cfg.idxI else cfg.mem p }
    | .copy0ToI next =>
      { cfg with
        state := next
        mem := fun p => if p = cfg.idxI then cfg.mem 0 else cfg.mem p }
    | .copyITo1 next =>
      { cfg with state := next, mem := fun p => if p = 1 then cfg.mem cfg.idxI else cfg.mem p }
    | .copyIToJ next =>
      { cfg with
        state := next
        mem := fun p => if p = cfg.idxJ then cfg.mem cfg.idxI else cfg.mem p }
    | .incI next => { cfg with state := next, idxI := cfg.idxI + 1 }
    | .decI next => { cfg with state := next, idxI := cfg.idxI - 1 }
    | .resetI next => { cfg with state := next, idxI := 0 }
    | .incJ next => { cfg with state := next, idxJ := cfg.idxJ + 1 }
    | .decJ next => { cfg with state := next, idxJ := cfg.idxJ - 1 }
    | .resetJ next => { cfg with state := next, idxJ := 0 }

/-- Run `M` for `t` unit-cost steps on `input`. -/
noncomputable def BSSMachine.run (M : BSSMachine) (input : List ℝ) : ℕ → BSSConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/--
$\mathrm{P}_{\mathbb{R}} = \mathrm{NP}_{\mathbb{R}}$ in the Blum–Shub–Smale model over
$\mathbb{R}$, formalized via the $\mathrm{NP}_{\mathbb{R}}$-complete problem `4-FEAS`:
There exist a BSS machine `M` and constants $C > 0, d \in \mathbb{N}$ such that, for
every $n \ge 1$, $m \ge 1$, and every system `sys` of `m` real polynomials of degree at
most $4$ in `n` variables, `M` halts without division-by-zero abort within
$C \cdot (n + m)^d$ unit-cost steps on `encodeSystem n m sys`, accepting if and only if
there exists $x \in \mathbb{R}^n$ with $f_r(x) = 0$ for all $r \in \mathrm{Fin}\,m$.
-/
def OpenProblem : Prop :=
  ∃ (M : BSSMachine) (C d : ℕ), 0 < C ∧
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∀ sys : Fin m → Deg4Poly n,
        ∃ t ≤ C * (n + m) ^ d,
          let cfg := M.run (encodeSystem n m sys) t
          cfg.aborted = false ∧
          M.isHalt cfg.state = true ∧
          (M.isAccept cfg.state = true ↔
            ∃ x : Fin n → ℝ, ∀ r : Fin m, (sys r).eval x = 0)

end Boundless.Curated.CS_F_CPLX_0191
