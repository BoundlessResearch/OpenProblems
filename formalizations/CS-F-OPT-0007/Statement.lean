import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-OPT-0007 — Can the P-matrix linear complementarity problem be solved in polynomial time?

For a rational P-matrix $M \in \mathbb{Q}^{n \times n}$ (every nonempty principal minor
$\det(M_{S, S}) > 0$) and $q \in \mathbb{Q}^n$, the linear complementarity problem
$w = M z + q$, $z \ge 0$, $w \ge 0$, $w^{\mathsf{T}} z = 0$ admits a unique rational
solution $z \in \mathbb{Q}^n$. Is there a deterministic polynomial-time algorithm that
computes $z$ given $(M, q)$ in binary?

## References
- Michaela Borzechowski, John Fearnley, Spencer Gordon, Rahul Savani, Patrick Schnider,
  and Simon Weber,
  *Two Choices are Enough for P-LCPs, USOs, and Colorful Tangents*,
  arXiv:2402.07683 (ICALP 2024).
- Marianna E.-Nagy and László A. Végh,
  *Handicap reduction for linear complementarity problems*,
  arXiv:2605.10701 (2026).
-/

namespace Boundless.Curated.CS_F_OPT_0007

/-- A matrix `M : Matrix (Fin n) (Fin n) ℚ` is a P-matrix if every nonempty principal
minor $\det(M_{S, S})$ is strictly positive. -/
def isPMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty →
    0 < (M.submatrix (fun i : S => i.val) (fun j : S => j.val)).det

/-- Exact linear complementarity solution predicate: $z \ge 0$, $w = M z + q \ge 0$, and
$z_i w_i = 0$ for all $i \in \mathrm{Fin}\,n$ (equivalent to $w^{\mathsf{T}} z = 0$ under
nonnegativity). -/
def isLCPSolution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q z : Fin n → ℚ) : Prop :=
  (∀ i : Fin n, 0 ≤ z i) ∧
  (∀ i : Fin n, 0 ≤ M.mulVec z i + q i) ∧
  (∀ i : Fin n, z i * (M.mulVec z i + q i) = 0)

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Signed binary encoding of an integer using `4` for the minus sign. -/
def encodeIntBin (z : ℤ) : List ℕ :=
  if z < 0 then 4 :: encodeNatBin z.natAbs else encodeNatBin z.natAbs

/-- Canonical injective binary encoding of a rational number `r : ℚ` from its reduced
numerator `r.num` and positive denominator `r.den`, separated by `6`. -/
def encodeRatBin (r : ℚ) : List ℕ :=
  encodeIntBin r.num ++ [6] ++ encodeNatBin r.den

/-- Binary encoding of a rational vector `v : Fin n → ℚ` using `3` between entries. -/
def encodeRatVec (n : ℕ) (v : Fin n → ℚ) : List ℕ :=
  (List.finRange n).flatMap fun i => encodeRatBin (v i) ++ [3]

/-- Binary encoding of an $n \times n$ rational matrix `M` using `3` between entries. -/
def encodeRatMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : List ℕ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      encodeRatBin (M i j) ++ [3]

/-- Canonical binary encoding of a P-LCP instance `(n, M, q)` using `5` as section
separator (`0` is reserved for blank). -/
def encodePLCP (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) : List ℕ :=
  encodeNatBin n ++ [5] ++ encodeRatMatrix n M ++ [5] ++ encodeRatVec n q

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
where `0` is blank and `1..6` encode inputs and outputs. -/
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

/-- Check that tape `0` holds `target` at cells `0, ..., target.length - 1` followed by
blank `0` at cell `target.length`. -/
def tape0Matches (M : DetTM) (cfg : Config M) (target : List ℕ) : Bool :=
  (List.finRange target.length).all (fun i =>
    cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) == target[i.val]) &&
  (cfg.tapes ⟨0, M.hTapes⟩ (target.length : ℤ) == 0)

/--
Can the P-matrix linear complementarity problem (P-LCP) be solved in deterministic
polynomial time?
There exist a deterministic multitape Turing machine `M` and constants $C > 0, d \in \mathbb{N}$
such that, for every $n \ge 1$, every rational P-matrix $M_{\mathrm{mat}} \in \mathbb{Q}^{n \times n}$,
and every $q \in \mathbb{Q}^n$, `M` halts within $C \cdot (|\mathrm{inp}| + 1)^d$ steps on
`encodePLCP n M_mat q` and outputs the canonical binary encoding `encodeRatVec n z`
(followed by blank `0`) of the unique rational LCP solution `z : Fin n → ℚ`.
-/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ), 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (M_mat : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ),
        isPMatrix M_mat →
        let inp := encodePLCP n M_mat q
        ∃ t ≤ C * (inp.length + 1) ^ d,
          let cfg := M.run inp t
          M.isHalt cfg.state = true ∧
          ∃ z : Fin n → ℚ,
            isLCPSolution M_mat q z ∧
            tape0Matches M cfg (encodeRatVec n z) = true

end Boundless.Curated.CS_F_OPT_0007
