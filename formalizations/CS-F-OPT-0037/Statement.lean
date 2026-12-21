import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Open Problem CS-F-OPT-0037:
Pigeonhole Equal Sums: can two distinct subsets with equal sums be found in
polynomial time when the total is below 2^n - 1?

Primary sources:
- Christos H. Papadimitriou,
  "On the complexity of the parity argument and other inefficient proofs of
  existence", Journal of Computer and System Sciences 48 (1994), 498-532.
- Ce Jin and Hongxun Wu,
  "A Faster Algorithm for Pigeonhole Equal Sums", arXiv:2403.19117 (2024).
- Deepak Bhati, Pranjal Dutta, Antoine Joux, Mahesh Sreekumar Rajasree, and
  Karol Wegrzycki,
  "Pigeonhole Equal Subset Sum: Subexponential Algorithm, Tight Lower Bounds,
  and Average-Case Analysis", arXiv:2610.31056 (2026).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_OPT_0037

/-- Single-step head movement on a Turing machine tape. -/
inductive TapeMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset for a single tape-head movement. -/
def moveDelta : TapeMove → ℤ
  | TapeMove.left => -1
  | TapeMove.stay => 0
  | TapeMove.right => 1

/-- Standard LSB-first binary encoding of a natural number into tape symbols
`1` (bit 0) and `2` (bit 1). -/
def encodeNatSymsAux : ℕ → ℕ → List (Fin 4)
  | 0, _ => []
  | fuel + 1, n =>
    if n < 2 then [if n == 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩]
    else (if n % 2 == 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩) ::
      encodeNatSymsAux fuel (n / 2)

/-- Binary tape-symbol encoding of `n : ℕ`. -/
def encodeNatSyms (n : ℕ) : List (Fin 4) :=
  encodeNatSymsAux (n + 1) n

/-- Delimited binary encoding of a tuple `a : Fin n → ℕ` using symbol `3` as
separator between consecutive integers, so input length is
`Θ(n + ∑ log₂(a_i + 2))`. -/
def encodeInstance (n : ℕ) (a : Fin n → ℕ) : List (Fin 4) :=
  (List.finRange n).flatMap fun i => encodeNatSyms (a i) ++ [⟨3, by decide⟩]

/-- A deterministic multitape Turing machine over a finite alphabet containing
blank (`0`), bit `0` (`1`), bit `1` (`2`), separator (`3`), and optional work
symbols. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlphabet : 4 ≤ alphabetSize
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates →
    (Fin numTapes → Fin alphabetSize) →
    Fin numStates × (Fin numTapes → Fin alphabetSize × TapeMove)

/-- Instantaneous configuration of `M : DetTM`. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → Fin M.alphabetSize
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` written on tape `0` starting at cell `0`,
all other cells blank (`0`), all heads at `0`, and control in state `0`. -/
def initConfig (M : DetTM) (input : List (Fin 4)) : Config M where
  state := ⟨0, M.hStates⟩
  tapes := fun i pos =>
    if i.val = 0 then
      match pos with
      | Int.ofNat k =>
        match input[k]? with
        | some s => ⟨s.val, Nat.lt_of_lt_of_le s.isLt M.hAlphabet⟩
        | none => ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
      | Int.negSucc _ => ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
    else ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
  heads := fun _ => 0

/-- Single deterministic transition step (halted configurations remain fixed). -/
def stepConfig (M : DetTM) (c : Config M) : Config M :=
  if M.isHalt c.state then c
  else
    let read : Fin M.numTapes → Fin M.alphabetSize := fun i => c.tapes i (c.heads i)
    let res := M.transition c.state read
    let nextState := res.1
    let actions := res.2
    let nextTapes : Fin M.numTapes → ℤ → Fin M.alphabetSize := fun i pos =>
      if pos = c.heads i then (actions i).1 else c.tapes i pos
    let nextHeads : Fin M.numTapes → ℤ := fun i =>
      c.heads i + moveDelta (actions i).2
    ⟨nextState, nextTapes, nextHeads⟩

/-- Configuration of `M` on `input` after `t` steps. -/
def runTM (M : DetTM) (input : List (Fin 4)) : ℕ → Config M
  | 0 => initConfig M input
  | t + 1 => stepConfig M (runTM M input t)

/-- Value of cell `pos` on tape `0` in configuration `c`. -/
def readCell0 (M : DetTM) (c : Config M) (pos : ℕ) : ℕ :=
  (c.tapes ⟨0, M.hTapes⟩ (Int.ofNat pos)).val

/-- Open Problem CS-F-OPT-0037 (Pigeonhole Equal Sums):
Is there a deterministic multitape Turing machine `M` running in time polynomial
in the binary input length that, given any `n ≥ 1` positive integers
`a₁, …, aₙ` satisfying `(∑ i, a i) + 1 < 2 ^ n` (equivalently `∑ a_i < 2^n - 1`),
outputs two distinct subsets `I ≠ J` of `Fin n` (encoded as `2n` bits on tape `0`)
with equal sums `∑_{i ∈ I} a_i = ∑_{j ∈ J} a_j`? -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ),
    ∀ (n : ℕ) (a : Fin n → ℕ),
      1 ≤ n →
      (∀ i : Fin n, 0 < a i) →
      (∑ i : Fin n, a i) + 1 < 2 ^ n →
      let input := encodeInstance n a
      let T := C * (input.length + 1) ^ d
      let finalCfg := runTM M input T
      let I : Fin n → Bool := fun i => readCell0 M finalCfg i.val == 2
      let J : Fin n → Bool := fun i => readCell0 M finalCfg (n + i.val) == 2
      M.isHalt finalCfg.state = true ∧
      I ≠ J ∧
      (∑ i : Fin n, if I i then a i else 0) =
      (∑ i : Fin n, if J i then a i else 0)

end Boundless.Curated.CS_F_OPT_0037
