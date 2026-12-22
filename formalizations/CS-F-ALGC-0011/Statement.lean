import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Open Problem CS-F-ALGC-0011: Explicit n x n x n Tensors of Rank at Least (3 + eps)n

## Problem Statement
Random `n x n x n` tensors over a field have tensor rank `Omega(n^2)`, whereas the best
known explicit constructions of `n x n x n` tensors achieve tensor rank `3n - O(log^2 n)`
(Alexeev, Forbes, and Tsimerman, 2011) and border rank `3n - O(n^{3/4})` (Lovitz, 2026).

Does there exist a fixed constant `eps > 0` and a deterministic algorithm running in time
polynomial in `n` that, for all sufficiently large `n`, outputs an `n x n x n` tensor over
`Q` of tensor rank at least `(3 + eps) * n`?

## References
- Boris Alexeev, Michael A. Forbes, and Jacob Tsimerman,
  *Tensor Rank: Some Lower and Upper Bounds*,
  Proceedings of the 26th IEEE Conference on Computational Complexity (CCC 2011), pp. 283-291.
- Zeev Dvir,
  *Tensor rank and dimension expanders*,
  arXiv:2511.02670 (November 2025, revised December 2025).
- Benjamin Lovitz,
  *Explicit tensors beyond the linear flattening barrier*,
  arXiv:2610.08504 (October 2026; achieves border rank `3n - 11 n^{3/4}`, leaving `(3 + eps)n` open).
-/

namespace Boundless.Curated.CS_F_ALGC_0011

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Self-delimiting binary encoding of a rational number `(num, den)` with sign bit. -/
def encodeRat (q : ℚ) : List Bool :=
  (q.num < 0) :: (encodeNat q.num.natAbs ++ encodeNat q.den)

/-- Canonical binary encoding of an `n × n × n` rational tensor `T`. -/
def encodeTensor (n : ℕ) (T : Fin n → Fin n → Fin n → ℚ) : List Bool :=
  let idx := List.finRange n
  encodeNat n ++
  idx.flatMap fun i => idx.flatMap fun j => idx.flatMap fun k => encodeRat (T i j k)

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, and halting state `1` (requiring `2 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  two_le : 2 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.two_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (halts once in state `1`). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 then cfg
  else
    let (q', sym', dir) := M.transition cfg.state (cfg.tape cfg.head)
    let tape' := fun i => if i = cfg.head then sym' else cfg.tape i
    let head' := match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    ⟨q', tape', head'⟩

/-- Configuration after `t` steps. -/
def DetTM.run (M : DetTM) (input : List Bool) : ℕ → TMConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Predicate stating that `M` halts on `input` within `bound` steps and leaves
the exact bitstring `out` on cells `0, ..., out.length - 1` followed by a blank cell. -/
def DetTM.haltsWithOutputWithin (M : DetTM) (input : List Bool) (bound : ℕ)
    (out : List Bool) : Prop :=
  let cfg := M.run input bound
  cfg.state.val = 1 ∧
  (∀ (i : ℕ) (h : i < out.length),
    cfg.tape (i : ℤ) = if out[i]'h then 2 else 1) ∧
  cfg.tape (out.length : ℤ) = 0

/-! ### Tensor Rank over ℚ -/

/-- `T` has tensor rank at most `r` over `ℚ` if it can be written as a sum of `r`
rank-one tensors `u_l ⊗ v_l ⊗ w_l` with vectors over `ℚ`. -/
def hasRankAtMost (n r : ℕ) (T : Fin n → Fin n → Fin n → ℚ) : Prop :=
  ∃ (u v w : Fin r → Fin n → ℚ),
    ∀ i j k : Fin n, T i j k = ∑ l : Fin r, u l i * v l j * w l k

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-ALGC-0011**:
Does there exist a constant `ε > 0`, a threshold `N₀ ≥ 1`, and a deterministic algorithm
`M` running in time polynomial in `n` (`tC * n ^ tD` steps) that, for every `n ≥ N₀`,
outputs an `n × n × n` tensor `T` over `ℚ` whose tensor rank over `ℚ` is at least
`(3 + ε) * n`? -/
def OpenProblem : Prop :=
  ∃ (ε : ℝ) (M : DetTM) (tC tD N₀ : ℕ),
    0 < ε ∧
    1 ≤ N₀ ∧
    ∀ (n : ℕ), N₀ ≤ n →
      ∃ (T : Fin n → Fin n → Fin n → ℚ),
        M.haltsWithOutputWithin (encodeNat n) (tC * n ^ tD) (encodeTensor n T) ∧
        ∀ (r : ℕ), hasRankAtMost n r T → (3 + ε) * (n : ℝ) ≤ (r : ℝ)

end Boundless.Curated.CS_F_ALGC_0011
