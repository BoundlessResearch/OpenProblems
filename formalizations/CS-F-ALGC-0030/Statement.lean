import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-ALGC-0030: Is PosSLP in the Polynomial Hierarchy?

## Problem Statement
A division-free straight-line program (SLP) over the integers is a sequence
`a_0 = 1, a_1, ..., a_len` where each instruction `a_{i+1} = a_j op a_k` applies an
operation `op in {+, -, *}` to two earlier values `0 <= j, k <= i`. The decision problem
`PosSLP` asks whether the final computed integer `a_len` is strictly positive (`a_len > 0`).

Allender, Burgisser, Kjeldgaard-Pedersen, and Miltersen (SICOMP 2009) showed that
`PosSLP` captures polynomial-time numerical computation and lies in the counting hierarchy
`CH` (further refined to `BPP^PP cap P^{NP^PP}` by Meiburg, arXiv:2610.10514, October 2026).
Whether `PosSLP` lies in the polynomial hierarchy `PH = union_{k >= 0} Sigma_k^P` remains open.

## References
- Eric Allender, Peter Burgisser, Johan Kjeldgaard-Pedersen, and Peter Bro Miltersen,
  *On the Complexity of Numerical Analysis*,
  SIAM Journal on Computing 38(5), 1987-2006 (2009).
- Peter Burgisser and Gorav Jindal,
  *On the Hardness of PosSLP*,
  arXiv:2307.08008 (July 2023).
- Alex Meiburg,
  *Existential Theory of the Reals in the Counting Hierarchy*,
  arXiv:2610.10514 (October 2026).
-/

namespace Boundless.Curated.CS_F_ALGC_0030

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

/-! ### Division-Free Integer Straight-Line Programs (PosSLP) -/

/-- An arithmetic instruction referencing two earlier values in `Fin k`:
addition, subtraction, or multiplication. -/
inductive SLPOp (k : ℕ) where
  | add (a b : Fin k)
  | sub (a b : Fin k)
  | mul (a b : Fin k)

/-- Recursive evaluation of node `idx` in a division-free SLP starting from `a_0 = 1`. -/
def evalSLPNode (len : ℕ) (steps : (i : Fin len) → SLPOp (i.val + 1)) :
    (idx : Fin (len + 1)) → ℤ
  | ⟨0, _⟩ => 1
  | ⟨i + 1, hi⟩ =>
      let hi' : i < len := Nat.lt_of_succ_lt_succ hi
      match steps ⟨i, hi'⟩ with
      | SLPOp.add a b =>
          evalSLPNode len steps ⟨a.val, lt_trans a.isLt hi⟩ +
          evalSLPNode len steps ⟨b.val, lt_trans b.isLt hi⟩
      | SLPOp.sub a b =>
          evalSLPNode len steps ⟨a.val, lt_trans a.isLt hi⟩ -
          evalSLPNode len steps ⟨b.val, lt_trans b.isLt hi⟩
      | SLPOp.mul a b =>
          evalSLPNode len steps ⟨a.val, lt_trans a.isLt hi⟩ *
          evalSLPNode len steps ⟨b.val, lt_trans b.isLt hi⟩
termination_by idx => idx.val

/-- Output integer `a_len` computed by the SLP. -/
def evalSLP (len : ℕ) (steps : (i : Fin len) → SLPOp (i.val + 1)) : ℤ :=
  evalSLPNode len steps ⟨len, Nat.lt_succ_self len⟩

/-- The `PosSLP` predicate: the integer computed by the SLP is strictly positive. -/
def isPosSLP (len : ℕ) (steps : (i : Fin len) → SLPOp (i.val + 1)) : Prop :=
  0 < evalSLP len steps

/-- Canonical self-delimiting binary encoding of an SLP instruction. -/
def encodeSLPOp {k : ℕ} : SLPOp k → List Bool
  | SLPOp.add a b => [false, false] ++ encodeNat a.val ++ encodeNat b.val
  | SLPOp.sub a b => [false, true] ++ encodeNat a.val ++ encodeNat b.val
  | SLPOp.mul a b => [true, false] ++ encodeNat a.val ++ encodeNat b.val

/-- Canonical self-delimiting binary encoding of a division-free SLP. -/
def encodeSLP (len : ℕ) (steps : (i : Fin len) → SLPOp (i.val + 1)) : List Bool :=
  encodeNat len ++ (List.finRange len).flatMap fun i => encodeSLPOp (steps i)

/-- Self-delimiting encoding of a primary input bitstring together with a list of
witness bitstrings (for polynomial-hierarchy verifiers). -/
def encodeInputWithWitnesses (x : List Bool) (ws : List (List Bool)) : List Bool :=
  delimitBits x ++ encodeNat ws.length ++ ws.flatMap delimitBits

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, accepting halt state `1`, and rejecting halt state `2`
(requiring `3 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  three_le : 3 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.three_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (states `1` and `2` are absorbing halting states). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 ∨ cfg.state.val = 2 then cfg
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

/-- `M` halts in the accepting state `1` within `bound` steps on `input`. -/
def DetTM.acceptsWithin (M : DetTM) (input : List Bool) (bound : ℕ) : Prop :=
  (M.run input bound).state.val = 1

/-! ### Polynomial Hierarchy Quantifier Alternation -/

/-- `k` alternating polynomial-length bitstring quantifiers (each of length `m`),
starting with `∃` when `isExists = true` and `∀` when `isExists = false`, evaluating
predicate `P` on the accumulated list of `k` witness strings. -/
def altQuant (m : ℕ) : (k : ℕ) → (isExists : Bool) → (acc : List (List Bool)) →
    (List (List Bool) → Prop) → Prop
  | 0, _, acc, P => P acc
  | k + 1, true, acc, P =>
      ∃ w : List Bool, w.length = m ∧ altQuant m k false (acc ++ [w]) P
  | k + 1, false, acc, P =>
      ∀ w : List Bool, w.length = m → altQuant m k true (acc ++ [w]) P

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-ALGC-0030 (`PosSLP ∈ PH`)**:
Does `PosSLP` belong to the polynomial hierarchy `PH = ⋃_k Sigma_k^P`? That is, do there
exist a constant number of quantifier alternations `k`, polynomial witness-length and
time bounds `wC, wD, tC, tD`, and a deterministic polynomial-time verifier `M` such that
for every division-free integer SLP `(len, steps)` of encoded bit-length `N - 1`,
`0 < evalSLP len steps` holds if and only if the `k`-alternating `Sigma_k^P` predicate
checked by `M` within `tC * N ^ tD` steps holds on `encodeSLP len steps`? -/
def OpenProblem : Prop :=
  ∃ (k wC wD tC tD : ℕ) (M : DetTM),
    ∀ (len : ℕ) (steps : (i : Fin len) → SLPOp (i.val + 1)),
      let input := encodeSLP len steps
      let N := input.length + 1
      let m := wC * N ^ wD
      isPosSLP len steps ↔
        altQuant m k true [] fun ws =>
          M.acceptsWithin (encodeInputWithWitnesses input ws) (tC * N ^ tD)

end Boundless.Curated.CS_F_ALGC_0030
