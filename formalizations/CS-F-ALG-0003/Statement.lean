import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CS-F-ALG-0003 — Can the traveling salesman problem be solved in $O(1.9999^n)$ time?

Is there a constant $\varepsilon > 0$ and an algorithm (deterministic or bounded-error
randomized) that, given $n \ge 3$ cities with integer pairwise distances encoded in binary,
computes the weight of a shortest Hamiltonian cycle in time $O((2 - \varepsilon)^n)$ up to
factors polynomial in $n$ and the binary input length?

## References
- Mihail Stoian, *TSP Escapes the $O(2^n n^2)$ Curse*,
  arXiv:2405.03018 (2024).
- Justin Dallant and László Kozma,
  *Improved space-time tradeoff for TSP via extremal set systems*,
  arXiv:2604.05645 (2026).
- Afrouz Jabal Ameli, Jesper Nederlof, and Shengzhe Wang,
  *Improved Space-Time Tradeoffs for Permutation Problems via Extremal Combinatorics*,
  arXiv:2604.05661 (2026).
- Alexandr Andoni, Justin Dallant, László Kozma, and Hantao Yu,
  *Optimal chain density, entropy, and space-time tradeoffs for the TSP*,
  arXiv:2607.11311 (2026).
-/

namespace Boundless.Curated.CS_F_ALG_0003

/-- Total weight of the Hamiltonian cycle $\pi(0) \to \pi(1) \to \dots \to \pi(n-1) \to \pi(0)$
induced by a permutation $\pi$ of `Fin n` (for $n \ge 3$). -/
def tourWeight (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, w (π i) (π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- Predicate asserting that `opt` is the exact minimum Hamiltonian cycle weight on `(n, w)`. -/
def isMinTourWeight (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ) (opt : ℤ) : Prop :=
  (∃ π : Equiv.Perm (Fin n), tourWeight n hn w π = opt) ∧
  (∀ π : Equiv.Perm (Fin n), opt ≤ tourWeight n hn w π)

/-- Binary encoding of a natural number using tape symbols `1` (bit 0) and `2` (bit 1). -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Signed binary encoding of an integer using `4` for the minus sign. -/
def encodeIntBin (z : ℤ) : List ℕ :=
  if z < 0 then 4 :: encodeNatBin z.natAbs else encodeNatBin z.natAbs

/-- Canonical binary encoding of a TSP instance `(n, w)` using `3` between weights and
`5` after `n` (`0` is reserved for blank). -/
def encodeTSPInstance (n : ℕ) (w : Fin n → Fin n → ℤ) : List ℕ :=
  encodeNatBin n ++ [5] ++
    (List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j =>
        encodeIntBin (w i j) ++ [3]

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

/-- A randomized multitape Turing machine with `numTapes ≥ 2`: tape `0` holds input and
output, tape `1` holds the uniform random bits, and remaining tapes are work tapes.
Deterministic machines are the special case ignoring tape `1`. -/
structure RandTM where
  numTapes : ℕ
  hTapes : 2 ≤ numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a randomized multitape Turing machine. -/
structure RandConfig (M : RandTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` on tape `0` and random bit string `r : Fin R → Bool`
on tape `1` (`1` for `false`, `2` for `true`), all other cells blank (`0`). -/
def RandTM.initConfig (M : RandTM) (input : List ℕ) {R : ℕ} (r : Fin R → Bool) :
    RandConfig M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else if t.val = 1 then
      if 0 ≤ pos then
        if h : pos.toNat < R then
          if r ⟨pos.toNat, h⟩ then 2 else 1
        else 0
      else 0
    else 0
  heads := fun _ => 0

/-- Single deterministic transition step of `M` (idempotent once halted). -/
def RandTM.step (M : RandTM) (cfg : RandConfig M) : RandConfig M :=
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

/-- Run `M` for `t` steps on `(input, r)`. -/
def RandTM.run (M : RandTM) (input : List ℕ) {R : ℕ} (r : Fin R → Bool) :
    ℕ → RandConfig M
  | 0 => M.initConfig input r
  | t + 1 => M.step (M.run input r t)

/-- Decidable check that tape `0` holds `target` at cells `0, ..., target.length - 1`
followed by blank `0` at cell `target.length`. -/
def tape0Matches (M : RandTM) (cfg : RandConfig M) (target : List ℕ) : Bool :=
  (List.finRange target.length).all (fun i =>
    cfg.tapes ⟨0, by have := M.hTapes; omega⟩ (i.val : ℤ) == target[i.val]) &&
  (cfg.tapes ⟨0, by have := M.hTapes; omega⟩ (target.length : ℤ) == 0)

/--
Faster-than-$2^n$ Traveling Salesman Problem:
Is there a constant $\varepsilon \in (0, 1)$ and a bounded-error randomized multitape
Turing machine `M` (including deterministic machines as a special case) with polynomial
overhead constants $C > 0, d \in \mathbb{N}$ such that, for every $n \ge 3$ and every
integer pairwise distance matrix $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{Z}$,
there is a step bound $T \le C \cdot (|\mathrm{inp}| + 1)^d \cdot (2 - \varepsilon)^n$
within which `M` halts and outputs `encodeIntBin opt` (the exact minimum Hamiltonian cycle
weight, followed by blank `0`) on tape `0` with probability at least $2/3$ over uniform
random bit strings `r : Fin T → Bool`?
-/
def OpenProblem : Prop :=
  ∃ (ε : ℝ) (M : RandTM) (C d : ℕ),
    0 < ε ∧ ε < 1 ∧ 0 < C ∧
    ∀ (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ),
      let inp := encodeTSPInstance n w
      ∃ (opt : ℤ) (T : ℕ),
        isMinTourWeight n hn w opt ∧
        (T : ℝ) ≤ (C : ℝ) * ((inp.length + 1 : ℕ) : ℝ) ^ d * (2 - ε) ^ n ∧
        2 * 2 ^ T ≤ 3 * (Finset.univ.filter fun r : Fin T → Bool =>
          let cfg := M.run inp r T
          M.isHalt cfg.state && tape0Matches M cfg (encodeIntBin opt)).card

end Boundless.Curated.CS_F_ALG_0003
