import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CS-F-ALG-0003 — Can the traveling salesman problem be solved in $O(1.9999^n)$ time?

Is there a constant $\varepsilon \in (0, 1)$ and an algorithm (deterministic or
bounded-error randomized, in a random-access model equivalent to log-cost word-RAM up to
$\mathrm{poly}(|\mathrm{input}|)$ factors) that, given $n \ge 3$ cities with integer
pairwise distances encoded in binary, computes the weight of a shortest Hamiltonian cycle
in time $O^*((2 - \varepsilon)^n)$?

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

/-- Total weight of the directed Hamiltonian cycle
$\pi(0) \to \pi(1) \to \dots \to \pi(n-1) \to \pi(0)$ induced by a permutation $\pi$ of
`Fin n` (for $n \ge 3$). -/
def tourWeight (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, w (π i) (π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- Predicate asserting that `opt` is the exact minimum Hamiltonian cycle weight on `(n, w)`. -/
def isMinTourWeight (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ) (opt : ℤ) : Prop :=
  (∃ π : Equiv.Perm (Fin n), tourWeight n hn w π = opt) ∧
  (∀ π : Equiv.Perm (Fin n), opt ≤ tourWeight n hn w π)

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1). -/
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

/-- Decode a little-endian binary address written with `1` (bit 0) and `2` (bit 1). -/
def decodeAddr : List ℕ → ℕ
  | [] => 0
  | 2 :: rest => 1 + 2 * decodeAddr rest
  | _ :: rest => 2 * decodeAddr rest

/-- Read the contiguous non-blank prefix of a tape starting at index `i` with fuel bound
`fuel`. -/
def readNonBlankPrefix (tape : ℤ → ℕ) : ℕ → ℤ → List ℕ
  | 0, _ => []
  | fuel + 1, i =>
    let sym := tape i
    if sym = 0 then [] else sym :: readNonBlankPrefix tape fuel (i + 1)

/-- Tape head movement direction on a random-access multitape Turing machine. -/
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

/-- A randomized random-access multitape Turing machine (`RandRATM`).
Tape `0` holds input/output, tape `1` is the read-only sequential random-bit tape (never
indexed by random access), tape `2` is the dedicated binary address/index tape for
random-access memory `ram : ℕ → ℕ` (charging `O(log addr)` steps per address, equivalent
to a log-cost word-RAM up to `poly(|inp|)` factors without unbounded unit-cost
multiplication), and tapes `≥ 3` are sequential work tapes. -/
structure RandRATM where
  numTapes : ℕ
  hTapes : 3 ≤ numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  ramOp : Fin numStates → Option Bool
  ramNext : Fin numStates → Fin numStates
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a `RandRATM`, including random-access memory `ram : ℕ → ℕ`
and elapsed step count `steps`. -/
structure RandRAConfig (M : RandRATM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ
  ram : ℕ → ℕ
  steps : ℕ

/-- Initial configuration with `input` on tape `0`, uniform random bits `r : Fin R → Bool`
on tape `1`, empty address/work tapes, and all-blank random-access memory `ram`. -/
def RandRATM.initConfig (M : RandRATM) (input : List ℕ) {R : ℕ} (r : Fin R → Bool) :
    RandRAConfig M where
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
  ram := fun _ => 0
  steps := 0

/-- Single transition step of `M` (idempotent once halted; tape `1` is read-only). -/
def RandRATM.step (M : RandRATM) (cfg : RandRAConfig M) : RandRAConfig M :=
  if M.isHalt cfg.state then
    cfg
  else
    let addrTape : Fin M.numTapes := ⟨2, by have := M.hTapes; omega⟩
    match M.ramOp cfg.state with
    | some false =>
      let addr := decodeAddr (readNonBlankPrefix (cfg.tapes addrTape) cfg.steps 0)
      let val := cfg.ram addr
      { state := M.ramNext cfg.state
        tapes := fun t pos =>
          if t.val = 2 then (if pos = 0 then val else 0) else cfg.tapes t pos
        heads := fun t => if t.val = 2 then 0 else cfg.heads t
        ram := cfg.ram
        steps := cfg.steps + 1 }
    | some true =>
      let sym := cfg.tapes addrTape 0
      let safeSym := if sym < M.alphabetSize then sym else 0
      let addr := decodeAddr (readNonBlankPrefix (cfg.tapes addrTape) cfg.steps 1)
      { state := M.ramNext cfg.state
        tapes := fun t pos => if t.val = 2 then 0 else cfg.tapes t pos
        heads := fun t => if t.val = 2 then 0 else cfg.heads t
        ram := fun a => if a = addr then safeSym else cfg.ram a
        steps := cfg.steps + 1 }
    | none =>
      let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
        let sym := cfg.tapes t (cfg.heads t)
        if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
      let (nextState, actions) := M.transition cfg.state readSyms
      { state := nextState
        tapes := fun t pos =>
          if t.val = 1 then cfg.tapes t pos
          else if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
        heads := fun t => cfg.heads t + (actions t).2.delta
        ram := cfg.ram
        steps := cfg.steps + 1 }

/-- Run `M` for `t` steps on `(input, r)`. -/
def RandRATM.run (M : RandRATM) (input : List ℕ) {R : ℕ} (r : Fin R → Bool) :
    ℕ → RandRAConfig M
  | 0 => M.initConfig input r
  | t + 1 => M.step (M.run input r t)

/-- Decidable check that tape `0` holds `target` at cells `0, ..., target.length - 1`
followed by blank `0` at cell `target.length`. -/
def tape0Matches (M : RandRATM) (cfg : RandRAConfig M) (target : List ℕ) : Bool :=
  (List.finRange target.length).all (fun i =>
    cfg.tapes ⟨0, by have := M.hTapes; omega⟩ (i.val : ℤ) == target[i.val]) &&
  (cfg.tapes ⟨0, by have := M.hTapes; omega⟩ (target.length : ℤ) == 0)

/--
Faster-than-$2^n$ Traveling Salesman Problem:
Is there a constant $\varepsilon \in (0, 1)$ and a bounded-error randomized random-access
multitape Turing machine `M` (subsuming deterministic machines) with polynomial overhead
constants $C > 0, d \in \mathbb{N}$ such that, for every $n \ge 3$ and every integer
distance matrix $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{Z}$, with fixed
step and random-bit budget $B = \lfloor C \cdot (|\mathrm{inp}| + 1)^d \cdot (2 - \varepsilon)^n \rfloor$,
`M` halts within `B` steps and outputs `encodeIntBin opt` (the exact minimum Hamiltonian
cycle weight, followed by blank `0`) on tape `0` with probability at least $2/3$ over
uniform random bit strings `r : Fin B → Bool`?
-/
def OpenProblem : Prop :=
  ∃ (ε : ℝ) (M : RandRATM) (C d : ℕ),
    0 < ε ∧ ε < 1 ∧ 0 < C ∧
    ∀ (n : ℕ) (hn : 3 ≤ n) (w : Fin n → Fin n → ℤ),
      let inp := encodeTSPInstance n w
      let B : ℕ := Nat.floor ((C : ℝ) * ((inp.length + 1 : ℕ) : ℝ) ^ d * (2 - ε) ^ n)
      ∃ opt : ℤ,
        isMinTourWeight n hn w opt ∧
        2 * 2 ^ B ≤ 3 * (Finset.univ.filter fun r : Fin B → Bool =>
          let cfg := M.run inp r B
          M.isHalt cfg.state && tape0Matches M cfg (encodeIntBin opt)).card

end Boundless.Curated.CS_F_ALG_0003
