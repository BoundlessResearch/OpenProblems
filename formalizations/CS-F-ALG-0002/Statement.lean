import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CS-F-ALG-0002 — Can the chromatic number of an $n$-vertex graph be computed in $O((2-\varepsilon)^n)$ time?

Is there a constant $\varepsilon \in (0, 1)$ and an algorithm (deterministic or
bounded-error randomized, in a random-access model equivalent to log-cost word-RAM up to
$\mathrm{poly}(n)$ factors) that computes the chromatic number $\chi(G)$ of every
$n$-vertex simple graph $G$ in time $O^*((2 - \varepsilon)^n)$?

## References
- Or Zamir, *Breaking the $2^n$ barrier for 5-coloring and 6-coloring*,
  arXiv:2007.10790 (2020).
- Or Zamir, *k-Coloring is Faster than Computing the Chromatic Number*,
  arXiv:2607.25973 (2026).
-/

namespace Boundless.Curated.CS_F_ALG_0002

/-- Predicate asserting that `G` admits a proper `k`-coloring. -/
def isColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → c u ≠ c v

/-- Exact chromatic number predicate: `k` is the minimum number of colors for which `G`
has a proper `k`-coloring. -/
def isChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  isColorable G k ∧ ∀ m : ℕ, m < k → ¬ isColorable G m

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1). -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Canonical binary adjacency-matrix encoding of an $n$-vertex simple graph `G` using
`3` as separator, `2` for edges, and `1` for non-edges (`0` is reserved for blank). -/
def encodeGraph (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  encodeNatBin n ++ [3] ++
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        if G.Adj i j then 2 else 1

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
Tape `0` holds input/output, tape `1` is the read-only sequential random-bit tape,
tape `2` is the dedicated binary address/index tape for random-access memory `ram : ℕ → ℕ`
(charging `O(log addr)` steps per address, equivalent to a log-cost word-RAM up to
`poly(n)` factors), and tapes `≥ 3` are sequential work tapes. -/
structure RandRATM where
  numTapes : ℕ
  hTapes : 3 ≤ numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 4 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  ramOp : Fin numStates → Option Bool
  ramNext : Fin numStates → Fin numStates
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a `RandRATM`. -/
structure RandRAConfig (M : RandRATM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ
  ram : ℕ → ℕ
  steps : ℕ

/-- Initial configuration with `input` on tape `0`, uniform random bits `r : Fin R → Bool`
on tape `1`, and empty address/work tapes and RAM. -/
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
Computing the chromatic number in $O((2 - \varepsilon)^n)$ time:
Is there a constant $\varepsilon \in (0, 1)$ and a bounded-error randomized random-access
multitape Turing machine `M` (subsuming deterministic machines) with polynomial factor
$C \cdot (n + 1)^d$ ($C > 0$) such that, for every $n \ge 1$ and every $n$-vertex simple
graph `G`, with fixed step and random-bit budget
$B = \lfloor C \cdot (n + 1)^d \cdot (2 - \varepsilon)^n \rfloor$, `M` halts within `B`
steps on `encodeGraph n G` and outputs `encodeNatBin k` (the exact chromatic number
$\chi(G)$, followed by blank `0`) on tape `0` with probability at least $2/3$ over
uniform random bit strings `r : Fin B → Bool`?
-/
def OpenProblem : Prop :=
  ∃ (ε : ℝ) (M : RandRATM) (C d : ℕ),
    0 < ε ∧ ε < 1 ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        let inp := encodeGraph n G
        let B : ℕ := Nat.floor ((C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d * (2 - ε) ^ n)
        ∃ k : ℕ,
          isChromaticNumber G k ∧
          2 * 2 ^ B ≤ 3 * (Finset.univ.filter fun r : Fin B → Bool =>
            let cfg := M.run inp r B
            M.isHalt cfg.state && tape0Matches M cfg (encodeNatBin k)).card

end Boundless.Curated.CS_F_ALG_0002
