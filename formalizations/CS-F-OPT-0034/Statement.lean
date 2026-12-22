import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# CS-F-OPT-0034 — Can Maximum Weight Independent Set be solved in polynomial time on $P_t$-free graphs for every fixed $t$?

A simple graph $G$ is $P_t$-free if it contains no induced path on $t$ vertices. For every
fixed $t \ge 1$, is there a deterministic polynomial-time algorithm that, given a
$P_t$-free graph $G$ on $n$ vertices with nonnegative rational vertex weights
$w : V(G) \to \mathbb{Q}_{\ge 0}$, computes a maximum-weight independent set of $G$?

## References
- Andrzej Grzesik, Tereza Klimošová, Marcin Pilipczuk, and Michał Pilipczuk,
  *Covering minimal separators and potential maximal cliques in $P_t$-free graphs*,
  arXiv:2003.12345 (2020).
- Maria Chudnovsky, Jadwiga Czyżewska, Kacper Kluk, Marcin Pilipczuk, and Paweł Rzążewski,
  *Sparse induced subgraphs in $P_7$-free graphs of bounded clique number*,
  arXiv:2412.14836 (2024; revised 2026).
-/

namespace Boundless.Curated.CS_F_OPT_0034

/-- A simple graph `G` on `Fin n` is $P_t$-free if it contains no induced path on `t`
vertices (i.e., no injective sequence `p : Fin t → Fin n` whose adjacencies in `G` are
exactly consecutive pairs `|i - j| = 1`). -/
def isPtFree {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ¬ ∃ p : Fin t → Fin n,
    Function.Injective p ∧
    ∀ i j : Fin t, G.Adj (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Predicate asserting that `S` is an independent set of `G`. -/
def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Predicate asserting that `S` is a maximum-weight independent set of `(G, w)`. -/
def isMaxWeightIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℚ)
    (S : Finset (Fin n)) : Prop :=
  isIndepSet G S ∧
  ∀ T : Finset (Fin n), isIndepSet G T → ∑ v ∈ T, w v ≤ ∑ v ∈ S, w v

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

/-- Canonical binary encoding of a weighted graph `(n, G, w)` using `5` as section
separator and `3` between weights (`0` is reserved for blank). -/
def encodeMWIS (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℚ) :
    List ℕ :=
  encodeNatBin n ++ [5] ++
    ((List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        if G.Adj i j then 2 else 1) ++ [5] ++
    ((List.finRange n).flatMap fun v => encodeRatBin (w v) ++ [3])

/-- Indicator encoding of a vertex subset `S : Finset (Fin n)` using `2` for membership
and `1` for non-membership. -/
def encodeVertexSubset (n : ℕ) (S : Finset (Fin n)) : List ℕ :=
  (List.finRange n).map fun v => if v ∈ S then 2 else 1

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
Can Maximum Weight Independent Set be solved in polynomial time on $P_t$-free graphs for
every fixed $t$?
For every fixed $t \ge 1$, there exist a deterministic multitape Turing machine `M` and
constants $C > 0, d \in \mathbb{N}$ (allowed to depend on $t$) such that, for every
$n \ge 1$, every $P_t$-free simple graph `G` on `Fin n`, and every nonnegative rational
weight function `w : Fin n → ℚ`, `M` halts within $C \cdot (|\mathrm{inp}| + 1)^d$ steps
on `encodeMWIS n G w` and outputs `encodeVertexSubset n S` (followed by blank `0`) for a
maximum-weight independent set `S` of `(G, w)`.
-/
def OpenProblem : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ∃ (M : DetTM) (C d : ℕ), 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℚ),
          isPtFree G t →
          (∀ v : Fin n, 0 ≤ w v) →
          let inp := encodeMWIS n G w
          ∃ steps ≤ C * (inp.length + 1) ^ d,
            let cfg := M.run inp steps
            M.isHalt cfg.state = true ∧
            ∃ S : Finset (Fin n),
              isMaxWeightIndepSet G w S ∧
              tape0Matches M cfg (encodeVertexSubset n S) = true

end Boundless.Curated.CS_F_OPT_0034
