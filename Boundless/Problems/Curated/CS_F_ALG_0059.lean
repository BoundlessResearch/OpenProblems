import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-ALG-0059 — Is there a polynomial-time constant-factor approximation algorithm for treewidth?

Is there a constant $c \ge 1$ and a deterministic polynomial-time algorithm that, given an
$n$-vertex simple graph $G$, outputs a valid tree decomposition of $G$ of width at most
$c \cdot \mathrm{tw}(G)$?

## References
- Édouard Bonnet,
  *Treewidth Inapproximability and Tight ETH Lower Bound*,
  arXiv:2406.11628 (STOC 2025).
- Uriel Feige, MohammadTaghi Hajiaghayi, and James R. Lee,
  *Improved approximation algorithms for minimum weight vertex separators*,
  SIAM Journal on Computing 38(2), pp. 629–657 (2008).
-/

namespace Boundless.Curated.CS_F_ALG_0059

/-- A tree decomposition of a simple graph `G` on `Fin n`: a finite tree `T` on
`Fin numBags` (`numBags ≥ 1`) with bags `bag : Fin numBags → Finset (Fin n)` covering all
vertices and edges of `G`, such that for every vertex `v` the nodes whose bags contain
`v` induce a connected subgraph of `T`. -/
structure TreeDecomp {n : ℕ} (G : SimpleGraph (Fin n)) where
  numBags : ℕ
  hBags : 0 < numBags
  T : SimpleGraph (Fin numBags)
  hTree : T.IsTree
  bag : Fin numBags → Finset (Fin n)
  hVert : ∀ v : Fin n, ∃ t : Fin numBags, v ∈ bag t
  hEdge : ∀ u v : Fin n, G.Adj u v → ∃ t : Fin numBags, u ∈ bag t ∧ v ∈ bag t
  hConn : ∀ v : Fin n, (T.induce {t : Fin numBags | v ∈ bag t}).Connected

/-- Width of a tree decomposition: $\max_t (|X_t| - 1)$. -/
def TreeDecomp.width {n : ℕ} {G : SimpleGraph (Fin n)} (D : TreeDecomp G) : ℕ :=
  Finset.univ.sup fun t : Fin D.numBags => (D.bag t).card - 1

/-- Exact treewidth predicate: `k` is the minimum width over all tree decompositions of `G`. -/
def isTreewidth {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  (∃ D : TreeDecomp G, D.width ≤ k) ∧ (∀ D : TreeDecomp G, k ≤ D.width)

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Canonical binary adjacency-matrix encoding of an $n$-vertex simple graph `G` using
`3` as separator (`2` for edge, `1` for non-edge, `0` for blank). -/
def encodeGraph (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  encodeNatBin n ++ [3] ++
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        if G.Adj i j then 2 else 1

/-- Canonical binary encoding of a tree decomposition `D` of `G`: encodes `numBags`, the
adjacency matrix of `T`, and the bag-membership indicator matrix `v ∈ bag t` using `3` as
section separator (`0` is reserved for blank). -/
def encodeTreeDecomp {n : ℕ} {G : SimpleGraph (Fin n)} (D : TreeDecomp G)
    [DecidableRel D.T.Adj] : List ℕ :=
  encodeNatBin D.numBags ++ [3] ++
    ((List.finRange D.numBags).flatMap fun i =>
      (List.finRange D.numBags).map fun j =>
        if D.T.Adj i j then 2 else 1) ++ [3] ++
    ((List.finRange D.numBags).flatMap fun t =>
      (List.finRange n).map fun v =>
        if v ∈ D.bag t then 2 else 1)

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
where `0` is blank and `1..3` encode inputs and outputs. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 4 ≤ alphabetSize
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
Is there a polynomial-time constant-factor approximation algorithm for treewidth?
There exist a constant approximation factor $c \ge 1$, a deterministic multitape Turing
machine `M`, and polynomial-time constants $C > 0, d \in \mathbb{N}$ such that, for every
$n \ge 1$ and every $n$-vertex simple graph `G`, `M` halts within
$C \cdot (|\mathrm{inp}| + 1)^d$ steps on `encodeGraph n G` and outputs a valid tree
decomposition `D : TreeDecomp G` on tape `0` whose width satisfies
`D.width ≤ c * k` whenever `isTreewidth G k`.
-/
def OpenProblem : Prop :=
  ∃ (c : ℕ) (M : DetTM) (C d : ℕ), 1 ≤ c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        let inp := encodeGraph n G
        ∃ t ≤ C * (inp.length + 1) ^ d,
          let cfg := M.run inp t
          M.isHalt cfg.state = true ∧
          ∃ (D : TreeDecomp G) (_ : DecidableRel D.T.Adj),
            tape0Matches M cfg (encodeTreeDecomp D) = true ∧
            ∀ k : ℕ, isTreewidth G k → D.width ≤ c * k

end Boundless.Curated.CS_F_ALG_0059
