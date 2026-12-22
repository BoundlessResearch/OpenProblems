import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-OPT-0006 — Is the exact matching problem in deterministic polynomial time?

Given a simple graph $G$ whose edges are partitioned into red edges ($R \le G$) and blue
edges ($G \setminus R$), together with a target integer $k \in \mathbb{N}$, decide whether
$G$ contains a perfect matching with **exact** $k$ red edges. Is there a deterministic
polynomial-time algorithm for this problem on general graphs?

## References
- Christos H. Papadimitriou and Mihalis Yannakakis,
  *The complexity of restricted spanning tree problems*,
  Journal of the ACM 29(2), pp. 285–309 (1982).
- Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani,
  *Matching is as easy as matrix inversion*,
  Combinatorica 7(1), pp. 105–113 (1987).
- Dave Goel,
  *Deterministic Exact Matching in Subexponential Time*,
  arXiv:2612.04427 (2026).
-/

namespace Boundless.Curated.CS_F_OPT_0006

/-- Predicate asserting that `G` contains a perfect matching (modeled as a fixed-point-free
involution `μ : Fin n → Fin n` along edges of `G`) with **exact** `k` red edges from
the red subgraph `R ≤ G`. Because each matched edge `{v, μ v}` has `v ≠ μ v` and
`R.Adj v (μ v) ↔ R.Adj (μ v) v`, the number of vertices incident to a matched red edge is
`2 * k`. -/
def hasExactMatching {n : ℕ} (G R : SimpleGraph (Fin n)) [DecidableRel R.Adj] (k : ℕ) : Prop :=
  ∃ μ : Fin n → Fin n,
    (∀ v : Fin n, μ (μ v) = v) ∧
    (∀ v : Fin n, G.Adj v (μ v)) ∧
    (Finset.univ.filter fun v : Fin n => R.Adj v (μ v)).card = 2 * k

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Canonical binary encoding of an Exact Matching instance `(n, G, R, k)` using `4` as
section delimiter (`1` = non-edge, `2` = blue edge, `3` = red edge, `0` = blank). -/
def encodeExactMatching (n : ℕ) (G R : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel R.Adj] (k : ℕ) : List ℕ :=
  encodeNatBin n ++ [4] ++ encodeNatBin k ++ [4] ++
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        if R.Adj i j then 3 else if G.Adj i j then 2 else 1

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
where `0` is blank and `1..4` encode inputs and outputs. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 5 ≤ alphabetSize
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

/--
Is the Exact Matching problem in deterministic polynomial time ($\mathsf{P}$)?
There exist a deterministic multitape Turing machine `M` and constants $C > 0, d \in \mathbb{N}$
such that, for every $n \ge 2$, every simple graph `G` on `Fin n`, every red edge subgraph
`R ≤ G`, and every target $k \le n$, `M` halts within $C \cdot (|\mathrm{inp}| + 1)^d$
steps on `encodeExactMatching n G R k` and writes `2` on tape `0` cell `0` if and only if
`G` has a perfect matching containing exactly `k` red edges.
-/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ), 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (G R : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel R.Adj],
        R ≤ G →
        ∀ k : ℕ, k ≤ n →
          let inp := encodeExactMatching n G R k
          ∃ t ≤ C * (inp.length + 1) ^ d,
            let cfg := M.run inp t
            M.isHalt cfg.state = true ∧
            (cfg.tapes ⟨0, M.hTapes⟩ 0 = 2 ↔ hasExactMatching G R k)

end Boundless.Curated.CS_F_OPT_0006
