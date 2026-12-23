/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B147db-DB734): does every
single-pass sketching algorithm that `(1/2 − ε)`-approximates Max-DiCut need `n^{1/2+δ}` space?

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs", arXiv:2510.10714 (SIGACT News complexity column), §7, Conjecture 9: "There exist constants
ε, δ > 0 such that every single-pass sketching algorithm which (1/2 − ε)-approximates Max-DiCut
uses Ω(n^{1/2+δ})." Sketching algorithms are defined in §3.

What `Goal` states: there are `ε ∈ (0, 1/2)`, `δ > 0`, `C ≥ 1` and `N₀` such that for every
`n ≥ N₀`, every `s`-bit randomized sketching algorithm in the model below that, with probability
at least 2/3, outputs a `(1/2 − ε)`-approximation of the Max-DiCut value of every nonempty loopless
directed multigraph stream on `n` vertices satisfies `s ≥ n^{1/2+δ}/C` (written exactly in
integers as `n^{d + 2k} ≤ (C s)^{2d}` for `δ = k/d`).

Modelling choices:
* The sketch model is copied from §3 of the source: `Compress : edge → {0,1}^s`,
  `Compose : {0,1}^s × {0,1}^s → {0,1}^s`, the state update is `S ↦ Compose(S, Compress(e))` from
  an initial state, and `Compose` is required to be associative only on triples of compressed
  edges, exactly as the source writes it. The output is a rational in `[0, 1]`.
* CAVEAT (strength): taken literally, this definition admits every single-pass streaming algorithm
  with `O(log n)` extra bits. Tag compressed edges with a flag bit, let `Compose` of two compressed
  edges go to an absorbing dead state (so the associativity condition holds trivially), and let
  `Compose(state, compressed edge)` run the streaming algorithm. So `Goal` is in effect an
  `n^{1/2+δ}` lower bound for ALL single-pass streaming algorithms, stronger than the
  composable-sketch conjecture the author intends (where `Compose` would be associative on all
  states). It is still consistent with every known upper bound: `(1/2 − ε)`-approximations in
  `n^{1−Ω(1)}` space (Azarmehr–Behnezhad–Ferrante–Saneian, arXiv:2512.22729; Azarmehr–Behnezhad–
  Ferrante, arXiv:2604.01575) and `0.485` in `Õ(√n)` space (SSSV23).
* Max-DiCut value of an edge list `E`: the largest fraction of edges `(u, v)` with `x u = 0` and
  `x v = 1` over assignments `x`; an output `v` is a `(1/2 − ε)`-approximation if
  `(1/2 − ε)·val ≤ v ≤ val`. Streams are lists of loopless directed edges; as in the source,
  the stream length is not bounded and the space `s` depends only on `n`.
* Randomness: a finite distribution (positive integer weights) over deterministic sketches, i.e.
  public coins; success probability at least 2/3 on every stream.
* Related site entries: CS-E-STRM-0094 (sublinear-space streaming for Max-CSP gap problems, which
  cites the two-tier sampling upper bound 2604.01575), CS-E-STRM-0013 (Conjecture 1 of the same
  column) and CS-F-OPT-0018 (oblivious Max-DiCut algorithms, same column).
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.MaxDicutSketchingSqrtLowerBound

/-- Number of edges `(u, v)` of `E` cut by `x` (`x u = false`, `x v = true`). -/
def cutCount {n : Nat} (E : List (Fin n × Fin n)) (x : Fin n → Bool) : Nat :=
  (E.filter (fun e => (x e.1 == false) && (x e.2 == true))).length

/-- Maximum number of simultaneously cut edges. -/
def maxCut (n : Nat) (E : List (Fin n × Fin n)) : Nat :=
  (Finset.univ.image (fun x : Fin n → Bool => cutCount E x)).max'
    ⟨cutCount E (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩

/-- A deterministic `s`-bit sketch for `n`-vertex Max-DiCut (source §3): initial state,
    `compress`, `compose` (associative on triples of compressed edges), rational output in
    `[0, 1]`. -/
structure DetSketch (n s : Nat) where
  init : Fin s → Bool
  compress : (Fin n × Fin n) → (Fin s → Bool)
  compose : (Fin s → Bool) → (Fin s → Bool) → (Fin s → Bool)
  outNum : (Fin s → Bool) → Nat
  outDen : (Fin s → Bool) → Nat
  outDen_pos : ∀ st, 0 < outDen st
  out_le_one : ∀ st, outNum st ≤ outDen st
  assoc : ∀ e₁ e₂ e₃,
    compose (compress e₁) (compose (compress e₂) (compress e₃)) =
    compose (compose (compress e₁) (compress e₂)) (compress e₃)

/-- Final state after the stream `E`. -/
def DetSketch.run {n s : Nat} (sk : DetSketch n s) (E : List (Fin n × Fin n)) : Fin s → Bool :=
  E.foldl (fun st e => sk.compose st (sk.compress e)) sk.init

/-- A randomized sketch: positive integer weights on finitely many deterministic sketches. -/
structure RandSketch (n s : Nat) where
  seeds : Nat
  weight : Fin seeds → Nat
  total_pos : 0 < Finset.univ.sum weight
  sketch : Fin seeds → DetSketch n s

/-- The output `outNum/outDen` of `sk` on `E` lies in `[(1/2 − ε)·val, val]` with
    `ε = εn/εd` and `val = maxCut/|E|`, cross-multiplied. -/
def goodOutput {n s : Nat} (εn εd : Nat) (sk : DetSketch n s) (E : List (Fin n × Fin n)) : Bool :=
  let st := sk.run E
  decide ((εd - 2 * εn) * maxCut n E * sk.outDen st ≤ 2 * εd * sk.outNum st * E.length) &&
  decide (sk.outNum st * E.length ≤ maxCut n E * sk.outDen st)

/-- `alg` `(1/2 − εn/εd)`-approximates Max-DiCut with probability at least 2/3 on every nonempty
    loopless stream. -/
def Approximates {n s : Nat} (alg : RandSketch n s) (εn εd : Nat) : Prop :=
  ∀ E : List (Fin n × Fin n), E ≠ [] → (∀ e ∈ E, e.1 ≠ e.2) →
    2 * Finset.univ.sum alg.weight ≤
      3 * Finset.univ.sum (fun r => if goodOutput εn εd (alg.sketch r) E then alg.weight r else 0)

/-- Singer's Conjecture 9 (in the literal sketch model of the source; see the strength caveat). -/
def Goal : Prop :=
  ∃ (εn εd k d C N₀ : Nat), 0 < εn ∧ 2 * εn < εd ∧ 0 < k ∧ 0 < d ∧ 1 ≤ C ∧
    ∀ n : Nat, N₀ ≤ n → ∀ s : Nat, (∃ alg : RandSketch n s, Approximates alg εn εd) →
      n ^ (d + 2 * k) ≤ (C * s) ^ (2 * d)

end Boundless.Problems.Curated.MaxDicutSketchingSqrtLowerBound
