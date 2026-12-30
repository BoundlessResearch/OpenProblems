/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B159db-DB769): for
high-treewidth query hypergraphs, is adaptive width characterized by the minimum-weight-threshold
variant `ℱ*_δ`-width where `δ = g(rank(H), Δ(H))`?

Source: Matthias Lanzinger, Igor Razgon and Daniel Unterberger, "FPT Parameterisations of
Fractional and Generalised Hypertree Width" (arXiv:2507.11080v4, 3 Dec 2026; extending the
PODS 2026 / PACMMOD 4(2) conference version arXiv:2507.11080v3, DOI 10.1145/3801900), Section 6,
Open Question 2 (p. 41): "Are there computable positive integer-valued functions g, t, with
g(r, D) >= r, such that the following holds? Let H be a hypergraph with tw(H) >= t(rank(H),
Delta(H)). Then the adaptive width of H is its F*_{g(rank(H), Delta(H))}-width." Here, per
Definition 20 (Section 3.4, p. 13 of v4), `ℱ*_δ` is the family of modular width functions induced
by fractional independent sets whose vertex weights are either `0` or at least `1/δ`. Theorem 24
(Section 3.4 of v4) proves the simple-graph case: for `tw(G) >= 4`, `adw(G) = ℱ*_{Δ(G)+1}-width(G)`.
A December 2026 search found no resolution for general hypergraphs of rank > 2.

What `Goal` states: there exist computable positive integer-valued functions `g`, `t` with
`g(r, D) >= r` such that for every hypergraph `H` (with nonempty edges and no isolated vertices)
satisfying `tw(H) >= t(rank H, maxDeg H)` and every `k >= 0`, `adw(H) <= k` if and only if
`ℱ*_{g(rank H, maxDeg H)}-width(H) <= k` -- i.e. the two width measures coincide.

Formalisation choices:
* `FiniteHypergraph` stores `edges : Finset (Finset (Fin numVerts))` (so duplicate edges cannot
  inflate `maxDeg`) with `hNonEmpty` and `hNoIsolated` (matching Section 2 of arXiv:2507.11080v4).
* Tree decompositions use a Mathlib tree `T : SimpleGraph (Fin numNodes)` (`IsTree`) with vertex
  coverage, edge coverage, and the running-intersection connectivity condition via
  `Relation.ReflTransGen`.
* `IsFStarFracIndep H delta w` enforces Definition 20 of arXiv:2507.11080v4: `w` is a rational
  fractional independent set with `∀ v, w v = 0 ∨ 1 / delta ≤ w v`. `FStarWidthAtMost H delta k`
  quantifies over all `w` in `ℱ*_delta`.
* `ComputesOn prog r D val` quantifies the word width `wd` **universally** above a threshold `W₀`
  (`∃ W₀ steps, ∀ wd ≥ W₀, ...`), ensuring genuine computability (a program cannot encode an
  uncomputable value by reading the existentially chosen word width `wd`).
* Cross-references: distinct from the same paper's decision-complexity question (deciding
  `adw(H) <= k` in polynomial time for fixed rational `k`, open PR #1713) and from CS-E-DB-0101.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.AdaptiveWidthBoundedBagCharacterization

/-! ### Deterministic Word-RAM (copied from the shared reserve machine model). -/

/-- Word-RAM instructions operating on `w`-bit unsigned words (`mod 2^w`). -/
inductive WordRAMInstr where
  | loadConst (dst : Nat) (val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)
  deriving DecidableEq

/-- A uniform Word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit Word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialise a `w`-bit Word-RAM with input words in `mem[0..n-1]` and length `n` in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit Word-RAM. -/
def stepWordRAM (w : Nat) (prog : WordRAMProg) (st : WordRAMState) : WordRAMState :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w v else st.regs r }
    | .mov d s =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.regs s else st.regs r }
    | .loadInd d a =>
        let addr := st.regs a
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem addr else st.regs r }
    | .storeInd a s =>
        let addr := st.regs a
        { st with pc := st.pc + 1, mem := fun m => if m = addr then st.regs s else st.mem m }
    | .add d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a + st.regs b) else st.regs r }
    | .sub d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a - st.regs b) else st.regs r }
    | .mul d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a * st.regs b) else st.regs r }
    | .div d a b =>
        let bv := st.regs b
        let q := if bv = 0 then 0 else st.regs a / bv
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w q else st.regs r }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a &&& st.regs b) else st.regs r }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ||| st.regs b) else st.regs r }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ^^^ st.regs b) else st.regs r }
    | .shl d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a <<< shift) else st.regs r }
    | .shr d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a >>> shift) else st.regs r }
    | .jz reg tgt =>
        { st with pc := if st.regs reg = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt outReg =>
        { st with halted := true, output := st.regs outReg }

/-- Iterate `stepWordRAM` for `steps` deterministic steps. -/
def runWordRAMSteps (w : Nat) (prog : WordRAMProg) : Nat → WordRAMState → WordRAMState
  | 0, st => st
  | n + 1, st => runWordRAMSteps w prog n (stepWordRAM w prog st)

/-- Execute a `w`-bit Word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- `prog` computes the value `val` on input `[r, D]`: there exist a word-width threshold `W₀`
and a step count `steps` such that for **every** word width `wd ≥ W₀`, `prog` halts within `steps`
steps and outputs `val`. Quantifying `wd` universally above `W₀` prevents encoding uncomputable
values via the word width itself. -/
def ComputesOn (prog : WordRAMProg) (r D val : Nat) : Prop :=
  ∃ (W₀ steps : Nat), ∀ wd : Nat, W₀ ≤ wd →
    (runWordRAM wd prog steps [r, D]).halted = true ∧
    (runWordRAM wd prog steps [r, D]).output = val

/-! ### Hypergraphs, fractional independent sets and tree decompositions. -/

/-- A finite hypergraph on `Fin numVerts` (`numVerts >= 1`) with a `Finset` of nonempty hyperedges
and no isolated vertices (matching Section 2 of arXiv:2507.11080v4). -/
structure FiniteHypergraph where
  numVerts : Nat
  hN : 1 ≤ numVerts
  edges : Finset (Finset (Fin numVerts))
  hNonEmpty : ∀ e ∈ edges, e.Nonempty
  hNoIsolated : ∀ v : Fin numVerts, ∃ e ∈ edges, v ∈ e

/-- Maximum hyperedge size `rank(H)`. -/
def FiniteHypergraph.rank (H : FiniteHypergraph) : Nat :=
  (List.range (H.numVerts + 1)).foldl
    (fun acc c => if 0 < (H.edges.filter (fun e => e.card = c)).card then max acc c else acc) 0

/-- Maximum vertex degree `Delta(H)`. -/
def FiniteHypergraph.maxDeg (H : FiniteHypergraph) : Nat :=
  (List.finRange H.numVerts).foldl
    (fun acc v => max acc (H.edges.filter (fun e => v ∈ e)).card) 0

/-- A fractional independent set `w : Fin numVerts -> Q`: nonnegative with every edge-sum `<= 1`. -/
def IsFracIndep (H : FiniteHypergraph) (w : Fin H.numVerts → ℚ) : Prop :=
  (∀ v : Fin H.numVerts, 0 ≤ w v) ∧ (∀ e ∈ H.edges, e.sum w ≤ 1)

/-- A fractional independent set in `ℱ*_delta` (Definition 20 of arXiv:2507.11080v4): every vertex
weight is either `0` or at least `1 / delta`. -/
def IsFStarFracIndep (H : FiniteHypergraph) (delta : Nat) (w : Fin H.numVerts → ℚ) : Prop :=
  IsFracIndep H w ∧ ∀ v : Fin H.numVerts, w v = 0 ∨ (1 : ℚ) / (delta : ℚ) ≤ w v

/-- A tree decomposition of `H`: a tree on `Fin numNodes`, a bag at each node, every vertex and
every hyperedge covered, and the nodes containing any vertex `v` connected through adjacent nodes
that also contain `v` (running intersection). -/
structure HyperTreeDecomp (H : FiniteHypergraph) where
  numNodes : Nat
  tree : SimpleGraph (Fin numNodes)
  isTree : tree.IsTree
  bag : Fin numNodes → Finset (Fin H.numVerts)
  vertCovered : ∀ v : Fin H.numVerts, ∃ t, v ∈ bag t
  edgeCovered : ∀ e ∈ H.edges, ∃ t, e ⊆ bag t
  runningIntersection : ∀ (v : Fin H.numVerts) (t₁ t₂ : Fin numNodes),
    v ∈ bag t₁ → v ∈ bag t₂ →
    Relation.ReflTransGen (fun a b => tree.Adj a b ∧ v ∈ bag a ∧ v ∈ bag b) t₁ t₂

/-- `tw(H) >= t`: every tree decomposition of `H` has some bag of size at least `t + 1`. -/
def TreewidthAtLeast (H : FiniteHypergraph) (t : Nat) : Prop :=
  ∀ TD : HyperTreeDecomp H, ∃ b : Fin TD.numNodes, t + 1 ≤ (TD.bag b).card

/-- `adw(H) <= k`: every fractional independent set admits a tree decomposition whose bags all have
`w`-weight at most `k`. -/
def AdaptiveWidthAtMost (H : FiniteHypergraph) (k : ℚ) : Prop :=
  ∀ w : Fin H.numVerts → ℚ, IsFracIndep H w →
    ∃ TD : HyperTreeDecomp H, ∀ b : Fin TD.numNodes, (TD.bag b).sum w ≤ k

/-- `ℱ*_delta`-width of `H` is at most `k`: every fractional independent set whose nonzero weights
are all at least `1 / delta` admits a tree decomposition whose bags all have `w`-weight at most
`k`. -/
def FStarWidthAtMost (H : FiniteHypergraph) (delta : Nat) (k : ℚ) : Prop :=
  ∀ w : Fin H.numVerts → ℚ, IsFStarFracIndep H delta w →
    ∃ TD : HyperTreeDecomp H, ∀ b : Fin TD.numNodes, (TD.bag b).sum w ≤ k

/--
**Goal** (Lanzinger, Razgon & Unterberger, arXiv:2507.11080v4, Section 6, Open Question 2): there
exist computable positive integer-valued functions `g`, `t` with `g(r, D) >= r` such that for every
hypergraph `H` with `tw(H) >= t(rank H, maxDeg H)` and every `k >= 0`, the adaptive width of `H` is
at most `k` iff its `ℱ*_{g(rank H, maxDeg H)}`-width is at most `k` (the two width measures
coincide on high-treewidth hypergraphs). -/
def Goal : Prop :=
  ∃ (gWitness tWitness : WordRAMProg) (g t : Nat → Nat → Nat),
    (∀ r D : Nat, 1 ≤ g r D) ∧
    (∀ r D : Nat, 1 ≤ t r D) ∧
    (∀ r D : Nat, r ≤ g r D) ∧
    (∀ r D : Nat, ComputesOn gWitness r D (g r D)) ∧
    (∀ r D : Nat, ComputesOn tWitness r D (t r D)) ∧
    ∀ H : FiniteHypergraph,
      TreewidthAtLeast H (t H.rank H.maxDeg) →
      ∀ k : ℚ, 0 ≤ k →
        (AdaptiveWidthAtMost H k ↔ FStarWidthAtMost H (g H.rank H.maxDeg) k)

end Boundless.Problems.Curated.AdaptiveWidthBoundedBagCharacterization
