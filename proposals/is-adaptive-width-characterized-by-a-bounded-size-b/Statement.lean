/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B159db-DB769): for
high-treewidth query hypergraphs, is adaptive width characterized by a bounded-size-bag width whose
bag-size bound depends only on rank and maximum degree?

Source: Matthias Lanzinger, Igor Razgon and Daniel Unterberger, "FPT Parameterisations of
Fractional and Generalised Hypertree Width" (arXiv:2507.11080v4; PACMMOD 2026), Open Question 2
(as recorded in the batch manifest; the v4 conclusion is not served by the arXiv HTML reader, so
this wording could not be re-verified verbatim online -- it is corroborated by the paper's
Theorem 20, adw(G) = F*_{Delta+1}-width for tw >= 4 graphs, and the remark that "it remains open if
there is a deeper reason"): "Are there computable positive integer-valued functions g, t, with
g(r, D) >= r, such that for every hypergraph H with tw(H) >= t(rank(H), Delta(H)), the adaptive
width of H is its F*_{g(rank(H), Delta(H))}-width?" A December 2026 search found no resolution.

What `Goal` states: there exist computable positive integer-valued functions `g`, `t` with
`g(r,D) >= r` such that for every hypergraph `H` with treewidth at least `t(rank H, maxDeg H)` and
every `k >= 0`, the adaptive width of `H` is at most `k` if and only if its
`F*_{g(rank H, maxDeg H)}`-width (adaptive width with bags restricted to at most `g(...)` vertices)
is at most `k` -- i.e. the two width measures coincide.

Formalisation choices and the repair of the supplied statement:
* A tree decomposition is a tree `T` (a Mathlib `SimpleGraph` that `IsTree`) with a bag at each
  node such that every vertex and every hyperedge is covered and, crucially, the nodes whose bag
  contains a given vertex `v` are connected through adjacent nodes that also contain `v` (the
  running-intersection property, written with `Relation.ReflTransGen`). The supplied statement's
  running-intersection condition was vacuous -- it allowed the witness node `t3 = t1`, so it
  imposed nothing and `HyperTreeDecomp` was not a genuine tree decomposition, trivialising all three
  width measures. This is corrected to the proper connectivity condition used by the sibling
  decomposition entries (CS-E-DB-0132 / AdaptiveWidthFixedKPolynomial and the generalised-hypertree
  entries).
* Weights are rationals (`w : Fin numVerts -> Q`), a *fractional* independent set: nonnegative with
  edge-sums at most `1`. `adw(H) <= k` (`AdaptiveWidthAtMost`) means every such weighting admits a
  decomposition with all bag weights `<= k`; the `F*_s`-width `<= k`
  (`BoundedBagAdaptiveWidthAtMost`) additionally requires all bags to have at most `s` vertices.
  `tw(H) >= t` (`TreewidthAtLeast`) means every tree decomposition has a bag of size `>= t + 1`.
* `g`, `t` are computable: each is witnessed by a fixed uniform Word-RAM program that, on input
  `[r, D]` and at some word width large enough to hold the value, halts and outputs `g r D`
  (resp. `t r D`); the width is existentially chosen per input so the value is never masked. The
  machine model is copied from the shared reserve model. Positivity is `1 <= g r D`, `1 <= t r D`;
  the source's `g(r,D) >= r` is stated separately.
* Cross-references: CS-E-DB-0132 is the same paper's *distinct* decision-complexity question
  (deciding adaptive width `<= k` in polynomial time for fixed `k`); Open Question 3 of the paper is
  not yet imported. This entry is Open Question 2 specifically.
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

/-- `prog` computes the value `val` on input `[r, D]`: at some word width (large enough that the
value is not masked) and after some number of steps it halts outputting `val`. -/
def ComputesOn (prog : WordRAMProg) (r D val : Nat) : Prop :=
  ∃ (wd steps : Nat),
    (runWordRAM wd prog steps [r, D]).halted = true ∧
    (runWordRAM wd prog steps [r, D]).output = val

/-! ### Hypergraphs, fractional independent sets and tree decompositions. -/

/-- A finite hypergraph on `Fin numVerts` (`numVerts >= 1`) with nonempty hyperedges. -/
structure FiniteHypergraph where
  numVerts : Nat
  hN : 1 ≤ numVerts
  edges : List (Finset (Fin numVerts))
  hNonEmpty : ∀ e ∈ edges, e.Nonempty

/-- Maximum hyperedge size `rank(H)`. -/
def FiniteHypergraph.rank (H : FiniteHypergraph) : Nat :=
  H.edges.foldl (fun acc e => max acc e.card) 0

/-- Maximum vertex degree `Delta(H)`. -/
def FiniteHypergraph.maxDeg (H : FiniteHypergraph) : Nat :=
  (List.finRange H.numVerts).foldl
    (fun acc v => max acc (H.edges.filter (fun e => v ∈ e)).length) 0

/-- A fractional independent set `w : Fin numVerts -> Q`: nonnegative with every edge-sum `<= 1`. -/
def IsFracIndep (H : FiniteHypergraph) (w : Fin H.numVerts → ℚ) : Prop :=
  (∀ v : Fin H.numVerts, 0 ≤ w v) ∧ (∀ e ∈ H.edges, e.sum w ≤ 1)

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

/-- `F*_s`-width of `H` is at most `k`: every fractional independent set admits a tree decomposition
whose bags all have `w`-weight at most `k` and cardinality at most `s`. -/
def BoundedBagAdaptiveWidthAtMost (H : FiniteHypergraph) (s : Nat) (k : ℚ) : Prop :=
  ∀ w : Fin H.numVerts → ℚ, IsFracIndep H w →
    ∃ TD : HyperTreeDecomp H,
      (∀ b : Fin TD.numNodes, (TD.bag b).sum w ≤ k) ∧
      (∀ b : Fin TD.numNodes, (TD.bag b).card ≤ s)

/--
**Goal** (Lanzinger, Razgon & Unterberger, arXiv:2507.11080v4, Open Question 2): there exist
computable positive integer-valued functions `g`, `t` with `g(r,D) >= r` such that for every
hypergraph `H` with `tw(H) >= t(rank H, maxDeg H)` and every `k >= 0`, the adaptive width of `H` is
at most `k` iff its `F*_{g(rank H, maxDeg H)}`-width is at most `k` (the two width measures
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
        (AdaptiveWidthAtMost H k ↔ BoundedBagAdaptiveWidthAtMost H (g H.rank H.maxDeg) k)

end Boundless.Problems.Curated.AdaptiveWidthBoundedBagCharacterization
