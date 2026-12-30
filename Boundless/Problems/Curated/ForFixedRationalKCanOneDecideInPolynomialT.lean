/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B152db-DB746): for a fixed
rational `k`, can one decide in polynomial time whether a hypergraph has adaptive width at most
`k`?

Source: Lanzinger, Razgon and Unterberger, "FPT Parameterisations of Fractional and Generalised
Hypertree Width" (arXiv:2507.11080v4), Section 3.4: "Nonetheless, the complexity of deciding
adaptive width exactly remains an open problem." The only known non-trivial exact algorithm
writes `adw(H) ≤ k` as a linear program of doubly exponential size (Abo Khamis et al., 2025).
Adaptive width (Marx 2011) is `adw(H) = sup_w min_{(T, χ)} max_t w(χ(t))`, the supremum over
fractional independent weightings `w : V(H) → ℝ≥0` (`w(e) ≤ 1` for every edge `e`), and lies
between submodular width and fractional hypertree width.

What `Goal` states: for every fixed rational `k > 0` there are one word-RAM program and
constants `c, d` such that on every hypergraph `H` (at least one vertex, nonempty edges, and no
isolated vertices, matching Section 2 of arXiv:2507.11080v4) the program halts within
`c · (|x| + 1)^d` steps (`|x|` = number of input words) and outputs nonzero exactly when
`adw(H) ≤ k`.

Strength: "the exact complexity" is not a yes/no question; `Goal` is one direction of it (the
optimistic side, membership in P for every fixed `k`). An NP-hardness proof for some fixed `k`
refutes `Goal` only under `P ≠ NP`; a polynomial algorithm for every fixed `k` proves it.

Formalisation choices:
* `adw(H) ≤ k` is written without suprema: for every fractional independent weighting `w` there
  is a tree decomposition whose bags all have `w`-weight at most `k`. Weightings are rational;
  since `w ↦ min_{(T, χ)} max_t w(χ(t))` is a minimum of finitely many continuous functions (bags
  are subsets of a finite set) and rational points are dense in the weighting polytope, this is
  equivalent to quantifying over real weightings.
* Following Section 2 of arXiv:2507.11080v4 ("We assume throughout that hypergraphs have no
  isolated vertices, i.e., every vertex in a hypergraph is contained in some edge"), `Goal`
  restricts to hypergraphs with nonempty edges and no isolated vertices. This also guarantees
  `H.numVerts ≤ x.length < 2 ^ stdWordBits x.length`, preventing word-RAM input truncation.
* Tree decompositions use a Mathlib tree `T : SimpleGraph (Fin m)` (`IsTree`); every vertex and
  every edge lies in some bag, and the bags containing a vertex are connected in `T` (running
  intersection, via walks inside those bags).
* Word-RAM with `Θ(log |x|)`-bit words, indirect addressing and masked arithmetic (same model as
  other word-RAM entries). Input: number of vertices, number of edges, then each edge as its size
  followed by its vertices in increasing order.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.AdaptiveWidthFixedKPolynomial

/-! ### Word-RAM model (w-bit registers, indirect addressing, total halting) -/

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

/-- A uniform word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit word-RAM with binary input words in `mem[0..n-1]` and length `n`
in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit word-RAM. -/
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

/-- Execute a `w`-bit word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Standard `O(log N)`-bit word length for an input of `len` words. -/
def stdWordBits (len : Nat) : Nat := 64 * (Nat.log2 (len + 1) + 1)


/-! ### Adaptive width -/

/-- A finite hypergraph on `Fin numVerts` with a list of hyperedges. -/
structure Hypergraph where
  numVerts : Nat
  edges : List (Finset (Fin numVerts))

/-- A tree decomposition of `H` over a tree on `Fin numNodes`. -/
structure TreeDecomp (H : Hypergraph) where
  numNodes : Nat
  tree : SimpleGraph (Fin numNodes)
  isTree : tree.IsTree
  bag : Fin numNodes → Finset (Fin H.numVerts)
  vertCovered : ∀ v : Fin H.numVerts, ∃ t, v ∈ bag t
  edgeCovered : ∀ e ∈ H.edges, ∃ t, e ⊆ bag t
  runningIntersection : ∀ (v : Fin H.numVerts) (t₁ t₂ : Fin numNodes),
    v ∈ bag t₁ → v ∈ bag t₂ →
    Relation.ReflTransGen (fun a b => tree.Adj a b ∧ v ∈ bag a ∧ v ∈ bag b) t₁ t₂

/-- Fractional independent weighting: nonnegative, total weight at most `1` on every edge. -/
def IsFracIndep (H : Hypergraph) (w : Fin H.numVerts → ℚ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ e ∈ H.edges, e.sum w ≤ 1

/-- `adw(H) ≤ k`. -/
def AdaptiveWidthLe (H : Hypergraph) (k : ℚ) : Prop :=
  ∀ w : Fin H.numVerts → ℚ, IsFracIndep H w →
    ∃ D : TreeDecomp H, ∀ t, (D.bag t).sum w ≤ k

/-- Input words: `|V|`, `|E|`, then each edge as its size followed by its vertices. -/
def encodeHypergraph (H : Hypergraph) : List Nat :=
  [H.numVerts, H.edges.length] ++
    H.edges.flatMap fun e =>
      e.card :: ((List.finRange H.numVerts).filter fun v => decide (v ∈ e)).map Fin.val

/-- For every fixed rational `k > 0`, `adw(H) ≤ k` is decidable in polynomial time. -/
def Goal : Prop :=
  ∀ k : ℚ, 0 < k →
    ∃ (prog : WordRAMProg) (c d : Nat),
      ∀ H : Hypergraph, 0 < H.numVerts → H.edges ≠ [] →
        (∀ e ∈ H.edges, e.Nonempty) →
        (∀ v : Fin H.numVerts, ∃ e ∈ H.edges, v ∈ e) →
        let x := encodeHypergraph H
        let st := runWordRAM (stdWordBits x.length) prog (c * (x.length + 1) ^ d) x
        st.halted = true ∧ (AdaptiveWidthLe H k ↔ st.output ≠ 0)

end Boundless.Problems.Curated.AdaptiveWidthFixedKPolynomial
