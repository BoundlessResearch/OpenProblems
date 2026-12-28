/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ccf-TC954):
Is computing the eternal vertex cover number of a Halin graph NP-hard?

Source: Jasine Babu, Pratik Ghosal and Cipriyano Simoes, "Eternal Vertex Cover Problem on
Halin Graphs" (arXiv:2607.23155, v1 25 Jul 2026, v3 27 Nov 2026). The paper gives a linear-time
3/2-approximation for the eternal vertex cover number of Halin graphs (and a 4/3 bound for
caterpillar Halin graphs), but leaves the complexity of computing the number itself open. The
paper states verbatim: "Whether computing eternal vertex cover number is NP-hard for Halin graphs
remains an open problem, as is the case with treewidth two graphs." (Halin graphs have treewidth
three.) A Dec 23, 2026 preprint (arXiv:2612.38653) improves the Halin graph bound to 4/3 and
re-confirms that the exact complexity remains open; the series-parallel case is open as well.

What `Goal` states: computing the eternal vertex cover number on Halin graphs is NP-hard, in the
decision form `HalinEVCLang = {(G, k) : evc(G) <= k}` is NP-hard under polynomial-time Word-RAM
many-one reductions: every language in NP (Word-RAM verifier form) reduces to `HalinEVCLang`.

Modelling choices and caveats:
* The eternal vertex cover number is modelled through the all-guards-move reconfiguration game:
  `HasEternalVCAtMost G k` holds iff there is a nonempty family `F` of vertex covers of size at
  most `k`, closed under defending every edge attack by a single reconfiguration step
  (`GuardReconfigStep`) that moves guards injectively along edges (or keeps them in place) and sends
  at least one guard across the attacked edge.
* NP-hardness is stated in the standard decision form: the decision language `{(G, k) : evc(G) <= k}`
  is NP-hard.
* Halin graphs are encoded constructively (`HalinGraph`) with a combinatorial planar embedding of
  the defining tree `treeAdj` (no degree-2 vertices, `numLeaves ≥ 3` leaves): a cyclic rotation
  system `rot : Fin n → List (Fin n)` of neighbors at every vertex, together with the induced
  single outer facial walk `facialWalk : Fin (2 * (n - 1)) → Fin n × Fin n` traversing every
  directed tree edge once according to `rot`, and `leafOrd` matching the exact cyclic order in which
  leaves appear along `facialWalk`. This combinatorial planar-embedding constraint rules out
  non-planar leaf cycles such as `K_{3,3}`.
* `encodeHalinQuery` writes `n`, `k` and the full n x n adjacency matrix as `n^2 + 2` words, so the
  Word-RAM word width `stdWordWidth (word count)` is `Theta(log n)` and reflects the number of
  vertices faithfully.
* The Word-RAM NP / reduction definitions (`WordRAMInNP`, `WordRAMPolyReduces`) and the Word-RAM
  machine itself are copied from the shared Boundless reserve machine model, inlined here per the
  repository's curated convention.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.HalinEternalVertexCoverNPHard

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
  deriving Repr, DecidableEq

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

/-- Standard logarithmic word-width schedule for Word-RAM computations: `Theta(log (word count))`,
always at least 64. For the Halin encoding the input has `n^2 + 2` words, so this is `Theta(log n)`
and faithfully reflects the number of vertices. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-! ### Halin graphs and the eternal vertex cover game. -/

/-- `w` is the cyclic successor of `u` in the neighbor list `l`. -/
def IsCyclicNext {n : Nat} (l : List (Fin n)) (u w : Fin n) : Prop :=
  ∃ idx : Fin l.length,
    l[idx.val] = u ∧
    l[(idx.val + 1) % l.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt)) = w

/-- A Halin graph on `n ≥ 4` vertices, constructively specified by its defining tree `treeAdj`
(no degree-2 vertices, `numLeaves ≥ 3` leaves), a combinatorial planar embedding given by a cyclic
rotation system `rot` at every vertex, the induced single outer facial walk `facialWalk` of length
`2 * (n - 1)` traversing all directed tree edges in rotation order, and a cycle through the leaves
in the exact cyclic order `leafOrd` visited along `facialWalk`. -/
structure HalinGraph (n : Nat) where
  n_ge_4 : n ≥ 4
  treeAdj : Fin n → Fin n → Bool
  tree_symm : ∀ u v, treeAdj u v = treeAdj v u
  tree_loopless : ∀ u, treeAdj u u = false
  tree_connected : ∀ u v : Fin n,
    ∃ (len : Nat) (p : Fin (len + 1) → Fin n),
      p ⟨0, Nat.zero_lt_succ len⟩ = u ∧ p ⟨len, Nat.lt_succ_self len⟩ = v ∧
      ∀ i : Fin len, treeAdj (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = true
  tree_edge_count :
    (List.finRange n).foldl (fun acc u =>
      acc + ((List.finRange n).filter (fun v => decide (u.val < v.val) && treeAdj u v)).length) 0 = n - 1
  no_deg_two : ∀ u : Fin n,
    ((List.finRange n).filter (fun v => treeAdj u v)).length ≠ 2
  rot : Fin n → List (Fin n)
  rot_nodup : ∀ u : Fin n, (rot u).Nodup
  rot_mem_iff : ∀ u v : Fin n, v ∈ rot u ↔ treeAdj u v = true
  facialWalk : Fin (2 * (n - 1)) → Fin n × Fin n
  facialWalk_inj : Function.Injective facialWalk
  facialWalk_edges : ∀ t : Fin (2 * (n - 1)), treeAdj (facialWalk t).1 (facialWalk t).2 = true
  facialWalk_step : ∀ t : Fin (2 * (n - 1)),
    let nxt : Fin (2 * (n - 1)) :=
      ⟨(t.val + 1) % (2 * (n - 1)), Nat.mod_lt _ (by omega)⟩
    (facialWalk nxt).1 = (facialWalk t).2 ∧
    IsCyclicNext (rot (facialWalk t).2) (facialWalk t).1 (facialWalk nxt).2
  numLeaves : Nat
  numLeaves_ge_3 : numLeaves ≥ 3
  leafOrd : Fin numLeaves → Fin n
  leafOrd_inj : Function.Injective leafOrd
  leaves_exact : ∀ v : Fin n,
    ((List.finRange n).filter (fun u => treeAdj v u)).length = 1 ↔ ∃ i : Fin numLeaves, leafOrd i = v
  leafOrd_planar :
    ((List.finRange (2 * (n - 1))).filter (fun t =>
      ((List.finRange n).filter (fun u => treeAdj (facialWalk t).2 u)).length == 1)).map
        (fun t => (facialWalk t).2) =
    (List.finRange numLeaves).map leafOrd

/-- Adjacency of a Halin graph: tree edges union leaf-cycle edges. -/
def halinAdj {n : Nat} (G : HalinGraph n) (u v : Fin n) : Bool :=
  G.treeAdj u v ||
  (List.finRange G.numLeaves).any (fun i =>
    let nxt : Fin G.numLeaves := ⟨(i.val + 1) % G.numLeaves, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) G.numLeaves_ge_3)⟩
    (decide (G.leafOrd i = u ∧ G.leafOrd nxt = v)) ||
    (decide (G.leafOrd nxt = u ∧ G.leafOrd i = v)))

/-- `C` is a vertex cover of the Halin graph `G`. -/
def IsVertexCoverHalin {n : Nat} (G : HalinGraph n) (C : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, halinAdj G u v = true → u ∈ C ∨ v ∈ C

/-- A valid guard reconfiguration step in the eternal vertex cover game (all-guards-move model):
from vertex cover `C₁`, to defend an attacked edge `(u, v)`, every guard moves injectively along an
edge or stays, forming a new vertex cover `C₂`, with at least one guard moving across `(u, v)`. -/
def GuardReconfigStep {n : Nat} (G : HalinGraph n) (C₁ C₂ : Finset (Fin n)) (u v : Fin n) : Prop :=
  IsVertexCoverHalin G C₁ ∧ IsVertexCoverHalin G C₂ ∧
  ∃ move : Fin n → Fin n,
    (∀ x ∈ C₁, move x = x ∨ halinAdj G x (move x) = true) ∧
    (∀ x ∈ C₁, ∀ y ∈ C₁, move x = move y → x = y) ∧
    (∀ y : Fin n, y ∈ C₂ ↔ ∃ x ∈ C₁, move x = y) ∧
    ((u ∈ C₁ ∧ move u = v) ∨ (v ∈ C₁ ∧ move v = u))

/-- `G` has eternal vertex cover number `evc(G) ≤ k` iff there is a nonempty family `F` of vertex
covers of size at most `k` closed under defending every edge attack. -/
def HasEternalVCAtMost {n : Nat} (G : HalinGraph n) (k : Nat) : Prop :=
  ∃ F : Finset (Fin n) → Prop,
    (∃ C, F C) ∧
    (∀ C, F C → C.card ≤ k ∧ IsVertexCoverHalin G C) ∧
    (∀ C, F C → ∀ u v : Fin n, halinAdj G u v = true →
      ∃ C', F C' ∧ GuardReconfigStep G C C' u v)

/-- Canonical word-array encoding of `(G, k)`: `n`, `k`, then the full n x n adjacency matrix. -/
def encodeHalinQuery {n : Nat} (G : HalinGraph n) (k : Nat) : List Nat :=
  n :: k :: ((List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => if halinAdj G u v then 1 else 0)))

/-- The decision language of the eternal vertex cover number on Halin graphs:
`{(G, k) : evc(G) ≤ k}`. -/
def HalinEVCLang : List Nat → Prop :=
  fun code =>
    ∃ (n k : Nat) (G : HalinGraph n),
      code = encodeHalinQuery G k ∧ HasEternalVCAtMost G k

/-- Pairing of instance `x` and certificate `w` for the NP verifier. -/
def encodePair (x w : List Nat) : List Nat := [x.length, w.length] ++ x ++ w

/-- `L` is in NP in the Word-RAM verifier form: a fixed verifier program, polynomial time and
polynomial certificate length, halting on every input, accepting exactly the members of `L`. -/
def WordRAMInNP (L : List Nat → Prop) : Prop :=
  ∃ (ver : WordRAMProg) (c d cw dw : Nat), c ≥ 1 ∧ d ≥ 1 ∧ cw ≥ 1 ∧ dw ≥ 1 ∧
    (∀ inp : List Nat,
      (runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp).halted = true) ∧
    (∀ x : List Nat,
      L x ↔ ∃ w : List Nat, w.length ≤ cw * (x.length + 1) ^ dw ∧
        let inp := encodePair x w
        let st := runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp
        st.halted = true ∧ st.output = 1)

/-- Polynomial-time Word-RAM many-one reduction of `L₁` to `L₂`: a fixed reduction program computes,
in polynomial time, the length of the output and each of its words; `x ∈ L₁ ↔ (output) ∈ L₂`. -/
def WordRAMPolyReduces (L₁ L₂ : List Nat → Prop) : Prop :=
  ∃ (red : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    ∀ x : List Nat,
      let stLen := runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) (0 :: x)
      stLen.halted = true ∧
      stLen.output ≤ c * (x.length + 1) ^ d ∧
      let y := (List.range stLen.output).map (fun i =>
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).output)
      (∀ i < stLen.output,
        (runWordRAM (stdWordWidth (x.length + 1)) red (c * (x.length + 2) ^ d) ((i + 1) :: x)).halted = true) ∧
      (L₁ x ↔ L₂ y)

/-- **Goal** (Babu, Ghosal & Simoes, arXiv:2607.23155): computing the eternal vertex cover number
on Halin graphs is NP-hard — the decision language `HalinEVCLang = {(G, k) : evc(G) ≤ k}` is
NP-hard under polynomial-time Word-RAM many-one reductions: every language in NP reduces to it. -/
def Goal : Prop :=
  ∀ L : List Nat → Prop, WordRAMInNP L → WordRAMPolyReduces L HalinEVCLang

end Boundless.Problems.Curated.HalinEternalVertexCoverNPHard
