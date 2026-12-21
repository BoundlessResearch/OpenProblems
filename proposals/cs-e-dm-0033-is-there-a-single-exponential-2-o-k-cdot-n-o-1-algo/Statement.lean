/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B130db-DB683): is there a
single-exponential `2^{O(k)} · n^{O(1)}` parameterized algorithm for Uniform Cluster Exclusive
Vertex Splitting (UCEVS) and Uniform Cluster Inclusive Vertex Splitting (UCIVS)?

Source: Ajinkya Gaikwad, Hitendra Kumar and Soumen Maity, "Parameterized Algorithms for Editing to
Uniform Cluster Graph" (arXiv:2404.10023v3, February 2025; FCT 2025), Section 1.1 & Section 6. They give
`k^{O(k)} · n^{O(1)} = 2^{O(k log k)} · n^{O(1)}` FPT algorithms and ask (Section 1.1) whether a `2^{O(k)} · n^{O(1)}`
(single-exponential) algorithm exists for UCEVS and UCIVS. This builds on Misra, Mittal, Saurabh
and Thakkar (ISAAC 2023).

What `Goal` states: there exists one uniform deterministic Word-RAM program (fixed before the
instance, halting on every input) and constants `c, d ≥ 1` such that on every graph-splitting
instance `(G, k)` the program runs within `c · 2^{ck} · (n+1)^d` steps and outputs nonzero iff the
instance is a YES-instance — separately for UCEVS and for UCIVS.

Modelling choices and the word-size FIX (carried into the README):
* WORD SIZE FIX. The supplied statement used a word size `w = Θ(log n)` (`Nat.log2(...) + 8`). A
  genuine `2^{O(k)}` algorithm must address `2^{O(k)}` memory cells and maintain a step counter of
  magnitude `2^{ck} · n^d`; with only `O(log n)`-bit words, addressable memory and register values
  cap at `poly(n)` and `maskWord` overflows, collapsing single-exponential FPT (for `k = ω(log n)`)
  to single-exponential *time + poly space*. The fix sets `w = d · log₂(|x|+n+k+2) + c · k + 8`,
  i.e. `Θ(log n + k)` with the coefficients taken from the algorithm's own constants `c, d`, so
  `2^{ck}` memory is addressable and the counter `c · 2^{ck} · (n+1)^d` is representable.
* `UCIVSYes`/`UCEVSYes` are defined inductively as "at most `k` (inclusive/exclusive) vertex splits
  reach a uniform cluster graph (a `P_3`-free regular graph)".
* The Word-RAM has indirect addressing and masked (mod `2^w`) arithmetic; the program is uniform
  and `c, d` are fixed before the instance.
* Distinct from CS-E-DM-0027 (bicluster-editing-with-vertex-splitting kernel) and CS-E-DM-0004
  (cluster LP integrality gap for correlation clustering).
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.UniformClusterVertexSplittingSingleExpFpt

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

/-- Initialize a `w`-bit Word-RAM with `w`-bit unsigned input words in `mem[0..inputWords.length-1]` and `inputWords.length` in `regs[0]`. -/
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

/-! ### Uniform cluster vertex splitting -/

/-- A finite simple undirected graph on `n` vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- A cluster graph (disjoint union of cliques): adjacency is transitive on distinct vertices. -/
def IsClusterGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → u ≠ w → G.adj u w = true

/-- Degree of a vertex. -/
def vertexDegree {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

/-- A uniform cluster graph: a cluster graph in which every vertex has the same degree
    (equivalently every clique has the same size). -/
def IsUniformClusterGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  IsClusterGraph G ∧ ∀ u v : Fin n, vertexDegree G u = vertexDegree G v

/-- One inclusive vertex split step (Gaikwad, Kumar & Maity, Def. 2): replace a vertex `v` by two
    non-adjacent copies `v.castSucc`, `Fin.last n` whose combined neighborhood equals `N_G(v)`,
    leaving all other edges unchanged. -/
def InclusiveSplitStep {n : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + 1)) : Prop :=
  ∃ v : Fin n,
    (∀ u w : Fin n, u ≠ v → w ≠ v → G'.adj u.castSucc w.castSucc = G.adj u w) ∧
    G'.adj v.castSucc (Fin.last n) = false ∧
    (∀ u : Fin n, u ≠ v →
      ((G'.adj v.castSucc u.castSucc = true ∨ G'.adj (Fin.last n) u.castSucc = true) ↔
        G.adj v u = true))

/-- One exclusive vertex split step (Def. 3): an inclusive split whose two copies have disjoint
    neighborhoods. -/
def ExclusiveSplitStep {n : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + 1)) : Prop :=
  ∃ v : Fin n,
    (∀ u w : Fin n, u ≠ v → w ≠ v → G'.adj u.castSucc w.castSucc = G.adj u w) ∧
    G'.adj v.castSucc (Fin.last n) = false ∧
    (∀ u : Fin n, u ≠ v →
      ((G'.adj v.castSucc u.castSucc = true ∨ G'.adj (Fin.last n) u.castSucc = true) ↔
        G.adj v u = true)) ∧
    (∀ u : Fin n, u ≠ v →
      ¬ (G'.adj v.castSucc u.castSucc = true ∧ G'.adj (Fin.last n) u.castSucc = true))

/-- `G` reaches a uniform cluster graph with at most `k` inclusive vertex splits (UCIVS YES). -/
inductive UCIVSYes : ∀ {n : Nat}, SimpleGraph n → Nat → Prop where
  | base {n : Nat} (G : SimpleGraph n) (k : Nat) :
      IsUniformClusterGraph G → UCIVSYes G k
  | step {n : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + 1)) (k : Nat) :
      InclusiveSplitStep G G' → UCIVSYes G' k → UCIVSYes G (k + 1)

/-- `G` reaches a uniform cluster graph with at most `k` exclusive vertex splits (UCEVS YES). -/
inductive UCEVSYes : ∀ {n : Nat}, SimpleGraph n → Nat → Prop where
  | base {n : Nat} (G : SimpleGraph n) (k : Nat) :
      IsUniformClusterGraph G → UCEVSYes G k
  | step {n : Nat} (G : SimpleGraph n) (G' : SimpleGraph (n + 1)) (k : Nat) :
      ExclusiveSplitStep G G' → UCEVSYes G' k → UCEVSYes G (k + 1)

/-- Canonical Word-RAM encoding of `(G, k)` as `[n, k, adj(0,0), ..., adj(n-1,n-1)]`. -/
def encodeGraphSplitInstance {n : Nat} (G : SimpleGraph n) (k : Nat) : List Nat :=
  [n, k] ++ (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => if G.adj i j then 1 else 0

/-- Existence of a single-exponential `2^{O(k)} · n^{O(1)}`-time deterministic Word-RAM algorithm
    (uniform, halting on every input) deciding a parameterized graph problem `Pred`.

    WORD-SIZE FIX: `w = d · log₂(|x|+n+k+2) + c · k + 8 = Θ(log n + k)`, with the coefficients
    taken from the algorithm's own constants `c, d`, so `2^{ck}` memory is addressable and the
    step counter `c · 2^{ck} · (n+1)^d` is representable. -/
def HasSingleExpWordRAMFPT (Pred : ∀ {n : Nat}, SimpleGraph n → Nat → Prop) : Prop :=
  ∃ (prog : WordRAMProg) (c d : Nat),
    c ≥ 1 ∧ d ≥ 1 ∧
    ∀ (n k : Nat) (G : SimpleGraph n),
      let x := encodeGraphSplitInstance G k
      let w := d * Nat.log2 (x.length + n + k + 2) + c * k + 8
      let T := c * (2 ^ (c * k)) * ((n + 1) ^ d)
      let st := runWordRAM w prog T x
      st.halted = true ∧ (Pred G k ↔ st.output ≠ 0)

/-- Is there a `2^{O(k)} · n^{O(1)}`-time algorithm for both UCEVS and UCIVS? -/
def Goal : Prop :=
  HasSingleExpWordRAMFPT UCEVSYes ∧ HasSingleExpWordRAMFPT UCIVSYes

end Boundless.Problems.Curated.UniformClusterVertexSplittingSingleExpFpt
