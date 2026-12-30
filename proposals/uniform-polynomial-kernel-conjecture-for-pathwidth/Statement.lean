import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# TC1197: Uniform Polynomial Kernel Conjecture for Pathwidth-eta Deletion

Primary source:
  Ahmed Ghazy, Jakob Greilhuber, Tim A. Hartmann, and Roohani Sharma,
  "Where Treewidth and Pathwidth Diverge: Towards a Uniform Kernel for Pathwidth-η Deletion",
  ESA 2026 (LIPIcs); arXiv:2608.09800v1 [cs.DS] (August 10, 2026),
  Abstract and Section 1 (`conj:uniform_kernel`, Conjecture 1.2).
  URL: https://arxiv.org/abs/2608.09800

Verbatim open quote (arXiv:2608.09800v1, Abstract & Section 1, Conjecture 1.2):
  "This leads us to conjecture that Pathwidth-η Deletion admits a uniform kernel
   when parameterizing by the solution size k."
  Conjecture 1.2:
  "There is a function g and a constant c such that for each η ≥ 0,
   Pathwidth-η Deletion has a kernel of size g(η) · k^c."

Formalization notes:
  - Re-formalized cleanly against arXiv:2608.09800v1 (§1, Conjecture 1.2) and self-contained
    against Mathlib `v4.36.0` (no local batch imports), fixing the fatal defect in Batch 235
    `Domain6_TheoryCS.lean`:
    Batch 235 omitted the multiplicative function `g : Nat → Nat` and forced a uniform size
    bound `n' ≤ c * (k + 1)^c` independent of `η`, which is false at `k = 0, η = c`
    since `K_{c+2}` (`pw = c + 1 > η`) is a NO-instance while every graph on `≤ c` vertices
    has pathwidth `≤ c - 1 < η` (a YES-instance).
  - Uses deterministic one-tape Turing machines (`TM`, `InFP`) with prefix-free binary
    encodings (`encodeInstance`) and `Finset (Fin n)` bags in `IsPathDecompDeleted`.
  - Sanity theorems prove on the triangle `K₃` that `HasPathwidthEtaDeletion K₃ 1 1` holds
    while `HasPathwidthEtaDeletion K₃ 0 1` fails.
-/

namespace DriveCurated.Batch235.TC1197

/-! ### Self-Contained Polynomial-Time Transducers (`TM`, `InFP`) -/

/-- Tape cell alphabet for deterministic Turing machines. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one cell after writing the scanned cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : Nat) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Deterministic one-tape Turing machine with distinct accept and reject states. -/
structure TM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Fin numStates → Cell → Instruction numStates

/-- Read consecutive binary output bits starting from the tape head until `.blank`. -/
def readCellBits : List Cell → List Bool
  | .bit b :: rest => b :: readCellBits rest
  | _ => []

/-- Execute `M` as a transducer for at most `fuel` steps, returning output bits upon reaching `accept`. -/
def runTMOut (M : TM) : Nat → Fin M.numStates → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some (readCellBits (t.head :: t.right))
      else if s = M.reject then none
      else
        let ins := M.step s t.head
        runTMOut M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- Polynomial time bound `c * (n + 1) ^ d + c`. -/
def polyBound (c d n : Nat) : Nat :=
  c * (n + 1) ^ d + c

/-- Function class `FP`: computable by a deterministic polynomial-time Turing machine. -/
def InFP (f : List Bool → List Bool) : Prop :=
  ∃ (c d : Nat) (M : TM), ∀ x : List Bool,
    runTMOut M (polyBound c d x.length) M.start (initTape x) = some (f x)

/-! ### Simple Graphs, Pathwidth-η Deletion, and Uniform Kernelization -/

/-- A finite undirected simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Canonical prefix-free binary encoding of a simple graph `G`. -/
def encodeGraph {n : Nat} (G : SimpleGraph n) : List Bool :=
  encodeNatPF n ++
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => G.adj u v)

/-- Canonical prefix-free binary encoding of a `Pathwidth-η Deletion` instance `(G, k)`. -/
def encodeInstance {n : Nat} (G : SimpleGraph n) (k : Nat) : List Bool :=
  encodeGraph G ++ encodeNatPF k

/-- A path decomposition of width at most `η` for the induced subgraph `G - S`
    (`arXiv:2608.09800v1`, §3.3, Definition 3.2). -/
structure PathDecompDeleted {n : Nat} (G : SimpleGraph n) (S : Finset (Fin n)) (η : Nat) where
  numBags : Nat
  bag : Fin numBags → Finset (Fin n)
  bagSize : ∀ i : Fin numBags, (bag i).card ≤ η + 1
  coverVertices : ∀ v : Fin n, v ∉ S → ∃ i : Fin numBags, v ∈ bag i
  coverEdges : ∀ u v : Fin n, u ∉ S → v ∉ S → G.adj u v = true →
    ∃ i : Fin numBags, u ∈ bag i ∧ v ∈ bag i
  contiguous : ∀ (v : Fin n) (i j l : Fin numBags),
    i.val ≤ j.val → j.val ≤ l.val → v ∈ bag i → v ∈ bag l → v ∈ bag j

/-- Decision predicate for `Pathwidth-η Deletion`: `G` has a modulator `S` of size at most
    `k` such that `pw(G - S) ≤ η`. -/
def HasPathwidthEtaDeletion {n : Nat} (G : SimpleGraph n) (η k : Nat) : Prop :=
  ∃ S : Finset (Fin n),
    S.card ≤ k ∧ Nonempty (PathDecompDeleted G S η)

/--
**Conjecture 1.2 of Ghazy, Greilhuber, Hartmann, and Sharma (`arXiv:2608.09800v1`, §1)**:
There exist a universal constant `c ≥ 1` and a function `g : Nat → Nat` such that for
every `η ≥ 0`, `Pathwidth-η Deletion` parameterized by solution size `k` admits a
polynomial-time kernelization `K ∈ FP` mapping every instance `(G, k)` to an equivalent
instance `(G', k')` of size at most `g η * (k + 1) ^ c` (with `n', k' ≤ g η * (k + 1) ^ c`).
-/
def UniformKernelConjecture : Prop :=
  ∃ (c : Nat) (g : Nat → Nat), c ≥ 1 ∧
    ∀ η : Nat,
      ∃ K : List Bool → List Bool,
        InFP K ∧
        ∀ (n k : Nat) (G : SimpleGraph n),
          ∃ (n' k' : Nat) (G' : SimpleGraph n'),
            K (encodeInstance G k) = encodeInstance G' k' ∧
            n' ≤ g η * (k + 1) ^ c ∧
            k' ≤ g η * (k + 1) ^ c ∧
            (HasPathwidthEtaDeletion G η k ↔ HasPathwidthEtaDeletion G' η k')

/-! ### Sanity Checks (`K₃`) -/

/-- The complete graph `K₃` on `3` vertices. -/
private def completeGraph3 : SimpleGraph 3 where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  loopless u := by simp

private lemma two_mem_le_card {α : Type} [DecidableEq α] {S : Finset α} {u v : α}
    (hne : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) : 2 ≤ S.card := by
  have hsub : insert u {v} ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  have hcard : (insert u {v} : Finset α).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

/-- Sanity check 1: `(K₃, 1)` is a YES-instance of `Pathwidth-1 Deletion`. -/
theorem tc1197_sanity_k3_yes : HasPathwidthEtaDeletion completeGraph3 1 1 := by
  refine ⟨({(⟨0, by decide⟩ : Fin 3)} : Finset (Fin 3)), by decide, ⟨1, fun _ => ({(⟨1, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3)} : Finset (Fin 3)), ?_, ?_, ?_, ?_⟩⟩
  · intro _; decide
  · intro v hv
    refine ⟨⟨0, by decide⟩, ?_⟩
    fin_cases v
    · exact absurd (Finset.mem_singleton_self _) hv
    · decide
    · decide
  · intro u v hu hv _
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · fin_cases u
      · exact absurd (Finset.mem_singleton_self _) hu
      · decide
      · decide
    · fin_cases v
      · exact absurd (Finset.mem_singleton_self _) hv
      · decide
      · decide
  · intro v i j l _ _ hi _
    fin_cases i; fin_cases j; fin_cases l
    exact hi

/-- Sanity check 2: `(K₃, 1)` is a NO-instance of `Pathwidth-0 Deletion` (since deleting at
    most one vertex leaves at least one edge, requiring a bag of size at least `2 > 0 + 1`). -/
theorem tc1197_sanity_k3_no : ¬ HasPathwidthEtaDeletion completeGraph3 0 1 := by
  rintro ⟨S, hS, ⟨⟨numBags, bag, hSize, _, hCov, _⟩⟩⟩
  by_cases h0 : (⟨0, by decide⟩ : Fin 3) ∈ S
  · by_cases h1 : (⟨1, by decide⟩ : Fin 3) ∈ S
    · have := two_mem_le_card (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩) h0 h1
      omega
    · by_cases h2 : (⟨2, by decide⟩ : Fin 3) ∈ S
      · have := two_mem_le_card (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) h0 h2
        omega
      · obtain ⟨i, hi1, hi2⟩ := hCov ⟨1, by decide⟩ ⟨2, by decide⟩ h1 h2 (by decide)
        have h2c := two_mem_le_card (by decide : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) hi1 hi2
        have hb := hSize i
        omega
  · by_cases h1 : (⟨1, by decide⟩ : Fin 3) ∈ S
    · by_cases h2 : (⟨2, by decide⟩ : Fin 3) ∈ S
      · have := two_mem_le_card (by decide : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) h1 h2
        omega
      · obtain ⟨i, hi0, hi2⟩ := hCov ⟨0, by decide⟩ ⟨2, by decide⟩ h0 h2 (by decide)
        have h2c := two_mem_le_card (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩) hi0 hi2
        have hb := hSize i
        omega
    · obtain ⟨i, hi0, hi1⟩ := hCov ⟨0, by decide⟩ ⟨1, by decide⟩ h0 h1 (by decide)
      have h2c := two_mem_le_card (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩) hi0 hi1
      have hb := hSize i
      omega

end DriveCurated.Batch235.TC1197
