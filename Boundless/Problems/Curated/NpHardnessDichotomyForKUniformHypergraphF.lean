import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Embedding.Basic

/-!
# TC1090: NP-Hardness Dichotomy for k-Uniform Hypergraph F-Free Edge Deletion (k ≥ 3)

Primary sources:
  1. Lior Gishboliner, Yevgeny Levanzov, and Asaf Shapira,
     "Hardness of Hypergraph Edge Modification Problems",
     arXiv:2502.06045 (2025), Conjecture 1.3.
     URL: https://arxiv.org/abs/2502.06045
  2. "NP-Hardness of the H-Free Edge-Deletion Problem" (2026),
     arXiv:2609.09715 (resolving the `k = 2` graph case, leaving `3 ≤ k` open).
     URL: https://arxiv.org/abs/2609.09715

Problem summary:
  For a fixed `k`-uniform hypergraph `F`, the `F`-free edge-deletion problem asks whether a
  host `k`-uniform hypergraph `G` can be made `F`-free by deleting at most `t` hyperedges
  (equivalently, whether `G` contains an `F`-free subhypergraph with at least `|E(G)| - t`
  hyperedges). When `F` is a hypergraph matching (pairwise vertex-disjoint edges), the problem
  is solvable in polynomial time. Gishboliner, Levanzov, and Shapira (2025, Conjecture 1.3)
  conjecture that for every `k ≥ 3` and every `k`-uniform hypergraph `F` that is not a
  matching, the `F`-free edge-deletion problem is NP-hard.
-/

namespace DriveCurated.Batch208.TC1090

/-! ### Standalone One-Tape TM, NP, Karp Reductions, and NP-Hardness Prefix -/

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within the time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1)^k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Deterministic polynomial time (`P`). -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Nondeterministic polynomial time (`NP`). -/
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free encoding `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding, no trailing zero (`binary 0 = []`). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- `{⟨x, i⟩ : i < |f x|}`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- `{⟨x, i⟩ : bit i of f x is 1}`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-- Polynomial-time many-one (Karp) reducibility of `A` to `B`. -/
def KarpReduces (A B : Language) : Prop :=
  ∃ f, FP f ∧ ∀ x, A x ↔ B (f x)

/-- `B` is NP-hard under polynomial-time Karp reductions. -/
def NPHard (B : Language) : Prop :=
  ∀ A : Language, NP A → KarpReduces A B

/-! ### k-Uniform Hypergraphs, Matchings, and F-Free Edge Deletion -/

/-- A `k`-uniform hypergraph on `Fin n`, represented by a `Finset` of `k`-element subsets. -/
structure KHypergraph (k n : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ e ∈ edges, e.card = k

/-- `F` is a hypergraph matching iff distinct hyperedges in `F` are pairwise vertex-disjoint. -/
def IsHyperMatching {k m : ℕ} (F : KHypergraph k m) : Prop :=
  ∀ e₁ ∈ F.edges, ∀ e₂ ∈ F.edges, e₁ ≠ e₂ → Disjoint e₁ e₂

/-- Edge set `E` on `Fin n` contains an isomorphic copy (subhypergraph) of `F`. -/
def ContainsSubhypergraph {k m n : ℕ} (F : KHypergraph k m) (E : Finset (Finset (Fin n))) :
    Prop :=
  ∃ emb : Fin m ↪ Fin n, ∀ e ∈ F.edges, e.map emb ∈ E

/-- `G` can be made `F`-free by deleting at most `t` edges (`|R| ≤ t` and `G.edges \ R`
contains no copy of `F`). -/
def HasFRemovalLe {k m n : ℕ} (F : KHypergraph k m) (G : KHypergraph k n) (t : ℕ) : Prop :=
  ∃ R ⊆ G.edges, R.card ≤ t ∧ ¬ ContainsSubhypergraph F (G.edges \ R)

/-- Canonical list of all strictly increasing `k`-tuples over `Fin n`. -/
def allIncTuples : ℕ → (n : ℕ) → List (List (Fin n))
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, n + 1 =>
      (allIncTuples (k + 1) n).map (fun l => l.map Fin.castSucc) ++
        (allIncTuples k n).map (fun l => l.map Fin.castSucc ++ [Fin.last n])

/-- Canonical polynomial-size binary encoding of a `k`-uniform edge-deletion instance `(G, t)`. -/
def encodeKHyperInst {k n : ℕ} (G : KHypergraph k n) (t : ℕ) : List Bool :=
  pair (encodeNat n)
    (pair (binary t)
      ((allIncTuples k n).map (fun tup => decide (tup.toFinset ∈ G.edges))))

/-- Decision language for `F`-free hypergraph edge deletion:
instances `(G, t)` such that `G` becomes `F`-free after deleting at most `t` edges. -/
def RemFLeLang {k m : ℕ} (F : KHypergraph k m) : Language :=
  fun z => ∃ (n : ℕ) (G : KHypergraph k n) (t : ℕ),
    z = encodeKHyperInst G t ∧ HasFRemovalLe F G t

/--
**Open Problem (Gishboliner, Levanzov, and Shapira, 2025, arXiv:2502.06045, Conjecture 1.3)**:
For every `k ≥ 3` and every `k`-uniform hypergraph `F` that is not a matching, the `F`-free
edge-deletion problem `RemFLeLang F` is NP-hard.
(The `k = 2` graph case was resolved in September 2026 in arXiv:2609.09715, leaving `k ≥ 3`
as the open part of the conjecture.)
-/
def HypergraphEdgeDeletionNPHardnessConjecture : Prop :=
  ∀ (k m : ℕ) (F : KHypergraph k m), 3 ≤ k → ¬ IsHyperMatching F → NPHard (RemFLeLang F)

/-! ### Sanity Theorems -/

/-- Sanity check 1: an edgeless hypergraph is vacuously a matching. -/
theorem isHyperMatching_empty {k m : ℕ} (F : KHypergraph k m) (h : F.edges = ∅) :
    IsHyperMatching F := by
  intro e₁ he₁
  rw [h] at he₁
  exact False.elim (Finset.notMem_empty e₁ he₁)

/-- Sanity check 2: any hypergraph with at most one edge is a matching. -/
theorem isHyperMatching_singleton {k m : ℕ} (F : KHypergraph k m) (h : F.edges.card ≤ 1) :
    IsHyperMatching F := by
  intro e₁ he₁ e₂ he₂ hne
  exact absurd (Finset.card_le_one.mp h e₁ he₁ e₂ he₂) hne

/-- Sanity check 3: any non-matching hypergraph has at least two distinct edges. -/
theorem not_isHyperMatching_card_ge_two {k m : ℕ} (F : KHypergraph k m)
    (h : ¬ IsHyperMatching F) : 2 ≤ F.edges.card :=
  Nat.lt_of_not_ge fun hle => h (isHyperMatching_singleton F hle)

/-- Sanity check 4: deleting all edges of `G` destroys every copy of any nonempty pattern `F`. -/
theorem hasFRemovalLe_all_edges {k m n : ℕ} (F : KHypergraph k m) (G : KHypergraph k n)
    (hF : F.edges.Nonempty) : HasFRemovalLe F G G.edges.card := by
  refine ⟨G.edges, Finset.Subset.rfl, le_rfl, ?_⟩
  rintro ⟨emb, hemb⟩
  rcases hF with ⟨e, he⟩
  have hmem := hemb e he
  rw [Finset.sdiff_self] at hmem
  exact Finset.notMem_empty _ hmem

end DriveCurated.Batch208.TC1090
