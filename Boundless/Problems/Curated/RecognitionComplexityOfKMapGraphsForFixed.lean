import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CG612: Complexity of Recognizing `k`-Map Graphs for `k ≥ 5`

Primary source:
  Patrizio Angelini, Michael A. Bekos, Giordano Da Lozzo, Martin Gronemann,
  Fabrizio Montecchiani, and Alessandra Tappini,
  "Recognizing Map Graphs of Bounded Treewidth",
  SWAT 2022 (LIPIcs Vol. 227) / Algorithmica 86(2):613-637 (2024) / arXiv:2206.14898v1,
  Abstract, Section 1 ("Introduction"), Section 2 (Property 1), and Section 6 ("Conclusions").
  URL: https://arxiv.org/abs/2206.14898

Verbatim open quotes (`main-arxiv.tex`):
  - Abstract (L82): "In fact, while the largest clique in a $k$-map graph is $\lfloor 3k/2 \rfloor$,
    the recognition of $k$-map graphs is still open for any fixed $k \ge 5$."
  - Section 1 (L102): "Notably, a polynomial-time recognition algorithm for the family of
    (general or hole-free) $k$-map graphs with $k>4$ is still missing."
  - Section 6 (L602): "We finally recall that the complexity of recognizing (hole-free)
    $k$-map graphs is open for any fixed $k \ge 5$."
  Next sentence (Section 6, L602):
    "A natural step in this direction is hence studying the complexity of recognizing
    (hole-free) $5$-map graphs."

Formalization notes:
  - Uses a self-contained deterministic one-tape Turing machine model (`TM`, `P`, `polyBound`)
    and canonical prefix-free binary graph encoding `encodeGraph` (`O(n^2)` bits).
  - By Chen, Grigni, and Papadimitriou (J. ACM 2002) and Property 1 of `arXiv:2206.14898v1`,
    a finite simple graph `G = (V, E)` is a `k`-map graph if and only if it admits a planar
    simple bipartite witness graph `W = (V ⊔ I, A)` such that `W²[V] = G` and every
    intersection vertex `w ∈ I` has degree at most `k`.
  - By Fáry's theorem (1948) and stereographic projection, planarity of any finite simple
    bipartite graph `W` (connected or disconnected) is equivalent to admitting an injective
    straight-line planar drawing `IsPlanarBipartiteDrawing` in `ℝ × ℝ` where no vertex lies
    on a non-incident edge segment and distinct edges intersect only at shared endpoints.
  - Fixes Batch 208 `GraphicsMultimedia.lean` (`OpenProblem_CG612_KMapGraphRecognition`),
    which decoupled `PolyTimeGraphDecider.decide` from `steps` (`trivially_true` via `steps := 0`)
    and used connected regions in `ℝ²` rather than closed-disk maps / planar bipartite witnesses.
  - Sanity theorem `cg612_sanity_K5_is_5map` proves that `K₅` is a `5`-map graph via an
    explicit `K_{1,5}` star witness in `ℝ²`.
-/

namespace DriveCurated.Batch208.CG612

/-! ### Self-Contained Deterministic Turing Machine Model (`P`) -/

abbrev Language := List Bool → Prop
abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
      match m state tape.right.head?.join (choose fuel) with
      | .accept => true
      | .reject => false
      | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Deterministic polynomial time (`P`). -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Self-delimiting prefix-free binary encoding of a natural number. -/
def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-! ### Simple Graphs, Planar Bipartite Witnesses, and `k`-Map Graphs -/

/-- Simple undirected graph on `n` vertices represented by a symmetric loopless matrix. -/
structure BoolGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Canonical prefix-free binary encoding of a simple graph `(n, G)`. -/
def encodeGraph {n : Nat} (G : BoolGraph n) : List Bool :=
  encodeNatPF n ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => G.adj i j)

/-- Simple bipartite witness graph `W = (V ⊔ I, A)` with real part `Fin nV` and
intersection part `Fin nI`. -/
structure BipartiteWitness (nV : Nat) where
  nI : Nat
  adj : Fin nV → Fin nI → Bool

/-- Degree of intersection vertex `w` in `W`. -/
def interDeg {nV : Nat} (W : BipartiteWitness nV) (w : Fin W.nI) : Nat :=
  ((List.finRange nV).filter (fun v => W.adj v w)).length

/-- `W` is a combinatorial `k`-witness of `G` iff every intersection vertex `w` has
degree at most `k` and `W²[V] = G`. -/
def WitnessFor {nV : Nat} (k : Nat) (G : BoolGraph nV) (W : BipartiteWitness nV) : Prop :=
  (∀ w : Fin W.nI, interDeg W w ≤ k) ∧
  (∀ u v : Fin nV, u ≠ v →
    (G.adj u v = true ↔ ∃ w : Fin W.nI, W.adj u w = true ∧ W.adj v w = true))

/-- Closed straight-line segment `[A, B]` in `ℝ²`. -/
def OnSegment (A B q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2))

/-- A straight-line planar embedding of simple bipartite witness `W` in `ℝ²`: all vertices
are placed distinctly, no vertex lies on a non-incident edge segment, and distinct edges
intersect only at a shared endpoint. By Fáry's theorem, this holds iff `W` is planar. -/
def IsPlanarBipartiteDrawing {nV : Nat} (W : BipartiteWitness nV)
    (posV : Fin nV → ℝ × ℝ) (posI : Fin W.nI → ℝ × ℝ) : Prop :=
  (∀ u₁ u₂ : Fin nV, u₁ ≠ u₂ → posV u₁ ≠ posV u₂) ∧
  (∀ w₁ w₂ : Fin W.nI, w₁ ≠ w₂ → posI w₁ ≠ posI w₂) ∧
  (∀ (u : Fin nV) (w : Fin W.nI), posV u ≠ posI w) ∧
  (∀ (v : Fin nV) (w : Fin W.nI), W.adj v w = true →
    ∀ v' : Fin nV, OnSegment (posV v) (posI w) (posV v') → v' = v) ∧
  (∀ (v : Fin nV) (w : Fin W.nI), W.adj v w = true →
    ∀ w' : Fin W.nI, OnSegment (posV v) (posI w) (posI w') → w' = w) ∧
  (∀ v₁ v₂ : Fin nV, ∀ w₁ w₂ : Fin W.nI,
    W.adj v₁ w₁ = true → W.adj v₂ w₂ = true → (v₁, w₁) ≠ (v₂, w₂) →
    ∀ q : ℝ × ℝ,
      OnSegment (posV v₁) (posI w₁) q →
      OnSegment (posV v₂) (posI w₂) q →
      (q = posV v₁ ∨ q = posI w₁) ∧ (q = posV v₂ ∨ q = posI w₂))

/-- `G` is a `k`-map graph (Chen–Grigni–Papadimitriou 2002 / Angelini et al. Property 1). -/
def IsKMapGraph {nV : Nat} (G : BoolGraph nV) (k : Nat) : Prop :=
  ∃ W : BipartiteWitness nV,
    WitnessFor k G W ∧ ∃ posV posI, IsPlanarBipartiteDrawing W posV posI

/-- Decision language of `k`-map graphs. -/
def KMapGraphLang (k : Nat) : Language :=
  fun bs => ∃ (nV : Nat) (G : BoolGraph nV), encodeGraph G = bs ∧ IsKMapGraph G k

/--
**Open Problem CG612** (Angelini, Bekos, Da Lozzo, Gronemann, Montecchiani, and Tappini,
SWAT 2022 / *Algorithmica* 2024, `arXiv:2206.14898v1`, Abstract, Sec. 1, Sec. 6):
For every fixed `k ≥ 5`, can `k`-map graphs be recognized in deterministic polynomial time?
-/
def KMapGraphRecognitionInP : Prop :=
  ∀ k : Nat, 5 ≤ k → P (KMapGraphLang k)

/-! ### Sanity Witness: `K₅` Is a `5`-Map Graph via a Planar `K_{1,5}` Star Witness -/

private theorem decide_ne_symm {n : Nat} (u v : Fin n) :
    decide (u ≠ v) = decide (v ≠ u) := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := fun e => h e.symm
    simp [h, h']

private def K5Graph : BoolGraph 5 where
  adj u v := decide (u ≠ v)
  loopless v := by simp
  symm u v := decide_ne_symm u v

private def k5Witness : BipartiteWitness 5 where
  nI := 1
  adj _ _ := true

private def k5PosV : Fin 5 → ℝ × ℝ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (1, 1)

private def k5PosI : Fin 1 → ℝ × ℝ := fun _ => (0, 0)

private theorem fin1_eq (w : Fin 1) : w = 0 := by
  rcases w with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | _ + 1 => exfalso; omega

private theorem fin5_eq (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5 => exfalso; omega

/-- Sanity check: the non-planar clique `K₅` is a `5`-map graph, witnessed by a
straight-line planar embedding of the `5`-star `K_{1,5}` centered at `(0, 0)`. -/
theorem cg612_sanity_K5_is_5map : IsKMapGraph K5Graph 5 := by
  refine ⟨k5Witness, ⟨?_, ?_⟩, k5PosV, k5PosI, ?_⟩
  · intro w
    rcases fin1_eq w with rfl
    change ((List.finRange 5).filter (fun _ => true)).length ≤ 5
    decide
  · intro u v huv
    constructor
    · intro _
      exact ⟨⟨0, by decide⟩, rfl, rfl⟩
    · intro _
      exact decide_eq_true huv
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u₁ u₂ hne heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      rcases fin5_eq u₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_eq u₂ with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (dsimp only [k5PosV] at hx hy; linarith)
    · intro w₁ w₂ hne
      rcases fin1_eq w₁ with rfl
      rcases fin1_eq w₂ with rfl
      exact absurd rfl hne
    · intro u w heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      rcases fin5_eq u with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [k5PosV, k5PosI] at hx hy; linarith)
    · intro v w _ v' ⟨t, ht0, ht1, hq⟩
      rcases fin1_eq w with rfl
      have hx := congrArg Prod.fst hq
      have hy := congrArg Prod.snd hq
      rcases fin5_eq v with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_eq v' with rfl | rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | (dsimp only [k5PosV, k5PosI] at hx hy; linarith)
    · intro v w _ w' _
      rcases fin1_eq w with rfl
      exact fin1_eq w'
    · intro v₁ v₂ w₁ w₂ _ _ hne q ⟨t₁, ht10, ht11, hq₁⟩ ⟨t₂, ht20, ht21, hq₂⟩
      rcases fin1_eq w₁ with rfl
      rcases fin1_eq w₂ with rfl
      have hvne : v₁ ≠ v₂ := fun h => hne (by subst h; rfl)
      have hx1 := congrArg Prod.fst hq₁
      have hy1 := congrArg Prod.snd hq₁
      have hx2 := congrArg Prod.fst hq₂
      have hy2 := congrArg Prod.snd hq₂
      have hq0 : q = (0, 0) := by
        refine Prod.ext ?_ ?_
        · rcases fin5_eq v₁ with rfl | rfl | rfl | rfl | rfl <;>
            rcases fin5_eq v₂ with rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hvne
            | (dsimp only [k5PosV, k5PosI] at hx1 hy1 hx2 hy2; linarith)
        · rcases fin5_eq v₁ with rfl | rfl | rfl | rfl | rfl <;>
            rcases fin5_eq v₂ with rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hvne
            | (dsimp only [k5PosV, k5PosI] at hx1 hy1 hx2 hy2; linarith)
      exact ⟨Or.inr hq0, Or.inr hq0⟩

end DriveCurated.Batch208.CG612
