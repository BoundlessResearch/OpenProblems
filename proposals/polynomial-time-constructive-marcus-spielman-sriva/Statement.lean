import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1101: Polynomial-Time Constructive Marcus-Spielman-Srivastava Spectral Graph Partitioning

Primary source:
  Surya Teja Gavva and Peng Zhang,
  "Efficient Algorithms for Partitioning Circulant Graphs with Optimal Spectral Approximation",
  arXiv:2509.11382v1 [math.CO] (September 14, 2025), Abstract & Section 1 (Theorem 1.1).
  URL: https://arxiv.org/abs/2509.11382

Verbatim open quote (Abstract):
  "For any undirected graph G = (V, E) with a maximum edge effective resistance at most \alpha,
  there exists a partition of its edge set E into E_1 \cup E_2 such that the two edge-induced
  subgraphs of G spectrally approximates (1/2)G with a relative error O(\sqrt{\alpha}).
  However, the proof of this theorem is non-constructive. It remains an open question whether
  such a partition can be found in polynomial time, even for special classes of graphs."

Formalization notes:
  - Standalone deterministic one-tape Turing-machine complexity prefix (`P`, `FP`, `encodeGraph`)
    binding the constructive partitioning algorithm directly to a bitstring output mask of
    length `n * n` decoded via `decodeEdgePartition` (zero free functions).
  - `laplacianQuadForm g x = ∑_{u < v, g u v} (x u - x v)^2` models the exact variational
    Laplacian quadratic form on `x : Fin n → ℝ`.
  - `MaxEffectiveResistanceAtMost g α` captures `R_eff(G, u, v) ≤ α` for all edges `(u, v)`
    via the exact electrical-energy variational characterization
    `(x u - x v)^2 ≤ α * laplacianQuadForm g x` for all `x : Fin n → ℝ`.
  - Sanity theorems prove `subgraphByColor_simple`, `laplacianQuadForm_partition_add`,
    `k2Graph_quadForm_pos` (strict positivity on non-constant vectors on `K₂`),
    `k2Graph_maxEffectiveResistance` (`α = 1` on `K₂`), and `k3Graph_maxEffectiveResistance`
    (`α = 2 / 3` on `K₃`).
-/

namespace DriveCurated.Batch211.TC1101

/-! ### Standalone Turing-Machine Complexity Prefix (`FP`) -/

/-- Languages over `{false, true}*`. -/
abbrev Language := List Bool → Prop

/-- Tape cell alphabet (`none` is blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head and from the head onward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the symbol under the tape head (`none` if blank). -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Halt or write, transition state, and move. -/
inductive Instruction (q : ℕ) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Finite-state transition table with `q + 1` control states. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Execute a TM with fuel and choice stream. -/
def runTM {q : ℕ} (m : Table q) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state (readHead tape) (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => runTM m choose fuel next (move tape write dir)

/-- Initial tape holding input `x`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within time bound `T` (`branching = false` for deterministic). -/
def TimeRecognized (branching : Bool) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ x,
    L x ↔ ∃ choices : ℕ → Bool,
      runTM m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Complexity class `P`. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free natural encoding `1^k 0`. -/
def encodeNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding without trailing zeros. -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Language `{⟨x, i⟩ : i < |f x|}`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- Language `{⟨x, i⟩ : bit i of f x is true}`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ### Graphs, Edge Bipartitions, Laplacian Quadratic Forms, and Effective Resistance -/

/-- Adjacency matrix representation of a graph on `n` vertices. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- Simple undirected graph: loopless and symmetric. -/
def Simple {n : ℕ} (g : Graph n) : Prop :=
  (∀ v : Fin n, g v v = false) ∧ ∀ u v : Fin n, g u v = g v u

/-- Canonical bitstring encoding `encodeNat n` followed by the `n × n` adjacency matrix row
by row. -/
def encodeGraph {n : ℕ} (g : Graph n) : List Bool :=
  encodeNat n ++ (List.finRange n).flatMap fun i => (List.finRange n).map fun j => g i j

/-- Validity of an `n * n` output bitstring representing a symmetric edge bipartition mask. -/
def IsValidEdgePartition (n : ℕ) (bits : List Bool) : Prop :=
  bits.length = n * n ∧
  ∀ u v : Fin n, bits.getD (u.val * n + v.val) false = bits.getD (v.val * n + u.val) false

/-- Decode an `n * n` bitstring into an edge color predicate `Fin n → Fin n → Bool`. -/
def decodeEdgePartition (n : ℕ) (bits : List Bool) : Fin n → Fin n → Bool :=
  fun u v => bits.getD (u.val * n + v.val) false

/-- Edge-induced subgraph selecting edges whose bipartition color matches `target`. -/
def subgraphByColor {n : ℕ} (g : Graph n) (color : Fin n → Fin n → Bool)
    (target : Bool) : Graph n :=
  fun u v => g u v && (color u v == target)

/-- Exact real Laplacian quadratic form `x^⊤ L_g x = ∑_{u < v, g u v} (x u - x v)^2`. -/
def laplacianQuadForm {n : ℕ} (g : Graph n) (x : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u.val < v.val ∧ g u v = true then (x u - x v) ^ 2 else 0

/-- Variational electrical-energy characterization of maximum edge effective resistance
`max_{(u, v) ∈ E} R_eff(G, u, v) ≤ α`: every unit potential drop across an edge `(u, v)`
requires Laplacian energy at least `(x u - x v)^2 / α`. -/
def MaxEffectiveResistanceAtMost {n : ℕ} (g : Graph n) (α : ℝ) : Prop :=
  ∀ u v : Fin n, g u v = true →
    ∀ x : Fin n → ℝ, (x u - x v) ^ 2 ≤ α * laplacianQuadForm g x

/--
**Gavva–Zhang Constructive MSS Spectral Partitioning Problem** (`arXiv:2509.11382`, Abstract &
Section 1):
Does there exist a universal constant `C > 0` and a polynomial-time computable function `alg`
(`FP alg`) that, given the canonical encoding `encodeGraph g` of any simple undirected graph `g`
on `n ≥ 2` vertices whose maximum edge effective resistance is at most `α > 0`, outputs a
valid symmetric edge bipartition `E = E₁ ⊔ E₂` satisfying
`|L_{G_i}(x) - (1/2) L_G(x)| ≤ C * √α * L_G(x)` for all `x : Fin n → ℝ` and `i ∈ {1, 2}`?
-/
def ConstructiveMSSSpectralPartition : Prop :=
  ∃ (C : ℝ) (alg : List Bool → List Bool),
    0 < C ∧ FP alg ∧
    ∀ (n : ℕ) (g : Graph n) (α : ℝ),
      2 ≤ n → Simple g → 0 < α → MaxEffectiveResistanceAtMost g α →
      let bits := alg (encodeGraph g)
      IsValidEdgePartition n bits ∧
      let color := decodeEdgePartition n bits
      ∀ x : Fin n → ℝ,
        |laplacianQuadForm (subgraphByColor g color true) x -
          (1 / 2 : ℝ) * laplacianQuadForm g x| ≤ C * Real.sqrt α * laplacianQuadForm g x ∧
        |laplacianQuadForm (subgraphByColor g color false) x -
          (1 / 2 : ℝ) * laplacianQuadForm g x| ≤ C * Real.sqrt α * laplacianQuadForm g x

/-! ### Sanity Theorems -/

/-- Sanity check 1: if `g` is simple and `color` is symmetric, both bipartition subgraphs are
simple. -/
theorem subgraphByColor_simple {n : ℕ} (g : Graph n) (hg : Simple g)
    (color : Fin n → Fin n → Bool) (hcol : ∀ u v, color u v = color v u) (target : Bool) :
    Simple (subgraphByColor g color target) := by
  refine ⟨fun v => ?_, fun u v => ?_⟩
  · simp [subgraphByColor, hg.1 v]
  · simp [subgraphByColor, hg.2 u v, hcol u v]

/-- Sanity check 2: the Laplacian quadratic forms of the two bipartition subgraphs sum identically
to `laplacianQuadForm g x`. -/
theorem laplacianQuadForm_partition_add {n : ℕ} (g : Graph n)
    (color : Fin n → Fin n → Bool) (x : Fin n → ℝ) :
    laplacianQuadForm (subgraphByColor g color true) x +
      laplacianQuadForm (subgraphByColor g color false) x = laplacianQuadForm g x := by
  rw [laplacianQuadForm, laplacianQuadForm, laplacianQuadForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hlt : u.val < v.val <;> by_cases hg : g u v = true <;> cases hc : color u v <;>
    simp [subgraphByColor, hlt, hg, hc]

/-- Complete graph `K₂` on 2 vertices (single edge `{0, 1}`). -/
def k2Graph : Graph 2 := fun u v => decide (u ≠ v)

/-- Complete graph `K₃` on 3 vertices. -/
def k3Graph : Graph 3 := fun u v => decide (u ≠ v)

/-- Sanity check 3: `K₂` has Laplacian quadratic form `(x 0 - x 1)^2`, strictly positive on every
non-constant potential vector `x`. -/
theorem k2Graph_quadForm (x : Fin 2 → ℝ) :
    laplacianQuadForm k2Graph x = (x 0 - x 1) ^ 2 := by
  rw [laplacianQuadForm, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, k2Graph]

theorem k2Graph_quadForm_pos (x : Fin 2 → ℝ) (hx : x 0 ≠ x 1) :
    0 < laplacianQuadForm k2Graph x := by
  rw [k2Graph_quadForm]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hx)

/-- Sanity check 4: `K₂` is simple and has maximum edge effective resistance at most `1`. -/
theorem k2Graph_simple_and_effRes :
    Simple k2Graph ∧ MaxEffectiveResistanceAtMost k2Graph 1 := by
  refine ⟨⟨by decide, by decide⟩, fun u v h x => ?_⟩
  rw [k2Graph_quadForm]
  have hu : u = 0 ∨ u = 1 := by
    rcases (by omega : u.val = 0 ∨ u.val = 1) with hu0 | hu1
    · left; exact Fin.ext hu0
    · right; exact Fin.ext (hu1.trans (by decide : 1 = (1 : Fin 2).val))
  have hv : v = 0 ∨ v = 1 := by
    rcases (by omega : v.val = 0 ∨ v.val = 1) with hv0 | hv1
    · left; exact Fin.ext hv0
    · right; exact Fin.ext (hv1.trans (by decide : 1 = (1 : Fin 2).val))
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd h (by decide)
  · linarith
  · have hid : (x 1 - x 0) ^ 2 = (x 0 - x 1) ^ 2 := by ring
    linarith
  · exact absurd h (by decide)

/-- Sanity check 5: `K₃` is simple and has maximum edge effective resistance at most `2 / 3`. -/
theorem k3Graph_quadForm (x : Fin 3 → ℝ) :
    laplacianQuadForm k3Graph x =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
  rw [laplacianQuadForm, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, k3Graph]

theorem k3Graph_simple_and_effRes :
    Simple k3Graph ∧ MaxEffectiveResistanceAtMost k3Graph (2 / 3) := by
  refine ⟨⟨by decide, by decide⟩, fun u v h x => ?_⟩
  rw [k3Graph_quadForm]
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ u.val = 2) with hu0 | hu1 | hu2
    · left; exact Fin.ext hu0
    · right; left; exact Fin.ext (hu1.trans (by decide : 1 = (1 : Fin 3).val))
    · right; right; exact Fin.ext (hu2.trans (by decide : 2 = (2 : Fin 3).val))
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
    rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ v.val = 2) with hv0 | hv1 | hv2
    · left; exact Fin.ext hv0
    · right; left; exact Fin.ext (hv1.trans (by decide : 1 = (1 : Fin 3).val))
    · right; right; exact Fin.ext (hv2.trans (by decide : 2 = (2 : Fin 3).val))
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd h (by decide)
  · have hid : (x 0 - x 1) ^ 2 + (1 / 3 : ℝ) * (x 0 + x 1 - 2 * x 2) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 0 + x 1 - 2 * x 2) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hid : (x 0 - x 2) ^ 2 + (1 / 3 : ℝ) * (x 0 + x 2 - 2 * x 1) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 0 + x 2 - 2 * x 1) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hid : (x 1 - x 0) ^ 2 + (1 / 3 : ℝ) * (x 0 + x 1 - 2 * x 2) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 0 + x 1 - 2 * x 2) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · exact absurd h (by decide)
  · have hid : (x 1 - x 2) ^ 2 + (1 / 3 : ℝ) * (x 1 + x 2 - 2 * x 0) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 1 + x 2 - 2 * x 0) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hid : (x 2 - x 0) ^ 2 + (1 / 3 : ℝ) * (x 0 + x 2 - 2 * x 1) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 0 + x 2 - 2 * x 1) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · have hid : (x 2 - x 1) ^ 2 + (1 / 3 : ℝ) * (x 1 + x 2 - 2 * x 0) ^ 2 =
        (2 / 3 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) * (x 1 + x 2 - 2 * x 0) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · exact absurd h (by decide)

end DriveCurated.Batch211.TC1101
