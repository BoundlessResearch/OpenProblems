import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Open Problem CS-F-ALG-0058: Approximating Metric Steiner Tree Below ln 4

## Problem Statement
Given a finite metric space `(V, w)` (represented by a complete edge-weighted graph on `Fin n`
with rational metric weights `w : Fin n -> Fin n -> Rat`) and a non-empty set of terminals
`R subseteq V`, the metric Steiner tree problem asks for a minimum-weight tree `T` spanning a
vertex subset `V_T supseteq R`.

Does there exist a fixed constant `delta > 0` and a deterministic polynomial-time algorithm
that computes a Steiner tree of weight at most `(ln 4 - delta) * OPT` on every metric Steiner
tree instance?

## References
- Jaroslaw Byrka, Fabrizio Grandoni, Thomas Rothvoss, and Laura Sanita,
  *Steiner Tree Approximation via Iterative Randomized Rounding*,
  Journal of the ACM 60(1), Article 6 (2013; STOC 2010).
- Vera Traub and Rico Zenklusen,
  *Local Search for Weighted Tree Augmentation and Steiner Tree*,
  arXiv:2107.07403 (2021).
- Miroslav Chlebik and Janka Chlebikova,
  *The Steiner Tree Problem on Graphs: Inapproximability Results*,
  Theoretical Computer Science 406(3), 207-214 (2008).
- Ali Civril,
  *Improved Inapproximability Results for Steiner Tree via Long Code Based Reductions*,
  arXiv:1702.02882 (revised 2026).
-/

namespace Boundless.Curated.CS_F_ALG_0058

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Self-delimiting binary encoding of a rational number `(num, den)` with sign bit. -/
def encodeRat (q : ℚ) : List Bool :=
  (q.num < 0) :: (encodeNat q.num.natAbs ++ encodeNat q.den)

/-- Canonical binary encoding of a metric Steiner tree instance `(n, w, R)`. -/
def encodeInstance (n : ℕ) (w : Fin n → Fin n → ℚ) (R : Finset (Fin n)) : List Bool :=
  let vertices := List.finRange n
  let weightBits := vertices.flatMap fun u => vertices.flatMap fun v => encodeRat (w u v)
  let termBits := vertices.map fun v => decide (v ∈ R)
  encodeNat n ++ weightBits ++ delimitBits termBits

/-- Canonical binary encoding of a Steiner tree `(V_T, adj)` on `Fin n`. -/
def encodeTree (n : ℕ) (V_T : Finset (Fin n)) (adj : Fin n → Fin n → Bool) : List Bool :=
  let vertices := List.finRange n
  let vertBits := vertices.map fun v => decide (v ∈ V_T)
  let adjBits := vertices.flatMap fun u => vertices.map fun v => adj u v
  encodeNat n ++ delimitBits vertBits ++ delimitBits adjBits

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, and halting state `1` (requiring `2 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  two_le : 2 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.two_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (halts once in state `1`). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 then cfg
  else
    let (q', sym', dir) := M.transition cfg.state (cfg.tape cfg.head)
    let tape' := fun i => if i = cfg.head then sym' else cfg.tape i
    let head' := match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    ⟨q', tape', head'⟩

/-- Configuration after `t` steps. -/
def DetTM.run (M : DetTM) (input : List Bool) : ℕ → TMConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Predicate stating that `M` halts on `input` within `bound` steps and leaves
the exact bitstring `out` on cells `0, ..., out.length - 1` followed by a blank cell. -/
def DetTM.haltsWithOutputWithin (M : DetTM) (input : List Bool) (bound : ℕ)
    (out : List Bool) : Prop :=
  let cfg := M.run input bound
  cfg.state.val = 1 ∧
  (∀ (i : ℕ) (h : i < out.length),
    cfg.tape (i : ℤ) = if out[i]'h then 2 else 1) ∧
  cfg.tape (out.length : ℤ) = 0

/-! ### Metric Steiner Tree Definitions -/

/-- `w` is a rational metric (pseudometric with non-negative symmetric weights satisfying
zero diagonal and the triangle inequality) on `Fin n`. -/
def isMetric (n : ℕ) (w : Fin n → Fin n → ℚ) : Prop :=
  (∀ u : Fin n, w u u = 0) ∧
  (∀ u v : Fin n, 0 ≤ w u v) ∧
  (∀ u v : Fin n, w u v = w v u) ∧
  (∀ u v z : Fin n, w u z ≤ w u v + w v z)

/-- Simple graph on `Fin n` determined by a symmetric irreflexive Boolean adjacency relation. -/
def toSimpleGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ adj u v = true ∧ adj v u = true
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

/-- `(V_T, adj)` is a valid Steiner tree for terminal set `R ⊆ Fin n`:
- `adj` is symmetric and irreflexive,
- `R ⊆ V_T`,
- every edge of `adj` has both endpoints in `V_T`, and
- the induced subgraph on `V_T` is a tree (connected and acyclic). -/
def isSteinerTree (n : ℕ) (R : Finset (Fin n)) (V_T : Finset (Fin n))
    (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u : Fin n, adj u u = false) ∧
  (∀ u v : Fin n, adj u v = adj v u) ∧
  R ⊆ V_T ∧
  (∀ u v : Fin n, adj u v = true → u ∈ V_T ∧ v ∈ V_T) ∧
  SimpleGraph.IsTree ((toSimpleGraph n adj).induce (V_T : Set (Fin n)))

/-- Total weight of the undirected edges in `adj` under edge weight function `w`,
counting each undirected edge `{u, v}` with `u < v` once. -/
def treeWeight (n : ℕ) (w : Fin n → Fin n → ℚ) (adj : Fin n → Fin n → Bool) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ adj u v = true then w u v else 0

/-- `opt` is the minimum weight over all valid Steiner trees for `(n, w, R)`. -/
def isOptSteinerWeight (n : ℕ) (w : Fin n → Fin n → ℚ) (R : Finset (Fin n)) (opt : ℚ) : Prop :=
  (∃ (V_T : Finset (Fin n)) (adj : Fin n → Fin n → Bool),
    isSteinerTree n R V_T adj ∧ treeWeight n w adj = opt) ∧
  (∀ (V_T : Finset (Fin n)) (adj : Fin n → Fin n → Bool),
    isSteinerTree n R V_T adj → opt ≤ treeWeight n w adj)

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-ALG-0058**:
Does there exist a fixed constant `δ > 0` and a deterministic polynomial-time algorithm
that, on every finite metric Steiner tree instance `(n, w, R)` with `n ≥ 1` and `R` non-empty,
outputs a valid Steiner tree of weight at most `(Real.log 4 - δ) * OPT`? -/
def OpenProblem : Prop :=
  ∃ (δ : ℝ), 0 < δ ∧
  ∃ (M : DetTM) (c d : ℕ),
    ∀ (n : ℕ) (w : Fin n → Fin n → ℚ) (R : Finset (Fin n)) (opt : ℚ),
      1 ≤ n →
      isMetric n w →
      R.Nonempty →
      isOptSteinerWeight n w R opt →
      let input := encodeInstance n w R
      ∃ (V_T : Finset (Fin n)) (adj : Fin n → Fin n → Bool),
        M.haltsWithOutputWithin input (c * (input.length + 1) ^ d) (encodeTree n V_T adj) ∧
        isSteinerTree n R V_T adj ∧
        (treeWeight n w adj : ℝ) ≤ (Real.log 4 - δ) * (opt : ℝ)

end Boundless.Curated.CS_F_ALG_0058
