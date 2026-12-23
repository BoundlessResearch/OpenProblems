import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-ALG-0008: Is 3-Edge-Colouring NP-Hard on Planar Graphs?

## Problem Statement
Deciding whether a finite simple graph admits a proper 3-edge-colouring is NP-complete in
general (Holyer 1981), whereas its complexity restricted to planar graphs remains a
long-standing open problem (highlighted in Diester, Kühn, Rapp, Schneider, and Ueckerdt,
arXiv:2611.13917, November 2026).

Using Wagner's theorem (a finite simple graph is planar iff it has neither `K₅` nor `K₃,₃`
as a graph minor), is `Planar 3-Edge-Colouring` NP-hard under polynomial-time many-one
reductions from `3-SAT`?

## References
- Ian Holyer,
  *The NP-Completeness of Edge-Coloring*,
  SIAM Journal on Computing 10(4) (1981), 718-720.
- Klaus Wagner,
  *Über eine Eigenschaft der ebenen Komplexe*,
  Mathematische Annalen 114 (1937), 570-590.
- Hannah Diester, Miriam Kühn, Tim Rapp, Yannik Schneider, and Torsten Ueckerdt,
  *Feedback Vertex Set, Max Cut, and Edge Coloring on the Strong Product of a Graph and a Path*,
  arXiv:2611.13917 (November 2026).
-/

namespace Boundless.Curated.CS_F_ALG_0008

/-! ### Finite Simple Graphs, Graph Minors, Planarity (Wagner), and 3-Edge-Colouring -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph : Type where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Reachability between `u` and `v` in `G` using only vertices in subset `S`. -/
inductive ReachableIn (G : FinGraph) (S : Fin G.n → Bool) : Fin G.n → Fin G.n → Prop where
  | refl {u : Fin G.n} : S u = true → ReachableIn G S u u
  | step {u v w : Fin G.n} :
      ReachableIn G S u v → G.adj v w = true → S w = true → ReachableIn G S u w

/-- Graph `H` is a minor of `G` iff there exist pairwise disjoint, non-empty, connected
branch sets `B : Fin H.n → (Fin G.n → Bool)` in `G` with an edge between `B a` and `B b`
whenever `H.adj a b = true`. -/
def hasMinor (G H : FinGraph) : Prop :=
  ∃ B : Fin H.n → (Fin G.n → Bool),
    (∀ a : Fin H.n, ∃ u : Fin G.n, B a u = true) ∧
    (∀ a b : Fin H.n, a ≠ b → ∀ u : Fin G.n, B a u = true → B b u = false) ∧
    (∀ a : Fin H.n, ∀ u v : Fin G.n,
      B a u = true → B a v = true → ReachableIn G (B a) u v) ∧
    (∀ a b : Fin H.n, H.adj a b = true →
      ∃ u v : Fin G.n, B a u = true ∧ B b v = true ∧ G.adj u v = true)

/-- The complete graph `K₅`. -/
def K5 : FinGraph where
  n := 5
  adj u v := u != v
  symm u v := by cases h : (u == v) <;> simp_all [bne, BEq.beq, eq_comm]
  loopless u := by simp [bne]

/-- The complete bipartite graph `K₃,₃` on `{0, 1, 2} ⊔ {3, 4, 5}`. -/
def K33 : FinGraph where
  n := 6
  adj u v := (u.val < 3 && 3 ≤ v.val) || (3 ≤ u.val && v.val < 3)
  symm := by decide
  loopless := by decide

/-- Planarity via Wagner's theorem: `G` is planar iff it has neither `K₅` nor `K₃,₃` as a
graph minor. -/
def isPlanar (G : FinGraph) : Prop :=
  ¬ hasMinor G K5 ∧ ¬ hasMinor G K33

/-- Graph `G` admits a proper 3-edge-colouring iff its edges can be symmetrically assigned
colours in `Fin 3` such that no two distinct edges incident to the same vertex share a
colour. -/
def hasProper3EdgeColoring (G : FinGraph) : Prop :=
  ∃ c : Fin G.n → Fin G.n → Fin 3,
    (∀ u v : Fin G.n, G.adj u v = true → c u v = c v u) ∧
    (∀ u v w : Fin G.n,
      G.adj u v = true → G.adj u w = true → v ≠ w → c u v ≠ c u w)

/-! ### 3-SAT and Canonical Binary Encodings -/

/-- A literal `(varIdx, isPositive)`. -/
abbrev Lit := ℕ × Bool

/-- A 3-CNF clause is a triple of literals. -/
abbrev Clause3 := Lit × Lit × Lit

/-- A 3-CNF formula is a list of 3-clauses. -/
abbrev CNF3 := List Clause3

/-- Evaluate a literal under truth assignment `α : ℕ → Bool`. -/
def evalLit (α : ℕ → Bool) (l : Lit) : Bool :=
  if l.2 then α l.1 else !(α l.1)

/-- Evaluate a 3-CNF formula under `α`. -/
def evalCNF3 (α : ℕ → Bool) (φ : CNF3) : Bool :=
  φ.all fun (l1, l2, l3) => evalLit α l1 || evalLit α l2 || evalLit α l3

/-- `φ` is a satisfiable 3-CNF formula. -/
def is3Sat (φ : CNF3) : Prop :=
  ∃ α : ℕ → Bool, evalCNF3 α φ = true

/-- Little-endian binary digits of a natural number. -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting bitstring encoding. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Prefix-free binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Canonical prefix-free binary encoding of a literal. -/
def encodeLit (l : Lit) : List Bool :=
  l.2 :: encodeNat l.1

/-- Canonical prefix-free binary encoding of a 3-CNF formula. -/
def encodeCNF3 (φ : CNF3) : List Bool :=
  encodeNat φ.length ++
    φ.flatMap fun (l1, l2, l3) => encodeLit l1 ++ encodeLit l2 ++ encodeLit l3

/-- Canonical binary encoding of a finite graph `G`: `encodeNat G.n` followed by the
row-major upper-triangle/full adjacency bits `G.adj i j` for `i, j ∈ Fin G.n`. -/
def encodeGraph (G : FinGraph) : List Bool :=
  encodeNat G.n ++
    (List.finRange G.n).flatMap fun i =>
      (List.finRange G.n).map fun j => G.adj i j

/-! ### Deterministic Single-Tape Turing Machine Transducer -/

/-- Deterministic single-tape Turing machine over tape alphabet `Fin 3` (`0` = blank,
`1` = `false`, `2` = `true`), with `numStates ≥ 2` (`0` = start, `1` = halt, absorbing). -/
structure DetTM where
  numStates : ℕ
  hStates : 2 ≤ numStates
  step : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Int
  hMove : ∀ q s, (step q s).2.2 = -1 ∨ (step q s).2.2 = 0 ∨ (step q s).2.2 = 1
  hHalt : ∀ s, (step ⟨1, by omega⟩ s).1 = ⟨1, by omega⟩

/-- Instantaneous configuration of `M`. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int → Fin 3

/-- Initial configuration with binary input `x` placed at cells `0, ..., x.length - 1`. -/
def DetTM.initConfig (M : DetTM) (x : List Bool) : TMConfig M where
  state := ⟨0, by have := M.hStates; omega⟩
  head := 0
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < x.length then
      if x[i.toNat]'(h.2) then 2 else 1
    else
      0

/-- Single transition step of `M`. -/
def DetTM.tmStep (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  let (q', w, d) := M.step cfg.state (cfg.tape cfg.head)
  { state := q'
    head := cfg.head + d
    tape := fun i => if i = cfg.head then w else cfg.tape i }

/-- Configuration of `M` after `t` steps from `cfg`. -/
def DetTM.tmRun (M : DetTM) : ℕ → TMConfig M → TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => M.tmRun t (M.tmStep cfg)

/-- Tape contents match binary string `y` at cells `0, ..., y.length - 1` and blank (`0`)
at cell `y.length`. -/
def tapeOutputs (tape : Int → Fin 3) (y : List Bool) : Prop :=
  (∀ i : Fin y.length, tape (i.val : Int) = if y[i.val]'(i.isLt) then 2 else 1) ∧
  tape (y.length : Int) = 0

/-- `M` computes output `y` on input `x` within `T` steps. -/
def DetTM.outputsIn (M : DetTM) (x y : List Bool) (T : ℕ) : Prop :=
  let cfg := M.tmRun T (M.initConfig x)
  cfg.state = ⟨1, by have := M.hStates; omega⟩ ∧ tapeOutputs cfg.tape y

/-! ### Open Problem Statement -/

/-- **NP-Hardness of 3-Edge-Colouring on Planar Graphs**:
There exists a polynomial-time deterministic Turing machine transducer `M` reducing
`3-SAT` to `Planar 3-Edge-Colouring`: for some constant `k ≥ 1` and every 3-CNF formula
`φ`, `M` halts within `(encodeCNF3 φ).length ^ k + k` steps and outputs `encodeGraph G`
for some planar simple graph `G` such that `φ` is satisfiable iff `G` admits a proper
3-edge-colouring. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (k : ℕ),
    1 ≤ k ∧
    ∀ φ : CNF3,
      ∃ G : FinGraph,
        isPlanar G ∧
        M.outputsIn (encodeCNF3 φ) (encodeGraph G) ((encodeCNF3 φ).length ^ k + k) ∧
        (is3Sat φ ↔ hasProper3EdgeColoring G)

end Boundless.Curated.CS_F_ALG_0008
