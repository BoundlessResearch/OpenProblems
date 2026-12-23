import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Logic.Equiv.Defs

/-!
# Open Problem CS-F-LOG-0036: Seese's Conjecture for Finite Graphs

## Problem Statement
Courcelle's theorem shows that the monadic second-order (MSO₁, quantifying over vertices
and vertex sets) theory of any class of finite graphs of bounded clique-width is decidable.
Seese's conjecture asserts the converse: every class `C` of finite graphs whose MSO₁ theory
is decidable has bounded clique-width (equivalently, MSO₁ is undecidable on every class of
finite graphs of unbounded clique-width).

## References
- Detlef Seese,
  *The structure of the models of decidable monadic theories of graphs*,
  Annals of Pure and Applied Logic 53(2) (1991), 169-195.
- Bruno Courcelle and Stephan Olariu,
  *Upper bounds to the clique width of graphs*,
  Discrete Applied Mathematics 101(1-3) (2000), 77-114.
- Anuj Dawar and Abhisekh Sankaran,
  *MSO Undecidability for Hereditary Classes of Unbounded Clique-Width*,
  arXiv:2011.02894 (2020).
-/

namespace Boundless.Curated.CS_F_LOG_0036

/-! ### Finite Non-Empty Simple Graphs and Clique-Width -/

/-- A finite non-empty undirected simple graph on vertex set `Fin n`. -/
structure FinGraph : Type where
  n : ℕ
  hNonEmpty : 1 ≤ n
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- A Courcelle-Olariu `k`-expression constructing a `k`-labeled finite graph. -/
inductive KExpr (k : ℕ) : Type where
  | vertex : Fin k → KExpr k
  | disjointUnion : KExpr k → KExpr k → KExpr k
  | relabel : Fin k → Fin k → KExpr k → KExpr k
  | addEdges : (i j : Fin k) → i ≠ j → KExpr k → KExpr k

/-- Number of vertices of the graph defined by a `k`-expression. -/
def KExpr.size {k : ℕ} : KExpr k → ℕ
  | .vertex _ => 1
  | .disjointUnion e1 e2 => e1.size + e2.size
  | .relabel _ _ e => e.size
  | .addEdges _ _ _ e => e.size

/-- Vertex label assignment of the graph defined by `e`. -/
def KExpr.label {k : ℕ} : (e : KExpr k) → Fin e.size → Fin k
  | .vertex c, _ => c
  | .disjointUnion e1 e2, v =>
      if h : v.val < e1.size then e1.label ⟨v.val, h⟩
      else e2.label ⟨v.val - e1.size, by have := v.isLt; simp [KExpr.size] at this; omega⟩
  | .relabel i j e, v =>
      if e.label v = i then j else e.label v
  | .addEdges _ _ _ e, v => e.label v

/-- Adjacency relation of the graph defined by `e`. -/
def KExpr.adj {k : ℕ} : (e : KExpr k) → Fin e.size → Fin e.size → Bool
  | .vertex _, _, _ => false
  | .disjointUnion e1 e2, u, v =>
      if hu : u.val < e1.size then
        if hv : v.val < e1.size then
          e1.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else false
      else
        if hv : v.val < e1.size then false
        else
          e2.adj
            ⟨u.val - e1.size, by have := u.isLt; simp [KExpr.size] at this; omega⟩
            ⟨v.val - e1.size, by have := v.isLt; simp [KExpr.size] at this; omega⟩
  | .relabel _ _ e, u, v => e.adj u v
  | .addEdges i j _ e, u, v =>
      e.adj u v || ((e.label u == i) && (e.label v == j)) ||
        ((e.label u == j) && (e.label v == i))

/-- Graph `G` has clique-width at most `k` iff it is isomorphic to the underlying
unlabeled graph of some `k`-expression `e`. -/
def hasCliqueWidthLe (G : FinGraph) (k : ℕ) : Prop :=
  ∃ (e : KExpr k) (f : Fin G.n ≃ Fin e.size),
    ∀ u v : Fin G.n, G.adj u v = e.adj (f u) (f v)

/-- A class `C` of finite graphs has bounded clique-width. -/
def hasBoundedCliqueWidth (C : FinGraph → Prop) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ G : FinGraph, C G → hasCliqueWidthLe G k

/-! ### Monadic Second-Order Logic (MSO₁) Over Graphs -/

/-- Syntax of MSO₁ formulas over graphs with vertex variables (`ℕ`) and vertex-set
variables (`ℕ`). -/
inductive MSOFormula : Type where
  | eq : ℕ → ℕ → MSOFormula
  | edge : ℕ → ℕ → MSOFormula
  | mem : ℕ → ℕ → MSOFormula
  | not : MSOFormula → MSOFormula
  | and : MSOFormula → MSOFormula → MSOFormula
  | existsV : ℕ → MSOFormula → MSOFormula
  | existsS : ℕ → MSOFormula → MSOFormula

/-- Check whether vertex variable `x` occurs free in `φ`. -/
def hasFreeV (x : ℕ) : MSOFormula → Bool
  | .eq u v => u == x || v == x
  | .edge u v => u == x || v == x
  | .mem u _ => u == x
  | .not φ => hasFreeV x φ
  | .and φ ψ => hasFreeV x φ || hasFreeV x ψ
  | .existsV y φ => if y == x then false else hasFreeV x φ
  | .existsS _ φ => hasFreeV x φ

/-- Check whether vertex-set variable `X` occurs free in `φ`. -/
def hasFreeS (X : ℕ) : MSOFormula → Bool
  | .eq _ _ => false
  | .edge _ _ => false
  | .mem _ Y => Y == X
  | .not φ => hasFreeS X φ
  | .and φ ψ => hasFreeS X φ || hasFreeS X ψ
  | .existsV _ φ => hasFreeS X φ
  | .existsS Y φ => if Y == X then false else hasFreeS X φ

/-- An MSO₁ formula is a closed sentence iff it has no free vertex or set variables. -/
def isSentence (φ : MSOFormula) : Prop :=
  (∀ x : ℕ, hasFreeV x φ = false) ∧ (∀ X : ℕ, hasFreeS X φ = false)

/-- Tarski satisfaction of an MSO₁ formula in finite graph `G`. -/
def evalMSO (G : FinGraph) : (ℕ → Fin G.n) → (ℕ → Fin G.n → Bool) → MSOFormula → Prop
  | vEnv, _, .eq x y => vEnv x = vEnv y
  | vEnv, _, .edge x y => G.adj (vEnv x) (vEnv y) = true
  | vEnv, sEnv, .mem x X => sEnv X (vEnv x) = true
  | vEnv, sEnv, .not φ => ¬ evalMSO G vEnv sEnv φ
  | vEnv, sEnv, .and φ ψ => evalMSO G vEnv sEnv φ ∧ evalMSO G vEnv sEnv ψ
  | vEnv, sEnv, .existsV x φ =>
      ∃ u : Fin G.n, evalMSO G (fun z => if z = x then u else vEnv z) sEnv φ
  | vEnv, sEnv, .existsS X φ =>
      ∃ S : Fin G.n → Bool, evalMSO G vEnv (fun Z => if Z = X then S else sEnv Z) φ

/-- Graph `G` satisfies closed MSO₁ sentence `φ` (evaluated from default vertex `0` and
empty set assignment; independent of assignments for closed sentences). -/
def satisfiesMSO (G : FinGraph) (φ : MSOFormula) : Prop :=
  evalMSO G (fun _ => ⟨0, G.hNonEmpty⟩) (fun _ _ => false) φ

/-! ### Self-Delimiting Binary Encoding of MSO₁ Sentences and Deterministic TM -/

/-- Little-endian binary digits of a natural number. -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting bitstring encoding. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Prefix-free binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Canonical prefix-free injective binary encoding of an MSO₁ formula. -/
def encodeMSO : MSOFormula → List Bool
  | .eq x y => [false, false, false] ++ encodeNat x ++ encodeNat y
  | .edge x y => [false, false, true] ++ encodeNat x ++ encodeNat y
  | .mem x X => [false, true, false] ++ encodeNat x ++ encodeNat X
  | .not φ => [false, true, true] ++ encodeMSO φ
  | .and φ ψ => [true, false, false] ++ encodeMSO φ ++ encodeMSO ψ
  | .existsV x φ => [true, false, true] ++ encodeNat x ++ encodeMSO φ
  | .existsS X φ => [true, true, false] ++ encodeNat X ++ encodeMSO φ

/-- Deterministic single-tape Turing machine over tape alphabet `Fin 3` (`0` = blank,
`1` = `false`, `2` = `true`), with `numStates ≥ 3` (`0` = start, `1` = accept,
`2` = reject) where accept and reject are absorbing. -/
structure DetTM where
  numStates : ℕ
  hStates : 3 ≤ numStates
  step : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Int
  hMove : ∀ q s, (step q s).2.2 = -1 ∨ (step q s).2.2 = 0 ∨ (step q s).2.2 = 1
  hAccept : ∀ s, (step ⟨1, by omega⟩ s).1 = ⟨1, by omega⟩
  hReject : ∀ s, (step ⟨2, by omega⟩ s).1 = ⟨2, by omega⟩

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

/-- `M` accepts binary input `x` within `T` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨1, by have := M.hStates; omega⟩

/-- `M` rejects binary input `x` within `T` steps. -/
def DetTM.rejectsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨2, by have := M.hStates; omega⟩

/-- The MSO₁ theory of graph class `C` (the set of closed MSO₁ sentences true in every
graph of `C`) is decidable by a deterministic Turing machine. -/
def msoTheoryDecidable (C : FinGraph → Prop) : Prop :=
  ∃ M : DetTM, ∀ φ : MSOFormula, isSentence φ →
    ((∀ G : FinGraph, C G → satisfiesMSO G φ) → ∃ T : ℕ, M.acceptsIn (encodeMSO φ) T) ∧
    (¬ (∀ G : FinGraph, C G → satisfiesMSO G φ) → ∃ T : ℕ, M.rejectsIn (encodeMSO φ) T)

/-! ### Open Problem Statement -/

/-- **Seese's Conjecture for Finite Graphs**:
Every class `C` of finite non-empty simple graphs whose MSO₁ theory is decidable has
bounded clique-width (equivalently, MSO₁ is undecidable on every class of finite graphs
of unbounded clique-width). -/
def OpenProblem : Prop :=
  ∀ C : FinGraph → Prop, msoTheoryDecidable C → hasBoundedCliqueWidth C

end Boundless.Curated.CS_F_LOG_0036
