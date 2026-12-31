/-!
Open Problem DB1067 (`arXiv:2309.10489v3`, Section 7 Conclusion, pp. 25-26):
Can fixed-parameter tractable `MSO`-consistent learning on graphs of bounded
clique-width be lifted from vertex-tuple classification to vertex-subset
classification (`h : 2^{V(G)} -> {+, -}`)?

Primary Source:
- Steffen van Bergerem, Martin Grohe, and Nina Runde,
  "The Parameterized Complexity of Learning Monadic Second-Order Logic",
  arXiv:2309.10489v3 [cs.LG], Jan 2025 (CSL 2025), Sections 2, 3, and 7.
-/

namespace DriveCurated.Batch259.DB1067

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Output Turing Machine
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Lambda-Labeled Graphs & Clique-Width Expressions (`arXiv:2309.10489v3`, Sec. 2.1)
-- =========================================================================

structure LabeledGraph : Type where
  numVerts : Nat
  numLabels : Nat
  adj : Fin numVerts → Fin numVerts → Bool
  hasLabel : Fin numLabels → Fin numVerts → Bool

def SimpleGraph (G : LabeledGraph) : Prop :=
  (∀ v : Fin G.numVerts, G.adj v v = false) ∧
  (∀ u v : Fin G.numVerts, G.adj u v = G.adj v u)

/-- A `c`-expression constructing an undirected simple graph with `numLabels`
    unary vertex labels (`arXiv:2309.10489v3`, Section 2.1). -/
inductive CWExpr (c numLabels : Nat) : Type where
  | base (cwLabels : Fin c → Bool) (gLabels : Fin numLabels → Bool)
  | union (e1 e2 : CWExpr c numLabels)
  | join (a b : Fin c) (e : CWExpr c numLabels)
  | relabel (src dst : Fin c) (e : CWExpr c numLabels)
  | delLabel (a : Fin c) (e : CWExpr c numLabels)

def CWExpr.numVerts {c lam : Nat} : CWExpr c lam → Nat
  | .base _ _ => 1
  | .union e1 e2 => e1.numVerts + e2.numVerts
  | .join _ _ e => e.numVerts
  | .relabel _ _ e => e.numVerts
  | .delLabel _ e => e.numVerts

def CWExpr.cwHasLabel {c lam : Nat} : (e : CWExpr c lam) → Fin e.numVerts → Fin c → Bool
  | .base cwl _, _ => cwl
  | .union e1 e2, v =>
      if h : v.val < e1.numVerts then e1.cwHasLabel ⟨v.val, h⟩
      else e2.cwHasLabel ⟨v.val - e1.numVerts, by have hv := v.isLt; simp only [CWExpr.numVerts] at hv; omega⟩
  | .join _ _ e, v => e.cwHasLabel v
  | .relabel src dst e, v => fun l =>
      if l = src then false
      else if l = dst then (e.cwHasLabel v dst || e.cwHasLabel v src)
      else e.cwHasLabel v l
  | .delLabel a e, v => fun l =>
      if l = a then false else e.cwHasLabel v l

def CWExpr.evalGLabel {c lam : Nat} : (e : CWExpr c lam) → Fin e.numVerts → Fin lam → Bool
  | .base _ gl, _ => gl
  | .union e1 e2, v =>
      if h : v.val < e1.numVerts then e1.evalGLabel ⟨v.val, h⟩
      else e2.evalGLabel ⟨v.val - e1.numVerts, by have hv := v.isLt; simp only [CWExpr.numVerts] at hv; omega⟩
  | .join _ _ e, v => e.evalGLabel v
  | .relabel _ _ e, v => e.evalGLabel v
  | .delLabel _ e, v => e.evalGLabel v

def CWExpr.evalAdj {c lam : Nat} : (e : CWExpr c lam) → Fin e.numVerts → Fin e.numVerts → Bool
  | .base _ _, _, _ => false
  | .union e1 e2, u, v =>
      if hu : u.val < e1.numVerts then
        if hv : v.val < e1.numVerts then e1.evalAdj ⟨u.val, hu⟩ ⟨v.val, hv⟩
        else false
      else
        if hv : v.val < e1.numVerts then false
        else e2.evalAdj
          ⟨u.val - e1.numVerts, by have hu' := u.isLt; simp only [CWExpr.numVerts] at hu'; omega⟩
          ⟨v.val - e1.numVerts, by have hv' := v.isLt; simp only [CWExpr.numVerts] at hv'; omega⟩
  | .join a b e, u, v =>
      e.evalAdj u v ||
      (decide (u ≠ v) && decide (a ≠ b) &&
        ((e.cwHasLabel u a && e.cwHasLabel v b) ||
         (e.cwHasLabel u b && e.cwHasLabel v a)))
  | .relabel _ _ e, u, v => e.evalAdj u v
  | .delLabel _ e, u, v => e.evalAdj u v

/-- A `Lambda`-labeled graph `G` has clique-width at most `c` if some `c`-expression
    builds a graph isomorphic (here equal on `Fin G.numVerts`) to `G`. -/
def HasCliqueWidthLe (G : LabeledGraph) (c : Nat) : Prop :=
  ∃ (e : CWExpr c G.numLabels) (hN : e.numVerts = G.numVerts),
    (∀ u v : Fin e.numVerts,
      e.evalAdj u v = G.adj ⟨u.val, hN ▸ u.isLt⟩ ⟨v.val, hN ▸ v.isLt⟩) ∧
    (∀ u : Fin e.numVerts, ∀ a : Fin G.numLabels,
      e.evalGLabel u a = G.hasLabel a ⟨u.val, hN ▸ u.isLt⟩)

-- =========================================================================
-- `MSO(Lambda, q, 0, ell, 1)` Formulas with Distinguished Set Variable `X`
-- =========================================================================

inductive VertTerm : Type where
  | bound (idx : Nat)
  | param (idx : Nat)
  deriving DecidableEq

inductive SetTerm : Type where
  | targetX
  | boundSet (idx : Nat)
  deriving DecidableEq

inductive MSOFormula : Type where
  | edge (u v : VertTerm)
  | eqVar (u v : VertTerm)
  | hasLabel (lbl : Nat) (u : VertTerm)
  | inSet (u : VertTerm) (s : SetTerm)
  | neg (f : MSOFormula)
  | conj (f1 f2 : MSOFormula)
  | exVert (f : MSOFormula)
  | exSet (f : MSOFormula)
  deriving DecidableEq

def MSOFormula.qrank : MSOFormula → Nat
  | .edge _ _ | .eqVar _ _ | .hasLabel _ _ | .inSet _ _ => 0
  | .neg f => f.qrank
  | .conj f1 f2 => max f1.qrank f2.qrank
  | .exVert f | .exSet f => f.qrank + 1

def vertValid (vDepth ell : Nat) : VertTerm → Bool
  | .bound i => decide (i < vDepth)
  | .param j => decide (j < ell)

def setValid (sDepth : Nat) : SetTerm → Bool
  | .targetX => true
  | .boundSet i => decide (i < sDepth)

def validMSOAux (lamCnt ell vDepth sDepth : Nat) : MSOFormula → Bool
  | .edge u v => vertValid vDepth ell u && vertValid vDepth ell v
  | .eqVar u v => vertValid vDepth ell u && vertValid vDepth ell v
  | .hasLabel a u => decide (a < lamCnt) && vertValid vDepth ell u
  | .inSet u s => vertValid vDepth ell u && setValid sDepth s
  | .neg f => validMSOAux lamCnt ell vDepth sDepth f
  | .conj f1 f2 => validMSOAux lamCnt ell vDepth sDepth f1 && validMSOAux lamCnt ell vDepth sDepth f2
  | .exVert f => validMSOAux lamCnt ell (vDepth + 1) sDepth f
  | .exSet f => validMSOAux lamCnt ell vDepth (sDepth + 1) f

def ValidMSO (lamCnt ell : Nat) (phi : MSOFormula) : Bool :=
  validMSOAux lamCnt ell 0 0 phi

def getOptAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getOptAt xs k

def evalVert {n : Nat} (vEnv params : List (Fin n)) : VertTerm → Option (Fin n)
  | .bound i => getOptAt vEnv i
  | .param j => getOptAt params j

def evalSet {n : Nat} (target : Fin n → Bool) (sEnv : List (Fin n → Bool)) :
    SetTerm → Option (Fin n → Bool)
  | .targetX => some target
  | .boundSet i => getOptAt sEnv i

def evalMSO (G : LabeledGraph) (target : Fin G.numVerts → Bool) (params : List (Fin G.numVerts))
    (vEnv : List (Fin G.numVerts)) (sEnv : List (Fin G.numVerts → Bool)) : MSOFormula → Prop
  | .edge u v =>
      match evalVert vEnv params u, evalVert vEnv params v with
      | some a, some b => G.adj a b = true
      | _, _ => False
  | .eqVar u v =>
      match evalVert vEnv params u, evalVert vEnv params v with
      | some a, some b => a = b
      | _, _ => False
  | .hasLabel lbl u =>
      if h : lbl < G.numLabels then
        match evalVert vEnv params u with
        | some a => G.hasLabel ⟨lbl, h⟩ a = true
        | none => False
      else False
  | .inSet u s =>
      match evalVert vEnv params u, evalSet target sEnv s with
      | some a, some S => S a = true
      | _, _ => False
  | .neg f => ¬ evalMSO G target params vEnv sEnv f
  | .conj f1 f2 => evalMSO G target params vEnv sEnv f1 ∧ evalMSO G target params vEnv sEnv f2
  | .exVert f => ∃ x : Fin G.numVerts, evalMSO G target params (x :: vEnv) sEnv f
  | .exSet f => ∃ S : Fin G.numVerts → Bool, evalMSO G target params vEnv (S :: sEnv) f

structure SetTrainingExample (n : Nat) : Type where
  subset : Fin n → Bool
  label : Bool

def HypothesisConsistent (G : LabeledGraph) (lamCnt q ell : Nat)
    (examples : List (SetTrainingExample G.numVerts))
    (phi : MSOFormula) (params : List (Fin G.numVerts)) : Prop :=
  ValidMSO lamCnt ell phi = true ∧
  phi.qrank ≤ q ∧
  params.length = ell ∧
  ∀ ex ∈ examples,
    (evalMSO G ex.subset params [] [] phi ↔ ex.label = true)

def MSOSetConsistent (G : LabeledGraph) (q ell : Nat)
    (examples : List (SetTrainingExample G.numVerts)) : Prop :=
  ∃ (phi : MSOFormula) (params : List (Fin G.numVerts)),
    HypothesisConsistent G G.numLabels q ell examples phi params

-- =========================================================================
-- Prefix-Free Binary Encodings & Open Problem Statement
-- =========================================================================

def boolMatCol {m n : Nat} (f : Fin m → Fin n → Bool) (r : Nat) : Nat → List Bool
  | 0 => []
  | s + 1 =>
    let b :=
      if hr : r < m then
        if hs : s < n then f ⟨r, hr⟩ ⟨s, hs⟩ else false
      else false
    boolMatCol f r s ++ [b]

def boolMatRow {m n : Nat} (f : Fin m → Fin n → Bool) : Nat → List (List Bool)
  | 0 => []
  | r + 1 => boolMatRow f r ++ [boolMatCol f r n]

def boolMatrixRows {m n : Nat} (f : Fin m → Fin n → Bool) : List (List Bool) :=
  boolMatRow f m

def subsetListAux {n : Nat} (S : Fin n → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => subsetListAux S k ++ [if hk : k < n then S ⟨k, hk⟩ else false]

def subsetToList {n : Nat} (S : Fin n → Bool) : List Bool :=
  subsetListAux S n

def encodeExamplePF {n : Nat} (ex : SetTrainingExample n) : List Bool :=
  encodeBoolPF ex.label ++ encodeListPF encodeBoolPF (subsetToList ex.subset)

def encodeGraphPF (G : LabeledGraph) : List Bool :=
  encodeNatPF G.numVerts ++
  encodeNatPF G.numLabels ++
  encodeListPF (encodeListPF encodeBoolPF) (boolMatrixRows G.adj) ++
  encodeListPF (encodeListPF encodeBoolPF) (boolMatrixRows G.hasLabel)

def encodeDB1067PF (G : LabeledGraph) (c q ell : Nat)
    (examples : List (SetTrainingExample G.numVerts)) : List Bool :=
  encodeNatPF c ++
  encodeGraphPF G ++
  encodeNatPF q ++
  encodeNatPF ell ++
  encodeListPF encodeExamplePF examples

def encodeVertTermPF : VertTerm → List Bool
  | .bound i => false :: encodeNatPF i
  | .param j => true :: encodeNatPF j

def encodeSetTermPF : SetTerm → List Bool
  | .targetX => [false]
  | .boundSet i => true :: encodeNatPF i

def encodeMSOPF : MSOFormula → List Bool
  | .edge u v => [false, false, false] ++ encodeVertTermPF u ++ encodeVertTermPF v
  | .eqVar u v => [false, false, true] ++ encodeVertTermPF u ++ encodeVertTermPF v
  | .hasLabel a u => [false, true, false] ++ encodeNatPF a ++ encodeVertTermPF u
  | .inSet u s => [false, true, true] ++ encodeVertTermPF u ++ encodeSetTermPF s
  | .neg f => [true, false, false] ++ encodeMSOPF f
  | .conj f1 f2 => [true, false, true] ++ encodeMSOPF f1 ++ encodeMSOPF f2
  | .exVert f => [true, true, false] ++ encodeMSOPF f
  | .exSet f => [true, true, true] ++ encodeMSOPF f

def encodeHypothesisPF (phi : MSOFormula) (params : List Nat) : List Bool :=
  encodeMSOPF phi ++ encodeListPF encodeNatPF params

/-- Open Problem DB1067 (`arXiv:2309.10489v3`, Section 7, pp. 25-26):
    Can MSO-consistent learning for vertex-subset classification `h : 2^{V(G)} -> {+, -}`
    be solved in fixed-parameter tractable time on `Lambda`-labeled graphs of bounded
    clique-width `c`, parameterized by `c + |Lambda| + q + ell`? -/
def DB1067_MSOVertexSetLearningFPT : Prop :=
  ∃ (tm fTM : DetOutTM) (f : Nat → Nat) (a d : Nat),
    (∀ k : Nat, ∃ tf : Nat, runDetOut fTM (encodeNatPF k) tf = some (encodeNatPF (f k))) ∧
    ∀ (G : LabeledGraph) (c q ell : Nat)
      (examples : List (SetTrainingExample G.numVerts)),
      SimpleGraph G →
      HasCliqueWidthLe G c →
      let inp := encodeDB1067PF G c q ell examples
      let param := c + G.numLabels + q + ell
      ∃ out : List Bool,
        runDetOut tm inp (f param * polyBound a d inp.length) = some out ∧
        (out = [false] ↔ ¬ MSOSetConsistent G q ell examples) ∧
        (MSOSetConsistent G q ell examples →
          ∃ (phi : MSOFormula) (params : List (Fin G.numVerts)),
            HypothesisConsistent G G.numLabels q ell examples phi params ∧
            out = true :: encodeHypothesisPF phi (params.map Fin.val))

-- =========================================================================
-- Sanity Witness: `K_2` of Clique-Width 2 with Subset Classification
-- =========================================================================

def db1067WitnessG : LabeledGraph :=
  { numVerts := 2
    numLabels := 1
    adj := fun u v => decide (u.val ≠ v.val)
    hasLabel := fun _ u => decide (u.val = 0) }

def db1067WitnessExamples : List (SetTrainingExample db1067WitnessG.numVerts) :=
  [ { subset := fun _ => true, label := true },
    { subset := fun _ => false, label := false } ]

theorem db1067_sanity_witness :
    SimpleGraph db1067WitnessG ∧
    MSOSetConsistent db1067WitnessG 1 0 db1067WitnessExamples := by
  refine ⟨⟨?_, ?_⟩, MSOFormula.exVert (MSOFormula.inSet (.bound 0) .targetX), [],
    rfl, Nat.le_refl 1, rfl, ?_⟩
  · intro v
    rcases v with ⟨vv, hv⟩
    dsimp [db1067WitnessG] at hv
    have h : vv = 0 ∨ vv = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  · intro u v
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    dsimp [db1067WitnessG] at hu hv
    have h : (uv = 0 ∨ uv = 1) ∧ (vv = 0 ∨ vv = 1) := by omega
    rcases h with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl
  · intro ex hex
    cases hex with
    | head =>
      exact ⟨fun _ => rfl, fun _ => ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩⟩
    | tail _ hex2 =>
      cases hex2 with
      | head =>
        exact ⟨fun ⟨_, hu⟩ => (by cases hu), fun h => (by cases h)⟩
      | tail _ hex3 => cases hex3

end DriveCurated.Batch259.DB1067
