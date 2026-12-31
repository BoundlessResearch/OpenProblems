import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TC1191: ∀∃ℝ-Completeness of Planar Area-Universality

Primary source:
  Michael Gene Dobbins, Linda Kleist, Tillmann Miltzow, and Paweł Rzążewski,
  "Completeness for the Complexity Class ∀∃ℝ and Area-Universality",
  arXiv:1712.05142v3 [cs.CG] (Algorithmica; v3 November 11, 2021),
  Abstract and Section 1 (`01_Introduction.tex`, Conjecture 1).
  URL: https://arxiv.org/abs/1712.05142

Verbatim open quote (arXiv:1712.05142v3, Section 1, Conjecture 1):
  "`Area Universality` is ∀∃ℝ-complete."

Formalization notes:
  - Re-formalized from scratch against arXiv:1712.05142v3 (§1–2), fixing two fatal flaws
    in Batch 233 `Domain6_TheoryCS.lean`:
    1. Models `PlaneGraph` faithfully as a connected simple genus-0 combinatorial map
       (`PlanarMap` rotation system `σ` satisfying `V + F = E + 2` and face-walk
       invariance under `σ ∘ edgeFlip`, with designated `outerFace`), paired with
       genuine straight-line planarity (`IsPlanarDrawing`: injective vertex placement and
       segment disjointness outside shared graph endpoints), exact cyclic CCW order
       preservation (`MatchesCCWRotation`), exact signed shoelace areas (`faceSignedArea`)
       matching `A(f) > 0` on all inner faces, and negative outer-face orientation
       `faceSignedArea < 0` when `2 ≤ F` (preventing orientation flip).
    2. Defines `∀∃ℝ`-completeness via genuine deterministic polynomial-time Turing-machine
       many-one reductions (`PolyManyOneRed`) between canonical prefix-free binary encodings
       `AreaUnivLang` and `UETRLang` (universal-existential real arithmetic ASTs), rather
       than arbitrary uncomputable injective encodings.
  - Sanity theorem proves that the 3-vertex triangle `K₃` (`trianglePlaneGraph`) is a
    valid plane graph and is area-universal.
-/

namespace DriveCurated.Batch233.TC1191

/-! ### Self-Contained Polynomial-Time Reductions (`DetTM`, `PolyManyOneRed`) & `UETR` -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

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

/-- Polynomial-time many-one reduction `L₁ ≤_p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Language) : Prop :=
  ∃ (c d : Nat) (M : TM), ∀ x : List Bool,
    ∃ y : List Bool,
      runTMOut M (polyBound c d x.length) M.start (initTape x) = some y ∧
      (L₁ x ↔ L₂ y)

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Arithmetic real expressions built from `0`, `1`, `+`, `·`, universal `Y`, and existential `X`. -/
inductive RealExpr (m n : Nat) where
  | zero
  | one
  | univVar (j : Fin m)
  | exVar (i : Fin n)
  | add (e₁ e₂ : RealExpr m n)
  | mul (e₁ e₂ : RealExpr m n)

/-- Evaluate a `RealExpr` under real assignments `Y : Fin m → ℝ` and `X : Fin n → ℝ`. -/
def RealExpr.eval {m n : Nat} (Y : Fin m → ℝ) (X : Fin n → ℝ) : RealExpr m n → ℝ
  | .zero => 0
  | .one => 1
  | .univVar j => Y j
  | .exVar i => X i
  | .add e₁ e₂ => e₁.eval Y X + e₂.eval Y X
  | .mul e₁ e₂ => e₁.eval Y X * e₂.eval Y X

/-- Quantifier-free first-order formula over `(ℝ, 0, 1, +, ·, =, <, ∧, ¬)`. -/
inductive QFFormula (m n : Nat) where
  | eq (e₁ e₂ : RealExpr m n)
  | lt (e₁ e₂ : RealExpr m n)
  | conj (φ₁ φ₂ : QFFormula m n)
  | neg (φ : QFFormula m n)

/-- Semantics of `QFFormula` over `ℝ`. -/
def QFFormula.eval {m n : Nat} (Y : Fin m → ℝ) (X : Fin n → ℝ) : QFFormula m n → Prop
  | .eq e₁ e₂ => e₁.eval Y X = e₂.eval Y X
  | .lt e₁ e₂ => e₁.eval Y X < e₂.eval Y X
  | .conj φ₁ φ₂ => φ₁.eval Y X ∧ φ₂.eval Y X
  | .neg φ => ¬ φ.eval Y X

/-- Prefix-free binary encoding of `RealExpr`. -/
def encodeRealExpr {m n : Nat} : RealExpr m n → List Bool
  | .zero => [false, false, false]
  | .one => [false, false, true]
  | .univVar j => [false, true, false] ++ encodeNatPF j.val
  | .exVar i => [false, true, true] ++ encodeNatPF i.val
  | .add e₁ e₂ => [true, false] ++ encodeRealExpr e₁ ++ encodeRealExpr e₂
  | .mul e₁ e₂ => [true, true] ++ encodeRealExpr e₁ ++ encodeRealExpr e₂

/-- Prefix-free binary encoding of `QFFormula`. -/
def encodeQFFormula {m n : Nat} : QFFormula m n → List Bool
  | .eq e₁ e₂ => [false, false] ++ encodeRealExpr e₁ ++ encodeRealExpr e₂
  | .lt e₁ e₂ => [false, true] ++ encodeRealExpr e₁ ++ encodeRealExpr e₂
  | .conj φ₁ φ₂ => [true, false] ++ encodeQFFormula φ₁ ++ encodeQFFormula φ₂
  | .neg φ => [true, true] ++ encodeQFFormula φ

/-- Prefix-free binary encoding of a `UETR` instance `(∀ Y_1..Y_m)(∃ X_1..X_n) : φ(X, Y)`. -/
def encodeUETR (m n : Nat) (φ : QFFormula m n) : List Bool :=
  encodeNatPF m ++ encodeNatPF n ++ encodeQFFormula φ

/-- The canonical decision language `UETR` (Universal Existential Theory of the Reals). -/
def UETRLang : Language :=
  fun bs => ∃ (m n : Nat) (φ : QFFormula m n),
    encodeUETR m n φ = bs ∧ (∀ Y : Fin m → ℝ, ∃ X : Fin n → ℝ, φ.eval Y X)

/-! ### Plane Graphs, Planar Straight-Line Drawings, Equivalence, and `Area Universality` -/

/-- Edge-reversal involution on darts `Fin E × Bool`. -/
def edgeFlip {E : Nat} (d : Fin E × Bool) : Fin E × Bool :=
  (d.1, !d.2)

/-- Combinatorial genus-0 planar simple graph with explicit CCW rotation system `σ` and
    designated `outerFace : Fin F` (arXiv:1712.05142v3 §1–2). -/
structure PlaneGraph where
  V : Nat
  E : Nat
  F : Nat
  vPos : 0 < V
  fPos : 0 < F
  src : Fin E → Fin V
  dst : Fin E → Fin V
  loopless : ∀ e : Fin E, src e ≠ dst e
  simple : ∀ e₁ e₂ : Fin E,
    ((src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨ (src e₁ = dst e₂ ∧ dst e₁ = src e₂)) → e₁ = e₂
  σ : Equiv.Perm (Fin E × Bool)
  face : Fin E × Bool → Fin F
  outerFace : Fin F
  σ_preserves_vert :
    ∀ d : Fin E × Bool,
      (if d.2 then dst d.1 else src d.1) = (if (σ d).2 then dst (σ d).1 else src (σ d).1)
  σ_transitive_vert :
    ∀ d₁ d₂ : Fin E × Bool,
      (if d₁.2 then dst d₁.1 else src d₁.1) = (if d₂.2 then dst d₂.1 else src d₂.1) →
      ∃ k : Nat, (σ^[k]) d₁ = d₂
  vert_nonisolated :
    2 ≤ V → ∀ v : Fin V, ∃ d : Fin E × Bool, (if d.2 then dst d.1 else src d.1) = v
  face_surj : 1 ≤ E → Function.Surjective face
  face_invariant : ∀ d : Fin E × Bool, face (σ (edgeFlip d)) = face d
  face_transitive :
    ∀ d₁ d₂ : Fin E × Bool, face d₁ = face d₂ →
      ∃ k : Nat, ((fun d => σ (edgeFlip d))^[k]) d₁ = d₂
  connected :
    ∀ u v : Fin V,
      Relation.ReflTransGen
        (fun a b : Fin V => ∃ e : Fin E, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a))
        u v
  euler_sphere : V + F = E + 2

/-- Source vertex of a dart `d`. -/
def pEnd (G : PlaneGraph) (d : Fin G.E × Bool) : Fin G.V :=
  if d.2 then G.dst d.1 else G.src d.1

/-- Closed straight-line segment predicate `[A, B]` in `ℝ × ℝ`. -/
def OnSegment (A B q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2))

/-- Planar straight-line drawing: vertices are mapped injectively to `ℝ²` and any two distinct
    edges intersect only at shared graph endpoints. -/
def IsPlanarDrawing (G : PlaneGraph) (p : Fin G.V → ℝ × ℝ) : Prop :=
  (∀ u v : Fin G.V, u ≠ v → p u ≠ p v) ∧
  (∀ e₁ e₂ : Fin G.E, e₁ ≠ e₂ →
    ∀ q : ℝ × ℝ,
      OnSegment (p (G.src e₁)) (p (G.dst e₁)) q →
      OnSegment (p (G.src e₂)) (p (G.dst e₂)) q →
      (q = p (G.src e₁) ∨ q = p (G.dst e₁)) ∧ (q = p (G.src e₂) ∨ q = p (G.dst e₂)))

/-- Vector direction vector of dart `d` under vertex coordinates `p`. -/
def dartRay (G : PlaneGraph) (p : Fin G.V → ℝ × ℝ) (d : Fin G.E × Bool) : ℝ × ℝ :=
  let u := p (pEnd G d)
  let v := p (pEnd G (edgeFlip d))
  (v.1 - u.1, v.2 - u.2)

/-- 2D cross product `a × b = a_x b_y - a_y b_x`. -/
def cross2 (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

/-- Upper half-plane `[0, π)` indicator for polar-angle ordering. -/
def upperHalf (u : ℝ × ℝ) : Prop :=
  u.2 > 0 ∨ (u.2 = 0 ∧ u.1 ≥ 0)

/-- Strict polar-angle order on nonzero vectors in `[0, 2π)`. -/
def angleLt (a b : ℝ × ℝ) : Prop :=
  (upperHalf a ∧ ¬ upperHalf b) ∨ ((upperHalf a ↔ upperHalf b) ∧ cross2 a b > 0)

/-- `c` lies strictly between `a` and `b` in counterclockwise angular order around the origin. -/
noncomputable def StrictBetweenCCW (a b c : ℝ × ℝ) : Prop :=
  by classical exact if angleLt a b then angleLt a c ∧ angleLt c b else angleLt a c ∨ angleLt c b

/-- Straight-line drawing `p` preserves the counterclockwise cyclic dart order `G.σ` at every vertex. -/
def MatchesCCWRotation (G : PlaneGraph) (p : Fin G.V → ℝ × ℝ) : Prop :=
  ∀ d₁ d₂ : Fin G.E × Bool,
    pEnd G d₂ = pEnd G d₁ → d₂ ≠ d₁ → d₂ ≠ G.σ d₁ →
    ¬ StrictBetweenCCW (dartRay G p d₁) (dartRay G p (G.σ d₁)) (dartRay G p d₂)

/-- Shoelace contribution of directed dart `d`. -/
def dartCross {V E : Nat} (src dst : Fin E → Fin V) (p : Fin V → ℝ × ℝ)
    (d : Fin E × Bool) : ℝ :=
  let u := if d.2 then dst d.1 else src d.1
  let v := if d.2 then src d.1 else dst d.1
  (p u).1 * (p v).2 - (p u).2 * (p v).1

/-- Signed shoelace area enclosed by face boundary walk `f` (positive for CCW inner faces,
    negative for the outer face whenever `2 ≤ G.F`). -/
noncomputable def faceSignedArea (G : PlaneGraph) (p : Fin G.V → ℝ × ℝ) (f : Fin G.F) : ℝ :=
  (1 / 2 : ℝ) *
    ((List.finRange G.E).foldl (fun acc e =>
      acc +
      (if G.face (e, false) = f then dartCross G.src G.dst p (e, false) else 0) +
      (if G.face (e, true) = f then dartCross G.src G.dst p (e, true) else 0)) 0)

/-- `p` is a planar straight-line drawing equivalent to `G` (same CCW rotation system and outer face). -/
def IsEquivPlanarDrawing (G : PlaneGraph) (p : Fin G.V → ℝ × ℝ) : Prop :=
  IsPlanarDrawing G p ∧
  MatchesCCWRotation G p ∧
  (2 ≤ G.F → faceSignedArea G p G.outerFace < 0)

/-- Combinatorial `PlaneGraph` is valid if it admits at least one equivalent planar straight-line
    drawing with strictly positive inner face areas. -/
def IsValidPlaneGraph (G : PlaneGraph) : Prop :=
  ∃ p : Fin G.V → ℝ × ℝ,
    IsEquivPlanarDrawing G p ∧ ∀ f : Fin G.F, f ≠ G.outerFace → 0 < faceSignedArea G p f

/-- `G` is area-universal (`Area Universality` in `arXiv:1712.05142v3` §1): every positive real
    area assignment `A` to its inner faces is realized by an equivalent planar straight-line drawing. -/
def IsAreaUniversal (G : PlaneGraph) : Prop :=
  ∀ A : {f : Fin G.F // f ≠ G.outerFace} → {r : ℝ // 0 < r},
    ∃ p : Fin G.V → ℝ × ℝ,
      IsEquivPlanarDrawing G p ∧
      ∀ f : {f : Fin G.F // f ≠ G.outerFace}, faceSignedArea G p f.1 = (A f).1

/-- Canonical prefix-free binary encoding of a combinatorial `PlaneGraph`. -/
def encodePlaneGraph (G : PlaneGraph) : List Bool :=
  let allDarts : List (Fin G.E × Bool) := (List.finRange G.E).flatMap fun e => [(e, false), (e, true)]
  encodeNatPF G.V ++
  encodeNatPF G.E ++
  encodeNatPF G.F ++
  encodeNatPF G.outerFace.val ++
  ((List.finRange G.E).flatMap fun e => encodeNatPF (G.src e).val ++ encodeNatPF (G.dst e).val) ++
  (allDarts.flatMap fun d =>
    let d' := G.σ d
    encodeNatPF d'.1.val ++ [d'.2] ++ encodeNatPF (G.face d).val)

/-- Decision language `Area Universality` over canonical encodings of valid plane graphs. -/
def AreaUnivLang : Language :=
  fun bs => ∃ G : PlaneGraph, IsValidPlaneGraph G ∧ encodePlaneGraph G = bs ∧ IsAreaUniversal G

/-- **Open Problem TC1191** (Dobbins, Kleist, Miltzow, and Rzążewski `arXiv:1712.05142v3`, Conjecture 1):
    `Area Universality` is `∀∃ℝ`-complete (polynomial-time many-one inter-reducible with `UETR`). -/
def AreaUniversalityForallExistsRComplete : Prop :=
  PolyManyOneRed AreaUnivLang UETRLang ∧ PolyManyOneRed UETRLang AreaUnivLang

/-! ### Sanity Witness (`K₃` triangle is valid and area-universal) -/

private def triSrc (e : Fin 3) : Fin 3 := e

private def triDst : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def triSigmaFun : Fin 3 × Bool → Fin 3 × Bool
  | (0, false) => (2, true)
  | (1, false) => (0, true)
  | (2, false) => (1, true)
  | (0, true) => (1, false)
  | (1, true) => (2, false)
  | (2, true) => (0, false)

private def triSigma : Equiv.Perm (Fin 3 × Bool) where
  toFun := triSigmaFun
  invFun := triSigmaFun
  left_inv := by
    intro ⟨e, b⟩
    fin_cases e <;> cases b <;> rfl
  right_inv := by
    intro ⟨e, b⟩
    fin_cases e <;> cases b <;> rfl

/-- Triangle `K₃` embedded in the plane with inner face `0` and outer face `1`. -/
def trianglePlaneGraph : PlaneGraph where
  V := 3
  E := 3
  F := 2
  vPos := by decide
  fPos := by decide
  src := triSrc
  dst := triDst
  loopless := by
    intro e
    fin_cases e <;> decide
  simple := by
    intro e₁ e₂ h
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)
  σ := triSigma
  face := fun d => if d.2 then (1 : Fin 2) else (0 : Fin 2)
  outerFace := (1 : Fin 2)
  σ_preserves_vert := by
    intro ⟨e, b⟩
    fin_cases e <;> cases b <;> decide
  σ_transitive_vert := by
    intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
    fin_cases e₁ <;> cases b₁ <;> fin_cases e₂ <;> cases b₂ <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact absurd h (by decide)
  vert_nonisolated := by
    intro _ v
    fin_cases v
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(1, false), rfl⟩
    · exact ⟨(2, false), rfl⟩
  face_surj := by
    intro _ f
    fin_cases f
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(0, true), rfl⟩
  face_invariant := by
    intro ⟨e, b⟩
    fin_cases e <;> cases b <;> decide
  face_transitive := by
    intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
    fin_cases e₁ <;> cases b₁ <;> fin_cases e₂ <;> cases b₂ <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact absurd h (by decide)
  connected := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  euler_sphere := by decide

/-- Straight-line coordinates realizing inner triangle area `a > 0`: `(0,0), (1,0), (0, 2a)`. -/
def triDrawing (a : ℝ) : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 2 * a)

private theorem triDrawing_equiv {a : ℝ} (ha : 0 < a) :
    IsEquivPlanarDrawing trianglePlaneGraph (triDrawing a) ∧
    faceSignedArea trianglePlaneGraph (triDrawing a) (0 : Fin 2) = a := by
  have hfr : List.finRange 3 = [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] := by decide
  have harea0 : faceSignedArea trianglePlaneGraph (triDrawing a) (0 : Fin 2) = a := by
    dsimp only [faceSignedArea, trianglePlaneGraph]
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, dartCross,
      triSrc, triDst, triDrawing]
    simp
  have harea1 : faceSignedArea trianglePlaneGraph (triDrawing a) (1 : Fin 2) = -a := by
    dsimp only [faceSignedArea, trianglePlaneGraph]
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, dartCross,
      triSrc, triDst, triDrawing]
    simp
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, harea0⟩
  · intro u v huv heq
    (fin_cases u <;> fin_cases v <;>
      first
      | exact absurd rfl huv
      | simp [triDrawing] at heq)
    all_goals linarith
  · intro e₁ e₂ hne q ⟨t₁, ht₁0, ht₁1, hq₁⟩ ⟨t₂, ht₂0, ht₂1, hq₂⟩
    fin_cases e₁ <;> fin_cases e₂
    · exact absurd rfl hne
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have hmul : a * t₂ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht₂
      · linarith
      · rw [ht₂] at hqx₂ hqy₂
        have hqeq : q = (1, 0) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inr hqeq, Or.inl hqeq⟩
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have hmul : a * (1 - t₂) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht₂
      · linarith
      · have ht2one : t₂ = 1 := by linarith
        rw [ht2one] at hqx₂ hqy₂
        have hqeq : q = (0, 0) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inl hqeq, Or.inr hqeq⟩
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have hmul : a * t₁ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht₁
      · linarith
      · rw [ht₁] at hqx₁ hqy₁
        have hqeq : q = (1, 0) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inl hqeq, Or.inr hqeq⟩
    · exact absurd rfl hne
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have ht1 : t₁ = 1 := by linarith
      rw [ht1] at hqx₁ hqy₁
      have hmul : a * t₂ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht2
      · linarith
      · rw [ht2] at hqx₂ hqy₂
        have hqeq : q = (0, 2 * a) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inr hqeq, Or.inl hqeq⟩
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have hmul : a * (1 - t₁) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht₁
      · linarith
      · have ht1one : t₁ = 1 := by linarith
        rw [ht1one] at hqx₁ hqy₁
        have hqeq : q = (0, 0) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inr hqeq, Or.inl hqeq⟩
    · simp [trianglePlaneGraph, triSrc, triDst, triDrawing] at hq₁ hq₂
      rcases Prod.ext_iff.mp hq₁ with ⟨hqx₁, hqy₁⟩
      rcases Prod.ext_iff.mp hq₂ with ⟨hqx₂, hqy₂⟩
      have ht2 : t₂ = 1 := by linarith
      rw [ht2] at hqx₂ hqy₂
      have hmul : a * t₁ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with ha0 | ht1
      · linarith
      · rw [ht1] at hqx₁ hqy₁
        have hqeq : q = (0, 2 * a) := Prod.ext (by linarith) (by linarith)
        exact ⟨Or.inl hqeq, Or.inr hqeq⟩
    · exact absurd rfl hne
  · intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ hp hne₁ hne₂
    fin_cases e₁ <;> cases b₁ <;> fin_cases e₂ <;> cases b₂ <;>
      first | exact absurd rfl hne₁ | exact absurd rfl hne₂ | exact absurd hp (by decide)
  · intro _
    change faceSignedArea trianglePlaneGraph (triDrawing a) (1 : Fin 2) < 0
    linarith [harea1]

/-- Sanity theorem: `trianglePlaneGraph` (`K₃`) is a valid plane graph and is area-universal. -/
theorem tc1191_sanity_triangle_area_universal :
    IsValidPlaneGraph trianglePlaneGraph ∧ IsAreaUniversal trianglePlaneGraph := by
  constructor
  · refine ⟨triDrawing 1, (triDrawing_equiv (by norm_num)).1, ?_⟩
    intro f hf
    fin_cases f
    · change faceSignedArea trianglePlaneGraph (triDrawing 1) (0 : Fin 2) > 0
      rw [(triDrawing_equiv (by norm_num)).2]
      norm_num
    · exact absurd rfl hf
  · intro A
    let f0 : {f : Fin 2 // f ≠ trianglePlaneGraph.outerFace} := ⟨(0 : Fin 2), by change (0 : Fin 2) ≠ (1 : Fin 2); decide⟩
    let a := (A f0).1
    have ha : 0 < a := (A f0).2
    refine ⟨triDrawing a, (triDrawing_equiv ha).1, ?_⟩
    intro ⟨f, hf⟩
    fin_cases f
    · exact (triDrawing_equiv ha).2
    · exact absurd rfl hf

end DriveCurated.Batch233.TC1191
