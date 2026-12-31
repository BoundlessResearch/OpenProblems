import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# FM586: The Planar Circular Flow Conjecture (k ≥ 3)

Source: Daniel W. Cranston and Jiaao Li,
"Circular Flows in Planar Graphs", arXiv:1812.09833v1 [math.CO]
(SIAM Journal on Discrete Mathematics 34(1), 2020, 497–519),
Abstract and Conjecture 1.1.

Every finite loopless `2k`-edge-connected planar multigraph admits a circular
`(2 + 2/k)`-flow, i.e., a nowhere-zero integer flow taking values in
`{±k, ±(k+1), ±(k+2)}`.

Planarity is formalized combinatorially via an Edmonds–Heffter–Ringel
genus-0 rotation system (combinatorial map on darts `Fin E × Bool`) with
connected underlying graph and Euler relation `V + F = E + 2`.
Multiple edges are permitted (essential for `2k`-edge-connectivity with `k ≥ 3`),
while loops are forbidden.
-/

namespace DriveCurated.Batch195.FM586

/-- Edge-reversal involution on darts `Fin E × Bool`, swapping the two half-edges
    of each edge. -/
def edgeFlip {E : Nat} (d : Fin E × Bool) : Fin E × Bool :=
  (d.1, !d.2)

/-- A connected finite loopless planar multigraph represented by a genus-0
    combinatorial map (rotation system on darts `Fin E × Bool`). -/
structure PlanarMap where
  /-- Number of vertices. -/
  V : Nat
  /-- Number of edges (parallel edges allowed). -/
  E : Nat
  /-- Number of faces in the spherical embedding. -/
  F : Nat
  /-- Reference tail of each edge. -/
  src : Fin E → Fin V
  /-- Reference head of each edge. -/
  dst : Fin E → Fin V
  /-- No loops. -/
  loopless : ∀ e : Fin E, src e ≠ dst e
  /-- Cyclic vertex rotation permutation on darts. -/
  σ : Equiv.Perm (Fin E × Bool)
  /-- Face index of each dart (orbit of the face permutation `φ = σ ∘ edgeFlip`). -/
  face : Fin E × Bool → Fin F
  /-- `σ` preserves the incident vertex of every dart. -/
  σ_preserves_vert :
    ∀ d : Fin E × Bool,
      (if (σ d).2 then dst (σ d).1 else src (σ d).1) =
      (if d.2 then dst d.1 else src d.1)
  /-- `σ` acts transitively on the darts incident to each vertex. -/
  σ_transitive_vert :
    ∀ d₁ d₂ : Fin E × Bool,
      (if d₁.2 then dst d₁.1 else src d₁.1) =
      (if d₂.2 then dst d₂.1 else src d₂.1) →
      ∃ n : Nat, (σ^[n]) d₁ = d₂
  /-- Every vertex is incident to at least one dart. -/
  vert_nonisolated :
    ∀ v : Fin V, ∃ d : Fin E × Bool, (if d.2 then dst d.1 else src d.1) = v
  /-- Face assignment is surjective onto `Fin F`. -/
  face_surj : Function.Surjective face
  /-- Face permutation `φ(d) = σ (edgeFlip d)` preserves `face`. -/
  face_invariant : ∀ d : Fin E × Bool, face (σ (edgeFlip d)) = face d
  /-- `φ = σ ∘ edgeFlip` acts transitively on each face's darts. -/
  face_transitive :
    ∀ d₁ d₂ : Fin E × Bool, face d₁ = face d₂ →
      ∃ n : Nat, ((fun d => σ (edgeFlip d))^[n]) d₁ = d₂
  /-- Underlying multigraph is connected (ensuring `V - E + F = 2` means genus `0`). -/
  connected :
    ∀ u v : Fin V,
      Relation.ReflTransGen
        (fun a b : Fin V => ∃ e : Fin E, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a))
        u v
  /-- Euler's spherical formula `V + F = E + 2` (genus `0`). -/
  euler_sphere : V + F = E + 2

/-- A finite multigraph `M` is `m`-edge-connected if `|V| ≥ 2` and every nonempty
    proper vertex cut `S ⊂ V` is crossed by at least `m` edges. -/
def IsEdgeConnected (M : PlanarMap) (m : Nat) : Prop :=
  2 ≤ M.V ∧
  ∀ S : Finset (Fin M.V), S.Nonempty → S ≠ Finset.univ →
    m ≤ (Finset.univ.filter (fun e : Fin M.E =>
      (M.src e ∈ S ∧ M.dst e ∉ S) ∨ (M.src e ∉ S ∧ M.dst e ∈ S))).card

/-- A circular `(a/b)`-flow on `M` (for integers `a ≥ 2b > 0`) is an integer assignment
    `f : Fin M.E → Int` satisfying `b ≤ |f e| ≤ a - b` on every edge and flow
    conservation at every vertex. Existence is independent of the reference orientation. -/
def IsCircularFlow (M : PlanarMap) (a b : Int) (f : Fin M.E → Int) : Prop :=
  (∀ e : Fin M.E, b ≤ |f e| ∧ |f e| ≤ a - b) ∧
  (∀ v : Fin M.V,
    (Finset.univ.filter (fun e : Fin M.E => M.src e = v)).sum f =
    (Finset.univ.filter (fun e : Fin M.E => M.dst e = v)).sum f)

/-- **Open Problem FM586** (Planar Circular Flow Conjecture, Cranston & Li, Conjecture 1.1):
    For every integer `k ≥ 3`, every `2k`-edge-connected finite loopless planar multigraph
    admits a circular `(2k + 2)/k`-flow (values in `{±k, ±(k+1), ±(k+2)}`). -/
def PlanarCircularFlowConjecture : Prop :=
  ∀ (k : Nat), 3 ≤ k →
    ∀ (M : PlanarMap),
      IsEdgeConnected M (2 * k) →
      ∃ f : Fin M.E → Int, IsCircularFlow M (2 * (k : Int) + 2) (k : Int) f

/-- Sanity check: The 2-vertex, 2-parallel-edge dipole is a valid genus-0 `PlanarMap`,
    is 2-edge-connected, and admits a circular `4/1`-flow. -/
def dipole2 : PlanarMap where
  V := 2
  E := 2
  F := 2
  src := fun _ => 0
  dst := fun _ => 1
  loopless := by intro e; decide
  σ := {
    toFun := fun d => (⟨1 - d.1.val, by omega⟩, d.2)
    invFun := fun d => (⟨1 - d.1.val, by omega⟩, d.2)
    left_inv := fun ⟨⟨e, he⟩, b⟩ => by
      ext <;> simp; omega
    right_inv := fun ⟨⟨e, he⟩, b⟩ => by
      ext <;> simp; omega
  }
  face := fun d => if (d.1.val = 0) ↔ (d.2 = false) then 0 else 1
  σ_preserves_vert := by
    intro ⟨⟨e, he⟩, b⟩
    cases b <;> rfl
  σ_transitive_vert := by
    intro ⟨⟨e1, he1⟩, b1⟩ ⟨⟨e2, he2⟩, b2⟩ h
    cases b1 <;> cases b2 <;> simp at h
    · by_cases hEq : e1 = e2
      · subst hEq; exact ⟨0, rfl⟩
      · refine ⟨1, ?_⟩; ext <;> simp; omega
    · by_cases hEq : e1 = e2
      · subst hEq; exact ⟨0, rfl⟩
      · refine ⟨1, ?_⟩; ext <;> simp; omega
  vert_nonisolated := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ⟨(0, false), rfl⟩
    | 1, _ => exact ⟨(0, true), rfl⟩
  face_surj := by
    intro ⟨f, hf⟩
    match f, hf with
    | 0, _ => exact ⟨(0, false), rfl⟩
    | 1, _ => exact ⟨(0, true), rfl⟩
  face_invariant := by
    intro ⟨e, b⟩
    fin_cases e <;> cases b <;> decide
  face_transitive := by
    intro ⟨e1, b1⟩ ⟨e2, b2⟩ h
    fin_cases e1 <;> cases b1 <;> fin_cases e2 <;> cases b2 <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, by decide⟩ | exact absurd h (by decide)
  connected := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    match u, hu, v, hv with
    | 0, _, 0, _ => exact Relation.ReflTransGen.refl
    | 1, _, 1, _ => exact Relation.ReflTransGen.refl
    | 0, _, 1, _ => exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    | 1, _, 0, _ => exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  euler_sphere := by decide

theorem sanity_dipole2_flow :
    IsEdgeConnected dipole2 2 ∧
    ∃ f : Fin dipole2.E → Int, IsCircularFlow dipole2 4 1 f := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro S hne hnu
    have hcard : S.card = 1 := by
      have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hne
      have h2 : S.card < 2 := by
        by_contra hge
        push Not at hge
        have hle : S.card ≤ 2 := by
          simpa [dipole2] using Finset.card_le_univ S
        have hEq : S.card = Fintype.card (Fin dipole2.V) := by
          simp only [Fintype.card_fin]
          change S.card = 2
          omega
        exact hnu (Finset.eq_univ_of_card S hEq)
      omega
    rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
    change 2 ≤ (Finset.univ.filter (fun e : Fin 2 =>
      ((0 : Fin 2) ∈ ({v} : Finset (Fin 2)) ∧ (1 : Fin 2) ∉ ({v} : Finset (Fin 2))) ∨
      ((0 : Fin 2) ∉ ({v} : Finset (Fin 2)) ∧ (1 : Fin 2) ∈ ({v} : Finset (Fin 2))))).card
    fin_cases v <;> decide
  · refine ⟨fun e : Fin dipole2.E => if e.val = 0 then 1 else -1, ?_, ?_⟩
    · intro ⟨val, hval⟩
      match val, hval with
      | 0, _ => simp; decide
      | 1, _ => simp; decide
    · intro ⟨v, hv⟩
      match v, hv with
      | 0, _ => decide +revert
      | 1, _ => decide +revert

end DriveCurated.Batch195.FM586
