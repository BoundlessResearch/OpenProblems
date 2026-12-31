import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# TC1182: Triangle Expansion Upper Bound for Four-Perfect-Matching Cover Index in Bridgeless Cubic Graphs

Source: Giuseppe Mazzuoccolo and Vahan Mkrtchyan,
"Expanding vertices to triangles in cubic graphs", `arXiv:2504.19201v1` [math.CO] (27 Apr 2025),
Section 3 and Conjecture 8 (Section 3.2).

Throughout [arXiv:2504.19201v1], graphs are finite, undirected, and loopless (parallel edges
are permitted; simple graphs are those without parallel edges). Given a bridgeless cubic
multigraph `G` and a subset `U ⊆ V(G)`, let `G_U` denote the cubic multigraph obtained by
expanding every vertex `u ∈ U` into a triangle whose three vertices inherit the three edges
formerly incident to `u`. Let `T(G)` be the minimum cardinality `|U|` such that `E(G_U)` can
be covered by four perfect matchings. Conjecture 8 asserts that `T(G) ≤ |V(G)| / 10` for
every bridgeless cubic multigraph `G` (tight on the Petersen graph `P₁₀`, where `|V| = 10`
and `T(P₁₀) = 1`).
-/

namespace DriveCurated.Batch231.TC1182

/-- A finite loopless cubic multigraph on vertex type `V` and edge type `E`, where each
    edge `e` has unordered distinct endpoints `ends e : Sym2 V` and every vertex is
    incident to exactly three edges. -/
structure CubicMultigraph (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  ends : E → Sym2 V
  loopless : ∀ e : E, ¬ (ends e).IsDiag
  cubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3

/-- Adjacency in `G \ {e₀}`: distinct vertices `u ≠ v` joined by some edge `e ≠ e₀`. -/
def AdjWithout {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (e₀ : E) (u v : V) : Prop :=
  ∃ e : E, e ≠ e₀ ∧ G.ends e = s(u, v)

/-- `G` is bridgeless if deleting any single edge leaves its endpoints connected in `G \ {e}`. -/
def IsBridgeless {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) : Prop :=
  ∀ e : E, ∀ u v : V, G.ends e = s(u, v) → Relation.ReflTransGen (AdjWithout G e) u v

/-- Vertex type of the triangle-expanded cubic multigraph `G_U`: unexpanded vertices `v ∉ U`
    together with three triangle vertices `(u, 0), (u, 1), (u, 2)` for each `u ∈ U`. -/
abbrev ExpVertex {V : Type*} (U : Finset V) :=
  {v : V // v ∉ U} ⊕ (↥U × Fin 3)

/-- Edge type of `G_U`: the original edges `E` together with three new triangle edges per
    expanded vertex `u ∈ U`. -/
abbrev ExpEdge {V : Type*} (E : Type*) (U : Finset V) :=
  E ⊕ (↥U × Fin 3)

/-- Incidence relation of the expanded cubic multigraph `G_U`, where `attach u` assigns
    the three edges originally incident to `u ∈ U` bijectively to the three corners
    `0, 1, 2` of the triangle replacing `u`, and triangle edge `(u, t)` connects corners
    `t` and `t + 1` in `Fin 3`. -/
def ExpIncident {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (U : Finset V)
    (attach : ∀ u : ↥U, {e : E // u.1 ∈ G.ends e} ≃ Fin 3) :
    ExpEdge E U → ExpVertex U → Prop
  | .inl e, .inl v => v.1 ∈ G.ends e
  | .inl e, .inr (u, k) => ∃ hmem : u.1 ∈ G.ends e, attach u ⟨e, hmem⟩ = k
  | .inr (u, t), .inr (u', k) => u = u' ∧ (k = t ∨ k = t + 1)
  | .inr _, .inl _ => False

noncomputable instance instDecidableExpIncident
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultigraph V E) (U : Finset V)
    (attach : ∀ u : ↥U, {e : E // u.1 ∈ G.ends e} ≃ Fin 3) :
    DecidableRel (ExpIncident G U attach) := by
  classical
  infer_instance

/-- A subset `M` of edges is a perfect matching with respect to an incidence relation `Inc`
    if every vertex is incident to exactly one edge in `M`. -/
def IsPerfectMatching {V' E' : Type*} [Fintype E']
    (Inc : E' → V' → Prop) [DecidableRel Inc] (M : Finset E') : Prop :=
  ∀ w : V', (M.filter (fun e => Inc e w)).card = 1

/-- `E(G_U)` can be covered by four perfect matchings. -/
noncomputable def HasFourPMCover {V' E' : Type*} [Fintype E']
    (Inc : E' → V' → Prop) [DecidableRel Inc] : Prop :=
  ∃ M : Fin 4 → Finset E',
    (∀ i : Fin 4, IsPerfectMatching Inc (M i)) ∧
    (∀ e : E', ∃ i : Fin 4, e ∈ M i)

/-- **Open Problem TC1182** (Mazzuoccolo and Mkrtchyan `arXiv:2504.19201v1`, Conjecture 8):
    For every finite loopless bridgeless cubic multigraph `G` on `n` vertices and `m` edges,
    there exists a vertex subset `U ⊆ V(G)` of size `|U| ≤ n / 10` (i.e., `10 * |U| ≤ n`) such
    that the triangle-expanded graph `G_U` admits a cover of its edge set by four perfect
    matchings. -/
def TriangleExpansionFourPMConjecture : Prop :=
  ∀ (n m : ℕ) (G : CubicMultigraph (Fin n) (Fin m)),
    IsBridgeless G →
    ∃ (U : Finset (Fin n))
      (attach : ∀ u : ↥U, {e : Fin m // u.1 ∈ G.ends e} ≃ Fin 3),
      10 * U.card ≤ n ∧ HasFourPMCover (ExpIncident G U attach)

/-- The 2-vertex 3-edge dipole multigraph `Θ₂` (`V = Fin 2`, `E = Fin 3`, three parallel edges). -/
def theta2 : CubicMultigraph (Fin 2) (Fin 3) where
  ends _ := s(0, 1)
  loopless _ := by simp [Sym2.mk_isDiag_iff]
  cubic v := by fin_cases v <;> decide

/-- Sanity check: `Θ₂` is bridgeless and already covered by four perfect matchings with
    `U = ∅` (so `T(Θ₂) = 0 ≤ 2 / 10`). -/
theorem sanity_theta2_bridgeless_fourPM :
    IsBridgeless theta2 ∧
    ∃ (attach : ∀ u : ↥(∅ : Finset (Fin 2)), {e : Fin 3 // u.1 ∈ theta2.ends e} ≃ Fin 3),
      HasFourPMCover (ExpIncident theta2 ∅ attach) := by
  refine ⟨?_, ?_⟩
  · intro e u v he
    have huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      have h' : (0 = u ∧ 1 = v) ∨ (0 = v ∧ 1 = u) := by
        simpa [theta2, Sym2.eq_iff] using he
      rcases h' with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨h0.symm, h1.symm⟩
      · exact Or.inr ⟨h1.symm, h0.symm⟩
    have he1 : ∃ e' : Fin 3, e' ≠ e := by
      fin_cases e
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases he1 with ⟨e', hne⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨e', hne, rfl⟩
    · exact Relation.ReflTransGen.single ⟨e', hne, by simp [theta2, Sym2.eq_swap]⟩
  · refine ⟨fun u => False.elim (Finset.notMem_empty u.1 u.2), ?_⟩
    classical
    let M : Fin 4 → Finset (ExpEdge (Fin 3) (∅ : Finset (Fin 2))) := fun i =>
      if h : i.1 < 3 then {Sum.inl ⟨i.1, h⟩} else {Sum.inl 0}
    refine ⟨M, ?_, ?_⟩
    · intro i w
      rcases w with ⟨v, hv⟩ | ⟨⟨u, hu⟩, _⟩
      · fin_cases i <;> fin_cases v <;>
          simp [M, Finset.filter_singleton, ExpIncident, theta2]
      · exact False.elim (Finset.notMem_empty u hu)
    · intro e
      rcases e with e | ⟨⟨u, hu⟩, _⟩
      · refine ⟨⟨e.1, by omega⟩, ?_⟩
        fin_cases e <;> simp [M]
      · exact False.elim (Finset.notMem_empty u hu)

end DriveCurated.Batch231.TC1182
