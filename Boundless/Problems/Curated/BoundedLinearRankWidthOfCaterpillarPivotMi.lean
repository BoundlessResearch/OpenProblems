import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Open Problem TC1187: Bounded Linear Rank-Width of Caterpillar-Pivot-Minor-Free Graphs

Primary source: Konrad K. Dabrowski, François Dross, Jisu Jeong, Mamadou Moustapha Kanté,
O-joung Kwon, Sang-il Oum, and Daniël Paulusma,
"Tree pivot-minors and linear rank-width", *SIAM J. Discrete Math.* (and `arXiv:2008.00561v2`
[math.CO], 11 Aug 2021), Abstract and Conjecture 3 (Section 1).

A finite simple graph `H` is a *pivot-minor* of `G` if `H` is isomorphic to an induced
subgraph of a graph obtained from `G` by a finite sequence of edge pivots `G ∧ uv = G * u * v * u`
(where `G * u` denotes local complementation at vertex `u`). The *linear rank-width* `lrw(G)`
is the minimum over all linear vertex orderings `π` of the maximum `𝔽₂`-cut-rank
`max_t rank_{𝔽₂}(A_G[π([0, t)), π([t, n))])`.

Dabrowski et al. proved that if a tree `T` is not a caterpillar then `T`-pivot-minor-free
graphs can have unbounded linear rank-width, confirmed boundedness for caterpillars of
order `≤ 4` and within distance-hereditary graphs, and conjectured (Conjecture 3) that for
every caterpillar `T`, the class of `T`-pivot-minor-free graphs has bounded linear rank-width.
-/

namespace DriveCurated.Batch232.TC1187

open SimpleGraph Matrix
open scoped Classical

/-- Local complementation `G * u` toggles adjacency between every pair of distinct
    neighbors of `u` in `G`. -/
def localComp {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ if x ≠ u ∧ y ≠ u ∧ G.Adj u x ∧ G.Adj u y then ¬ G.Adj x y else G.Adj x y
  symm := ⟨fun x y => by
    rintro ⟨hne, hxy⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hc : y ≠ u ∧ x ≠ u ∧ G.Adj u y ∧ G.Adj u x
    · have hc' : x ≠ u ∧ y ≠ u ∧ G.Adj u x ∧ G.Adj u y := ⟨hc.2.1, hc.1, hc.2.2.2, hc.2.2.1⟩
      rw [ite_eq_left hc]
      rw [ite_eq_left hc'] at hxy
      exact fun ha => hxy ha.symm
    · have hc' : ¬ (x ≠ u ∧ y ≠ u ∧ G.Adj u x ∧ G.Adj u y) := fun h =>
        hc ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
      rw [ite_eq_right hc]
      rw [ite_eq_right hc'] at hxy
      exact hxy.symm⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Edge pivot `G ∧ uv = ((G * u) * v) * u`. -/
def edgePivot {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  localComp (localComp (localComp G u) v) u

/-- Pivot equivalence on graphs over `Fin n`: reflexive-transitive closure of pivoting along
    existing edges. -/
inductive PivotEquiv {n : ℕ} : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop
  | refl (G : SimpleGraph (Fin n)) : PivotEquiv G G
  | step {G₁ G₂ : SimpleGraph (Fin n)} (u v : Fin n) :
      G₂.Adj u v → PivotEquiv G₁ G₂ → PivotEquiv G₁ (edgePivot G₂ u v)

/-- `T` is a pivot-minor of `G` if `T` embeds as an induced subgraph of a graph pivot-equivalent
    to `G`. -/
def IsPivotMinor {m n : ℕ} (T : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ G' : SimpleGraph (Fin n), PivotEquiv G G' ∧
    ∃ f : Fin m ↪ Fin n, ∀ x y : Fin m, T.Adj x y ↔ G'.Adj (f x) (f y)

/-- A finite simple graph `T` is a *caterpillar* if it is a tree possessing a spine path `p`
    such that every vertex outside `p` is adjacent to a vertex on `p`. -/
def IsCaterpillar {m : ℕ} (T : SimpleGraph (Fin m)) : Prop :=
  T.IsTree ∧
  ∃ (u v : Fin m) (p : T.Walk u v), p.IsPath ∧
    ∀ w : Fin m, w ∈ p.support ∨ ∃ x ∈ p.support, T.Adj w x

/-- Binary cut matrix across prefix position `t` along linear vertex ordering `π`. Only the
    top-left `t × (n - t)` off-diagonal block is nonzero, so its `𝔽₂`-rank equals the exact
    cut-rank of `π({0, ..., t - 1})`. -/
noncomputable def cutMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (t : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of (fun i j => if (i : ℕ) < t ∧ t ≤ (j : ℕ) ∧ G.Adj (π i) (π j) then 1 else 0)

/-- `G` has linear rank-width at most `c`. -/
def LinearRankWidthLe {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ t : ℕ, t ≤ n → (cutMatrix G π t).rank ≤ c

/-- **TC1187 (`arXiv:2008.00561v2`, Abstract & Conjecture 3 — Dabrowski et al.)**:
    For every caterpillar `T`, there exists `c : ℕ` such that every `T`-pivot-minor-free
    finite simple graph `G` has linear rank-width at most `c`. -/
def CaterpillarPivotMinorLinearRankWidthConjecture : Prop :=
  ∀ (m : ℕ) (T : SimpleGraph (Fin m)),
    IsCaterpillar T →
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ IsPivotMinor T G → LinearRankWidthLe G c

/-- Sanity check: the path `P₃ = (0-1-2)` is a caterpillar, and the 1-vertex edgeless graph
    `K₁` has linear rank-width at most `0`. -/
theorem tc1187_p3_and_k1_sanity :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun u v : Fin 3 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    IsCaterpillar P3 ∧ LinearRankWidthLe (⊥ : SimpleGraph (Fin 1)) 0 := by
  intro P3
  constructor
  · refine ⟨?_, 0, 2,
      SimpleGraph.Walk.cons' 0 1 2 (by simp [P3])
        (SimpleGraph.Walk.cons' 1 2 2 (by simp [P3]) .nil),
      ?_, ?_⟩
    · rw [SimpleGraph.isTree_iff]
      refine ⟨?_, ?_⟩
      · have h01 : P3.Adj 0 1 := by simp [P3]
        have h12 : P3.Adj 1 2 := by simp [P3]
        refine ⟨fun u v => ?_⟩
        fin_cases u <;> fin_cases v
        · exact ⟨.nil⟩
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact h01.symm.reachable
        · exact ⟨.nil⟩
        · exact h12.reachable
        · exact h12.symm.reachable.trans h01.symm.reachable
        · exact h12.symm.reachable
        · exact ⟨.nil⟩
      · intro v c hc
        have hcard3 : 3 ≤ c.edges.length := by
          simpa [c.length_edges] using hc.three_le_length
        have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
        have hsub : ∀ e ∈ c.edges, e ∈ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : P3.Adj a b := c.adj_of_mem_edges he
            fin_cases a <;> fin_cases b <;> simp_all [P3]
        have hlen_le : c.edges.length ≤ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card := by
          simpa [List.toFinset_card_of_nodup hnodup] using
            (Finset.card_le_card (Finset.subset_iff.mpr fun e he => hsub e (List.mem_toFinset.mp he)))
        have h2 : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card ≤ 2 :=
          Finset.card_le_two
        omega
    · exact SimpleGraph.Walk.IsPath.mk' (by simp)
    · intro w
      left
      fin_cases w <;> simp
  · refine ⟨Equiv.refl _, fun t _ => ?_⟩
    have hzero : cutMatrix (⊥ : SimpleGraph (Fin 1)) (Equiv.refl _) t = 0 := by
      ext i j
      simp [cutMatrix]
    rw [hzero, Matrix.rank_zero]

end DriveCurated.Batch232.TC1187
