/-!
# TC1157: Girth 7 Bound for Connected Well-ve-Covered Graphs (Conjecture 5.6)

Primary source:
  Yasemin Büyükçolak and Kirsti Kuenzel,
  "Girth Bounds for Well-ve-Covered Graphs",
  arXiv:2612.08962v1 [math.CO] (5 Dec 2026), Abstract & Section 5 (Conjecture 5.6).
  Note: Conjecture 5.5 (girth 8 with δ(G) ≥ 2) was resolved positively on Dec 13, 2026 by
  sakusakushiitake ("Well-ve-covered graphs of girth at least eight"); this formalization
  states only the remaining open Conjecture 5.6 (girth 7 with δ(G) ≥ 3).
  URL: https://arxiv.org/abs/2612.08962

Verbatim open quote (arXiv:2612.08962v1, Section 5, Conjectures 5.5 and 5.6):
  "Conjecture 5.5. There is no connected well-ve-covered graph G with δ(G) ≥ 2 and g(G) = 8."
  "Conjecture 5.6. There is no connected well-ve-covered graph G with δ(G) ≥ 3 and g(G) = 7."

Formalization notes:
  - Fixes two definitional omissions in Batch 225 `Domain6_TheoryCS.lean`:
    1. `IsWellVeCovered` now requires `IsIndependent G D` on minimal vertex-edge dominating sets
       (as opposed to well-ve-dominated graphs, which drop independence and form a strictly smaller
       subclass by Proposition 5.4 of `arXiv:2612.08962v1`).
    2. Adds `IsConnected G` matching the explicit hypothesis of Conjectures 5.5 and 5.6.
  - Sanity theorem `sanity_K3_well_ve_covered` verifies `IsConnected`, `MinDegAtLeast`, and
    `IsWellVeCovered` on `K₃`.
-/

namespace DriveCurated.Batch225.TC1157

/-- A finite simple undirected graph on `Fin n`. -/
structure UGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Degree of a vertex in `UGraph n`. -/
def deg {n : Nat} (G : UGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Minimum degree at least `d`. -/
def MinDegAtLeast {n : Nat} (G : UGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, deg G v ≥ d

/-- Existence of a walk of length `d` between `u` and `v` in `G`. -/
def HasPathOfLen {n : Nat} (G : UGraph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ w : Fin n, G.adj u w = true ∧ HasPathOfLen G d w v

/-- Connectedness of `G`. -/
def IsConnected {n : Nat} (G : UGraph n) : Prop :=
  ∀ u v : Fin n, ∃ d : Nat, HasPathOfLen G d u v

/-- A simple cycle of length `k ≥ 3` in `G`. -/
def HasCycleOfLen {n : Nat} (G : UGraph n) (k : Nat) : Prop :=
  ∃ hk : k ≥ 3,
    ∃ cyc : Fin k → Fin n,
      (∀ i j, cyc i = cyc j → i = j) ∧
      (∀ i : Fin k, G.adj (cyc i) (cyc ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)

/-- Graph `G` has girth `g` (`≥ 3`): it contains a cycle of length `g` and no shorter cycle. -/
def HasGirth {n : Nat} (G : UGraph n) (g : Nat) : Prop :=
  g ≥ 3 ∧ HasCycleOfLen G g ∧ ∀ k, 3 ≤ k → k < g → ¬ HasCycleOfLen G k

/-- Vertex `x` ve-dominates edge `(u, v)` if `x` is incident to `(u, v)` or adjacent to `u` or `v`. -/
def VeDominatesEdge {n : Nat} (G : UGraph n) (x u v : Fin n) : Prop :=
  x = u ∨ x = v ∨ G.adj x u = true ∨ G.adj x v = true

/-- Vertex subset `D` is a vertex-edge dominating (ve-dominating) set of `G`. -/
def IsVeDomSet {n : Nat} (G : UGraph n) (D : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → ∃ x : Fin n, D x = true ∧ VeDominatesEdge G x u v

/-- Vertex subset `D` is an independent set in `G`. -/
def IsIndependent {n : Nat} (G : UGraph n) (D : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, D u = true → D v = true → G.adj u v = false

/-- Cardinality of a vertex subset. -/
def subsetSize {n : Nat} (D : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun v => D v)).length

/-- `D` is a minimal independent ve-dominating set of `G` (since every subset of an independent
    set is independent, minimality among independent ve-dominating sets agrees with checking
    proper subsets are not ve-dominating). -/
def IsMinimalIndepVeDomSet {n : Nat} (G : UGraph n) (D : Fin n → Bool) : Prop :=
  IsIndependent G D ∧
  IsVeDomSet G D ∧
  ∀ x : Fin n, D x = true → ¬ IsVeDomSet G (fun y => if y = x then false else D y)

/-- A graph `G` is well-ve-covered iff all minimal independent ve-dominating sets have equal size. -/
def IsWellVeCovered {n : Nat} (G : UGraph n) : Prop :=
  ∀ D1 D2 : Fin n → Bool,
    IsMinimalIndepVeDomSet G D1 → IsMinimalIndepVeDomSet G D2 → subsetSize D1 = subsetSize D2

/-- TC1157 Open Problem (`arXiv:2612.08962v1`, Conjecture 5.6):
    No connected well-ve-covered graph has `δ(G) ≥ 3` and `g(G) = 7`. -/
def NoGirth7WellVeCovered : Prop :=
  ¬ ∃ (n : Nat) (G : UGraph n),
      n ≥ 1 ∧ IsConnected G ∧ MinDegAtLeast G 3 ∧ HasGirth G 7 ∧ IsWellVeCovered G

/-- Sanity witness for TC1157: `K₃` is connected, has minimum degree `2`, and is well-ve-covered. -/
theorem sanity_K3_well_ve_covered :
    ∃ G : UGraph 3, IsConnected G ∧ MinDegAtLeast G 2 ∧ IsWellVeCovered G := by
  let G : UGraph 3 := {
    adj := fun u v => decide (u ≠ v)
    symm := fun u v => by
      by_cases h : u = v
      · subst h; simp
      · have h' : v ≠ u := Ne.symm h
        simp [h, h']
    loopless := fun u => by simp
  }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst huv; exact ⟨0, rfl⟩
    · exact ⟨1, v, by simp [G, huv], rfl⟩
  · intro v
    match v with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
  · have hsing : ∀ x : Fin 3, IsVeDomSet G (fun y => decide (y = x)) := by
      intro x u v _
      refine ⟨x, by simp, ?_⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (Or.inr (Or.inl (by simp [G, hxu])))
    have hmin_size : ∀ D : Fin 3 → Bool, IsMinimalIndepVeDomSet G D → subsetSize D = 1 := by
      intro D ⟨_, hD, hmin⟩
      have hne : ∃ x : Fin 3, D x = true := by
        rcases hD ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) with ⟨x, hx, _⟩
        exact ⟨x, hx⟩
      rcases hne with ⟨x, hx⟩
      have honly : ∀ y : Fin 3, D y = true → y = x := by
        intro y hy
        by_cases hyx : y = x
        · exact hyx
        · exfalso
          apply hmin y hy
          intro u v huv
          rcases hsing x u v huv with ⟨z, hz, hdom⟩
          have hzx : z = x := of_decide_eq_true hz
          rw [hzx] at hdom
          refine ⟨x, ?_, hdom⟩
          have hxy : x ≠ y := Ne.symm hyx
          simp [hxy, hx]
      have hDeq : D = (fun y => decide (y = x)) := by
        funext y
        by_cases hy : D y = true
        · have hyx := honly y hy
          subst hyx
          simp [hy]
        · have hfalse : D y = false := Bool.eq_false_iff.mpr hy
          have hyx : y ≠ x := by
            intro heq; subst heq; exact hy hx
          simp [hfalse, hyx]
      rw [hDeq]
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    intro D1 D2 h1 h2
    rw [hmin_size D1 h1, hmin_size D2 h2]

end DriveCurated.Batch225.TC1157
