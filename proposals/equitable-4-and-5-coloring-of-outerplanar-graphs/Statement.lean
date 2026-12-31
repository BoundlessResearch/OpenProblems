namespace DriveCurated.Batch256.TC1282

/-- Adjacency representation of a graph on `n` vertices. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool

/-- Irreflexivity and symmetry conditions for a simple undirected graph. -/
def IsSimpleGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  (∀ u : Fin n, G.adj u u = false) ∧
  (∀ u v : Fin n, G.adj u v = G.adj v u)

/-- Computable membership test on `List (Fin n)`. -/
def memFin {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => if x = y then true else memFin x ys

/-- Computable duplicate-freeness test on `List (Fin n)`. -/
def noDupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => if memFin x xs then false else noDupFin xs

/-- Inductive walk relation inside a vertex subset `B`. -/
inductive WalkIn {n : Nat} (G : SimpleGraph n) (B : List (Fin n)) : Fin n → Fin n → Prop where
  | single (x : Fin n) : memFin x B = true → WalkIn G B x x
  | step (x y z : Fin n) :
      memFin x B = true → G.adj x y = true → WalkIn G B y z → WalkIn G B x z

/-- Connectedness of the subgraph induced by vertex list `B`. -/
def IsConnectedSubset {n : Nat} (G : SimpleGraph n) (B : List (Fin n)) : Prop :=
  ∀ x y : Fin n, memFin x B = true → memFin y B = true → WalkIn G B x y

/-- `H` is a graph minor of `G` via nonempty, pairwise disjoint, connected branch sets. -/
def HasMinor {n m : Nat} (G : SimpleGraph n) (H : SimpleGraph m) : Prop :=
  ∃ branch : Fin m → List (Fin n),
    (∀ u : Fin m, branch u ≠ []) ∧
    (∀ u : Fin m, IsConnectedSubset G (branch u)) ∧
    (∀ u v : Fin m, u ≠ v → ∀ x : Fin n, memFin x (branch u) = true → memFin x (branch v) = false) ∧
    (∀ u v : Fin m, H.adj u v = true →
      ∃ x y : Fin n, memFin x (branch u) = true ∧ memFin y (branch v) = true ∧ G.adj x y = true)

/-- Complete graph `K_4`. -/
def K4Graph : SimpleGraph 4 where
  adj u v := decide (u ≠ v)

/-- Complete bipartite graph `K_{2,3}`. -/
def K23Graph : SimpleGraph 5 where
  adj u v := decide ((u.val < 2 ∧ ¬ v.val < 2) ∨ (¬ u.val < 2 ∧ v.val < 2))

/-- A graph is outerplanar iff it avoids both `K_4` and `K_{2,3}` as minors. -/
def IsOuterplanar {n : Nat} (G : SimpleGraph n) : Prop :=
  ¬ HasMinor G K4Graph ∧ ¬ HasMinor G K23Graph

/-- Every vertex `v` belongs to an independent set of size at least `k`. -/
def LocalIndepAtLeast {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∀ v : Fin n, ∃ I : List (Fin n),
    noDupFin I = true ∧
    memFin v I = true ∧
    k ≤ I.length ∧
    ∀ x y : Fin n, memFin x I = true → memFin y I = true → G.adj x y = false

/-- Proper `s`-coloring of `G` whose color classes each have size `⌊n/s⌋` or `⌈n/s⌉`. -/
def HasEquitableColoring {n : Nat} (G : SimpleGraph n) (s : Nat) : Prop :=
  ∃ c : Fin n → Fin s,
    (∀ u v : Fin n, G.adj u v = true → c u ≠ c v) ∧
    ∀ k : Fin s,
      let sz := ((List.finRange n).filter (fun v => decide (c v = k))).length
      n / s ≤ sz ∧ sz ≤ n / s + (if n % s = 0 then 0 else 1)

/--
Open problem (`arXiv:2509.16123v2`, Cranston & Mahmoud, 2025, Conjecture 1):
For `s ∈ {4, 5}`, every outerplanar graph `G` with `min_{v ∈ V(G)} α_v(G) ≥ ⌊|G| / s⌋`
admits an equitable `s`-coloring.
-/
def TC1282_OuterplanarEquitable45Coloring : Prop :=
  ∀ s : Nat, (s = 4 ∨ s = 5) →
    ∀ (n : Nat) (G : SimpleGraph n),
      IsSimpleGraph G → IsOuterplanar G → LocalIndepAtLeast G (n / s) →
      HasEquitableColoring G s

/-! ## Sanity Checks -/

private def C4Graph : SimpleGraph 4 where
  adj u v := decide ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val)

theorem tc1282_sanity_c4_simple : IsSimpleGraph C4Graph := by
  refine ⟨?_, ?_⟩
  · intro u
    simp [C4Graph]
    have hu := u.isLt
    omega
  · intro u v
    by_cases h1 : (u.val + 1) % 4 = v.val <;>
    by_cases h2 : (v.val + 1) % 4 = u.val <;>
    simp [C4Graph, h1, h2]

theorem tc1282_sanity_c4_eq4color : HasEquitableColoring C4Graph 4 := by
  refine ⟨fun v => v, ?_, ?_⟩
  · intro u v huv heq
    subst heq
    have hirr := tc1282_sanity_c4_simple.1 u
    rw [huv] at hirr
    exact Bool.noConfusion hirr
  · intro k
    have hAll : ∀ k0 : Fin 4,
        4 / 4 ≤ ((List.finRange 4).filter (fun v => decide (v = k0))).length ∧
        ((List.finRange 4).filter (fun v => decide (v = k0))).length ≤
          4 / 4 + (if 4 % 4 = 0 then 0 else 1) := by
      decide
    exact hAll k

private theorem memFin_singleton_eq {n : Nat} {x u : Fin n} (h : memFin x [u] = true) : x = u := by
  by_cases hxu : x = u
  · exact hxu
  · dsimp [memFin] at h
    simp [hxu] at h

private theorem memFin_singleton_ne {n : Nat} {x v : Fin n} (h : x ≠ v) : memFin x [v] = false := by
  dsimp [memFin]
  simp [h]

theorem tc1282_sanity_k4_not_outerplanar : ¬ IsOuterplanar K4Graph := by
  intro hOuter
  apply hOuter.1
  refine ⟨fun u => [u], ?_, ?_, ?_, ?_⟩
  · intro u h
    cases h
  · intro u x y hx hy
    have hxu := memFin_singleton_eq hx
    have hyu := memFin_singleton_eq hy
    rw [hxu, hyu]
    exact WalkIn.single u (by dsimp [memFin]; simp)
  · intro u v huv x hx
    have hxu := memFin_singleton_eq hx
    subst hxu
    exact memFin_singleton_ne huv
  · intro u v huv
    refine ⟨u, v, ?_, ?_, huv⟩
    · dsimp [memFin]; simp
    · dsimp [memFin]; simp

end DriveCurated.Batch256.TC1282
