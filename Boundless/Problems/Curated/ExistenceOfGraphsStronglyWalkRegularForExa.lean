/-!
# FM622 — Existence of Graphs Strongly ℓ-Walk-Regular for Exactly One ℓ ≠ 3

Primary source:
  Edwin R. van Dam and Gholamreza R. Omidi (2013),
  "Strongly walk-regular graphs",
  J. Combin. Theory Ser. A 120(4):803-810 (arXiv:1208.3067v2 [math.CO], January 2013),
  Abstract and Section 4 ("Graphs with four eigenvalues").
  URL: https://arxiv.org/abs/1208.3067

Verbatim open quote (`1208.3067.tex` L82-85, Abstract):
  "It however remains open whether there are any graphs that are strongly
   $\ell$-walk-regular for only one particular $\ell$ different from $3$."
Also Section 4 (`1208.3067.tex` L428-429):
  "It thus remains open whether there are strongly $\ell$-walk-regular graphs with
   $\ell>3$ that are not strongly $m$-walk-regular for all odd $m \neq \ell$."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 213 `FoundationalMath.lean` by dropping unnecessary `v4.37.0-rc1` Mathlib
    real/trigonometric/`BigOperators` imports, using decidable
    Boolean adjacency `Fin n → Fin n → Bool` with recursive `finSum`, and adding verified
    non-vacuity sanity theorems for `K_2 ∪ K_1` (strongly 3- and 5-walk-regular, not
    strongly 2-walk-regular) and `K_3` (strongly 2- and 3-walk-regular).
-/

namespace DriveCurated.Batch213.FM622

/-- A finite simple undirected graph on vertex set `Fin n` with decidable Boolean adjacency. -/
structure FiniteSimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Recursive finite sum of natural numbers indexed by `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Number of walks of length `ell` from `u` to `v` in `G`. -/
def walkCount {n : Nat} (G : FiniteSimpleGraph n) : Nat → Fin n → Fin n → Nat
  | 0, u, v => if u = v then 1 else 0
  | ell + 1, u, v =>
      finSum n fun w => (if G.adj u w then 1 else 0) * walkCount G ell w v

/-- `G` is **strongly `ell`-walk-regular** if the number of walks of length `ell` from `u` to
    `v` depends only on whether `u = v`, `u` is adjacent to `v`, or `u` and `v` are distinct
    non-adjacent vertices (`1208.3067.tex` Sec. 2). -/
def IsStronglyWalkRegular {n : Nat} (G : FiniteSimpleGraph n) (ell : Nat) : Prop :=
  ∃ (a b c : Nat),
    ∀ u v : Fin n,
      (u = v → walkCount G ell u v = c) ∧
      (G.adj u v = true → walkCount G ell u v = a) ∧
      (u ≠ v → G.adj u v = false → walkCount G ell u v = b)

/-- **Open Problem FM622 (`arXiv:1208.3067v2`, Abstract & Section 4):**
    Does there exist a finite simple graph `G` and an integer `ell ≥ 2` with `ell ≠ 3`
    such that `G` is strongly `ell`-walk-regular and is NOT strongly `ell'`-walk-regular
    for any other integer `ell' ≥ 2` (`ell' ≠ ell`)? -/
def UniquelyStronglyWalkRegularGraphNe3 : Prop :=
  ∃ (n ell : Nat) (G : FiniteSimpleGraph n),
    1 ≤ n ∧ 2 ≤ ell ∧ ell ≠ 3 ∧
    IsStronglyWalkRegular G ell ∧
    ∀ (ell' : Nat), 2 ≤ ell' → ell' ≠ ell → ¬ IsStronglyWalkRegular G ell'

/-! ### Non-Vacuity Sanity Theorems -/

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ x : Fin 3, P x := by
  intro x
  rcases x with ⟨_ | _ | _ | m, hm⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private theorem fin3_forall2 {P : Fin 3 → Fin 3 → Prop}
    (h00 : P ⟨0, by omega⟩ ⟨0, by omega⟩)
    (h01 : P ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h02 : P ⟨0, by omega⟩ ⟨2, by omega⟩)
    (h10 : P ⟨1, by omega⟩ ⟨0, by omega⟩)
    (h11 : P ⟨1, by omega⟩ ⟨1, by omega⟩)
    (h12 : P ⟨1, by omega⟩ ⟨2, by omega⟩)
    (h20 : P ⟨2, by omega⟩ ⟨0, by omega⟩)
    (h21 : P ⟨2, by omega⟩ ⟨1, by omega⟩)
    (h22 : P ⟨2, by omega⟩ ⟨2, by omega⟩) :
    ∀ u v : Fin 3, P u v := by
  refine fin3_cases ?_ ?_ ?_
  · exact fin3_cases h00 h01 h02
  · exact fin3_cases h10 h11 h12
  · exact fin3_cases h20 h21 h22

private theorem diag_swr {n ell a b c : Nat} {G : FiniteSimpleGraph n} {u : Fin n}
    (hc : walkCount G ell u u = c) :
    (u = u → walkCount G ell u u = c) ∧
    (G.adj u u = true → walkCount G ell u u = a) ∧
    (u ≠ u → G.adj u u = false → walkCount G ell u u = b) :=
  ⟨fun _ => hc,
   (fun h => by rw [G.loopless u] at h; cases h),
   fun hne _ => absurd rfl hne⟩

private theorem adj_swr {n ell a b c : Nat} {G : FiniteSimpleGraph n} {u v : Fin n}
    (huv : u.val ≠ v.val) (hadj : G.adj u v = true) (ha : walkCount G ell u v = a) :
    (u = v → walkCount G ell u v = c) ∧
    (G.adj u v = true → walkCount G ell u v = a) ∧
    (u ≠ v → G.adj u v = false → walkCount G ell u v = b) :=
  ⟨fun h => absurd (congrArg Fin.val h) huv,
   fun _ => ha,
   fun _ h => by rw [hadj] at h; cases h⟩

private theorem nonadj_swr {n ell a b c : Nat} {G : FiniteSimpleGraph n} {u v : Fin n}
    (huv : u.val ≠ v.val) (hnadj : G.adj u v = false) (hb : walkCount G ell u v = b) :
    (u = v → walkCount G ell u v = c) ∧
    (G.adj u v = true → walkCount G ell u v = a) ∧
    (u ≠ v → G.adj u v = false → walkCount G ell u v = b) :=
  ⟨fun h => absurd (congrArg Fin.val h) huv,
   (fun h => by rw [hnadj] at h; cases h),
   fun _ _ => hb⟩

/-- Disjoint union `K_2 ∪ K_1` on `Fin 3` (`0—1` edge, `2` isolated). -/
private abbrev sanityK2U1 : FiniteSimpleGraph 3 where
  adj := fun u v => (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0)
  symm := fin3_forall2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  loopless := fin3_cases (by decide) (by decide) (by decide)

/-- Complete graph `K_3` on `Fin 3`. -/
private abbrev sanityK3 : FiniteSimpleGraph 3 where
  adj := fun u v => !(u.val == v.val)
  symm := fin3_forall2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  loopless := fin3_cases (by decide) (by decide) (by decide)

/-- Sanity witness 1: `K_2 ∪ K_1` is strongly `3`-walk-regular with parameters `(1, 0, 0)`. -/
theorem fm622_sanity_k2u1_swr3 : IsStronglyWalkRegular sanityK2U1 3 := by
  exact ⟨1, 0, 0, fin3_forall2
    (diag_swr (by decide))
    (adj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (adj_swr (by decide) (by decide) (by decide))
    (diag_swr (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (diag_swr (by decide))⟩

/-- Sanity witness 2: `K_2 ∪ K_1` is also strongly `5`-walk-regular with `(1, 0, 0)`,
    illustrating why disjoint unions of same-size complete bipartite graphs and isolated
    vertices are strongly `ell`-walk-regular for every odd `ell`. -/
theorem fm622_sanity_k2u1_swr5 : IsStronglyWalkRegular sanityK2U1 5 := by
  exact ⟨1, 0, 0, fin3_forall2
    (diag_swr (by decide))
    (adj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (adj_swr (by decide) (by decide) (by decide))
    (diag_swr (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (nonadj_swr (by decide) (by decide) (by decide))
    (diag_swr (by decide))⟩

/-- Sanity witness 3: `K_2 ∪ K_1` is NOT strongly `2`-walk-regular (since `walkCount 2` is `1`
    on `(0, 0)` and `0` on `(2, 2)`), confirming non-triviality of strong walk-regularity. -/
theorem fm622_sanity_k2u1_not_swr2 : ¬ IsStronglyWalkRegular sanityK2U1 2 := by
  rintro ⟨_, _, c, h⟩
  have h00 : walkCount sanityK2U1 2 ⟨0, by omega⟩ ⟨0, by omega⟩ = c :=
    (h ⟨0, by omega⟩ ⟨0, by omega⟩).1 rfl
  have h22 : walkCount sanityK2U1 2 ⟨2, by omega⟩ ⟨2, by omega⟩ = c :=
    (h ⟨2, by omega⟩ ⟨2, by omega⟩).1 rfl
  have hw00 : walkCount sanityK2U1 2 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
  have hw22 : walkCount sanityK2U1 2 ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := rfl
  rw [hw00] at h00
  rw [hw22] at h22
  omega

/-- Sanity witness 4: `K_3` is strongly `2`-walk-regular (`(1, 0, 2)`) and strongly
    `3`-walk-regular (`(3, 0, 2)`). -/
theorem fm622_sanity_k3_swr2_swr3 :
    IsStronglyWalkRegular sanityK3 2 ∧ IsStronglyWalkRegular sanityK3 3 := by
  refine ⟨?_, ?_⟩
  · exact ⟨1, 0, 2, fin3_forall2
      (diag_swr (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (diag_swr (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (diag_swr (by decide))⟩
  · exact ⟨3, 0, 2, fin3_forall2
      (diag_swr (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (diag_swr (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (adj_swr (by decide) (by decide) (by decide))
      (diag_swr (by decide))⟩

end DriveCurated.Batch213.FM622
