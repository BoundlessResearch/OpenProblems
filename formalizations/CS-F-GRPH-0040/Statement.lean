/-!
# Open Problem CS-F-GRPH-0040: Hedetniemi for Shannon OR-Capacity

## Problem Statement
For a finite simple graph `G`, its `r`-fold OR-product `G^{∨ r}` has vertex set `V(G)^r`
where two `r`-tuples are adjacent iff they are adjacent in at least one coordinate. The
Shannon OR-capacity of `G` is
  `C_OR(G) = lim_{r → ∞} ω(G^{∨ r})^{1/r} = sup_{r ≥ 1} ω(G^{∨ r})^{1/r}`
(equality with the supremum holds by supermultiplicativity `ω(G^{∨ (r + s)}) ≥ ω(G^{∨ r}) · ω(G^{∨ s})`),
where `ω` denotes the clique number. Let `G × H` denote the categorical (tensor) product
of finite graphs.

Zeiss (arXiv:2610.41977, October 2026) disproved the Hedetniemi-type identity
`C_OR(G × H) = min {C_OR(G), C_OR(H)}` and left open whether the product capacity must
still tend to infinity whenever both factor capacities tend to infinity: if `(G_n)` and
`(H_n)` are sequences of finite graphs with `C_OR(G_n) → ∞` and `C_OR(H_n) → ∞`, must
`C_OR(G_n × H_n) → ∞`?

Because `C_OR(G) = sup_{r ≥ 1} ω(G^{∨ r})^{1/r}`, for every natural threshold `M`,
`C_OR(G) > M` holds iff there exists `r ≥ 1` such that `G^{∨ r}` has a clique of size
`M^r + 1`.

## References
- Zeiss,
  *Hedetniemi's conjecture for Shannon OR-capacity: counterexamples and asymptotic separation*,
  arXiv:2610.41977 (October 2026).
-/

namespace Boundless.Curated.CS_F_GRPH_0040

/-! ### Finite Simple Graphs, Categorical Product, and OR-Power Cliques -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph : Type where
  n : Nat
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Categorical (tensor) product `G × H` on vertex set `Fin (G.n * H.n)` (via standard
row-major indexing `(i / H.n, i % H.n)` when `0 < H.n`, empty when `G.n = 0` or `H.n = 0`). -/
def catProd (G H : FinGraph) : FinGraph where
  n := G.n * H.n
  adj u v :=
    if hH : 0 < H.n then
      let u1 : Fin G.n := ⟨u.val / H.n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm G.n H.n))⟩
      let u2 : Fin H.n := ⟨u.val % H.n, Nat.mod_lt u.val hH⟩
      let v1 : Fin G.n := ⟨v.val / H.n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm G.n H.n))⟩
      let v2 : Fin H.n := ⟨v.val % H.n, Nat.mod_lt v.val hH⟩
      G.adj u1 v1 && H.adj u2 v2
    else
      false
  symm u v := by
    by_cases hH : 0 < H.n
    · simp [hH, G.symm, H.symm]
    · simp [hH]
  loopless u := by
    by_cases hH : 0 < H.n
    · simp [hH, G.loopless, H.loopless]
    · simp [hH]

/-- Two `r`-tuples `x, y : Fin r → Fin G.n` are adjacent in the `r`-fold OR-product
`G^{∨ r}` iff they are adjacent in `G` in at least one coordinate. -/
def orPowerAdj (G : FinGraph) (r : Nat) (x y : Fin r → Fin G.n) : Prop :=
  ∃ i : Fin r, G.adj (x i) (y i) = true

/-- `G^{∨ r}` contains a clique of size `k`, witnessed by an injective family of `k`
vertices pairwise adjacent in `G^{∨ r}`. -/
def hasOrPowerClique (G : FinGraph) (r k : Nat) : Prop :=
  ∃ f : Fin k → (Fin r → Fin G.n),
    (∀ a b : Fin k, a ≠ b → f a ≠ f b) ∧
    (∀ a b : Fin k, a ≠ b → orPowerAdj G r (f a) (f b))

/-- Exact integer characterization of `C_OR(G) > M`: by supermultiplicativity of
`r ↦ ω(G^{∨ r})`, `C_OR(G) = sup_{r ≥ 1} ω(G^{∨ r})^{1/r} > M` iff there exists `r ≥ 1`
such that `ω(G^{∨ r}) ≥ M^r + 1`. -/
def orCapacityGt (G : FinGraph) (M : Nat) : Prop :=
  ∃ r : Nat, 1 ≤ r ∧ hasOrPowerClique G r (M ^ r + 1)

/-- The sequence of graphs `(G_n)` has `C_OR(G_n) → ∞`. -/
def orCapacityTendsToInf (G : Nat → FinGraph) : Prop :=
  ∀ M : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → orCapacityGt (G n) M

/-! ### Open Problem Statement -/

/-- **Hedetniemi's Conjecture (Divergence Version) for Shannon OR-Capacity**:
For any sequences `(G_n)` and `(H_n)` of finite simple graphs, if `C_OR(G_n) → ∞` and
`C_OR(H_n) → ∞`, then `C_OR(G_n × H_n) → ∞`. -/
def OpenProblem : Prop :=
  ∀ G H : Nat → FinGraph,
    orCapacityTendsToInf G →
    orCapacityTendsToInf H →
    orCapacityTendsToInf (fun n => catProd (G n) (H n))

end Boundless.Curated.CS_F_GRPH_0040
