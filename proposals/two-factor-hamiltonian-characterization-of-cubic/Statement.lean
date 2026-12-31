import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# TC1153: Two-Factor Hamiltonian Characterization of Cubic Bipartite Graphs

Primary source:
  Marién Abreu, Jan Goedgebeur, Jorik Jooken, Federico Romaniello, and Tibo Van den Eede,
  "The Gray graph is pseudo 2-factor isomorphic",
  arXiv:2504.12095v2 [math.CO] (updated 7 May 2026), Abstract & Section 1 (Conjecture 1.1),
  citing Funk, Jackson, Labbate, and Sheehan (J. Comb. Theory Ser. B 87(1), 2003, Conj. 3.2).
  URL: https://arxiv.org/abs/2504.12095

Verbatim open quote (arXiv:2504.12095v2, Abstract):
  "As a by-product of the computer searches performed for this paper, we have verified that
  the 2-factor Hamiltonian conjecture of Funk et al. [J. Comb. Theory, Ser. B. 87(1) (2003)
  138--144], which is still open, holds for cubic bipartite graphs of girth at least 8 up to
  52 vertices, and up to 42 vertices for any girth."

Formalization notes:
  - Uses Mathlib `SimpleGraph.IsBipartite` and `SimpleGraph.IsHamiltonian`.
  - `IsCubic G` asserts every vertex has degree `3`.
  - `IsTwoFactor G F` asserts `F ≤ G` is a spanning `2`-regular subgraph (`∀ v, F.degree v = 2`).
  - `IsTwoFactorHamiltonian G` asserts every `2`-factor `F` of `G` is Hamiltonian (`F.IsHamiltonian`).
  - `IsStarProductOf G G₁ G₂` captures the exact bijective star product
    `(G₁ - x) ∪ (G₂ - y) ∪ {(x₁, y₁), (x₂, y₂), (x₃, y₃)}` via an equivalence
    `e : Fin n ≃ {u : Fin n₁ // u ≠ x} ⊕ {v : Fin n₂ // v ≠ y}` and an `iff` edge condition,
    fixing the batch `Domain6` defect (where non-injective embeddings and extra cross-edges
    allowed non-2-factor-Hamiltonian `K_{5,5} - C_{10}` as a false `K₃,₃ * K₃,₃` witness).
  - `K33Graph` (`K_{3,3}`) and `HeawoodGraph` (Levi graph of the Fano plane `PG(2,2)`) are
    defined explicitly with computable adjacency.
  - `InFunkClass` is the inductive closure of `K33Graph` and `HeawoodGraph` under isomorphism
    and `IsStarProductOf`.
  - `TwoFactorHamiltonianConjecture` states Funk et al.'s cubic bipartite conjecture.
  - Sanity theorems prove `k33_isCubic`, `k33_isBipartite`, `heawood_isCubic`,
    `heawood_isBipartite`, and `isStarProductOf_card` (`n + 2 = n₁ + n₂`).
-/

namespace DriveCurated.Batch224.TC1153

/-- A finite simple graph `G` is cubic (`3`-regular) if every vertex has degree `3`. -/
def IsCubic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v : Fin n, G.degree v = 3

/-- `F` is a `2`-factor of `G` if `F ≤ G` and `F` is `2`-regular on `V(G)`. -/
def IsTwoFactor {n : ℕ} (G F : SimpleGraph (Fin n)) : Prop :=
  letI := Classical.decRel F.Adj
  F ≤ G ∧ ∀ v : Fin n, F.degree v = 2

/-- `G` is `2`-factor Hamiltonian if every `2`-factor `F` of `G` is a Hamiltonian cycle. -/
def IsTwoFactorHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ F : SimpleGraph (Fin n), IsTwoFactor G F → F.IsHamiltonian

/-- Exact bijective star product `(G₁, x) * (G₂, y)` (`arXiv:2504.12095v2`, Section 1):
deletes a degree-`3` vertex `x ∈ V(G₁)` with neighbors `xN 0, xN 1, xN 2` and a degree-`3`
vertex `y ∈ V(G₂)` with neighbors `yN 0, yN 1, yN 2`, takes the disjoint union of `G₁ - x` and
`G₂ - y`, and adds exactly the three matching edges `(xN i, yN i)`. -/
def IsStarProductOf {n n₁ n₂ : ℕ}
    (G : SimpleGraph (Fin n)) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) : Prop :=
  ∃ (x : Fin n₁) (y : Fin n₂)
    (xN : Fin 3 ↪ Fin n₁) (yN : Fin 3 ↪ Fin n₂)
    (e : Fin n ≃ {u : Fin n₁ // u ≠ x} ⊕ {v : Fin n₂ // v ≠ y}),
    (∀ u : Fin n₁, G₁.Adj x u ↔ ∃ i : Fin 3, xN i = u) ∧
    (∀ v : Fin n₂, G₂.Adj y v ↔ ∃ i : Fin 3, yN i = v) ∧
    ∀ a b : Fin n,
      G.Adj a b ↔
        match e a, e b with
        | .inl u₁, .inl u₂ => G₁.Adj u₁.1 u₂.1
        | .inr v₁, .inr v₂ => G₂.Adj v₁.1 v₂.1
        | .inl u, .inr v => ∃ i : Fin 3, xN i = u.1 ∧ yN i = v.1
        | .inr v, .inl u => ∃ i : Fin 3, xN i = u.1 ∧ yN i = v.1

/-- Complete bipartite graph `K_{3,3}` on `Fin 6` with parts `{0, 1, 2}` and `{3, 4, 5}`. -/
def K33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by omega⟩

instance (u v : Fin 6) : Decidable (K33Graph.Adj u v) :=
  inferInstanceAs (Decidable ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)))

/-- Point-line incidence predicate for the Fano plane `PG(2,2)` using the cyclic difference
set `{0, 1, 3} mod 7`. -/
def fanoInc (p l : ℕ) : Bool :=
  let d := (l + 7 - p) % 7
  d == 0 || d == 1 || d == 3

/-- The Heawood graph `H₀` (`14` vertices): the bipartite point-line incidence (Levi) graph of
the Fano plane `PG(2,2)` (points `0..6`, lines `7..13`). -/
def HeawoodGraph : SimpleGraph (Fin 14) where
  Adj u v :=
    (u.val < 7 ∧ 7 ≤ v.val ∧ fanoInc u.val (v.val - 7) = true) ∨
    (v.val < 7 ∧ 7 ≤ u.val ∧ fanoInc v.val (u.val - 7) = true)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by omega⟩

instance (u v : Fin 14) : Decidable (HeawoodGraph.Adj u v) :=
  inferInstanceAs (Decidable
    ((u.val < 7 ∧ 7 ≤ v.val ∧ fanoInc u.val (v.val - 7) = true) ∨
     (v.val < 7 ∧ 7 ≤ u.val ∧ fanoInc v.val (u.val - 7) = true)))

/-- Inductive class generated from `K_{3,3}` and the Heawood graph `H₀` under graph isomorphism
and repeated star products. -/
inductive InFunkClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | k33 {n : ℕ} (G : SimpleGraph (Fin n)) : Nonempty (G ≃g K33Graph) → InFunkClass G
  | heawood {n : ℕ} (G : SimpleGraph (Fin n)) : Nonempty (G ≃g HeawoodGraph) → InFunkClass G
  | starProduct {n n₁ n₂ : ℕ}
      (G : SimpleGraph (Fin n)) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
      InFunkClass G₁ → InFunkClass G₂ → IsStarProductOf G G₁ G₂ → InFunkClass G

/--
**Open Conjecture (`arXiv:2504.12095v2`, Abstract & Section 1, Conjecture 1.1;
Funk–Jackson–Labbate–Sheehan 2003, Conjecture 3.2):**
Every `2`-factor Hamiltonian cubic bipartite graph can be obtained from `K_{3,3}` and the
Heawood graph `H₀` by repeated star products.
-/
def TwoFactorHamiltonianConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (let := Classical.decRel G.Adj; IsCubic G) →
      G.IsBipartite → IsTwoFactorHamiltonian G → InFunkClass G

/-! ### Sanity Theorems -/

/-- `K33Graph` is cubic (`3`-regular). -/
theorem k33_isCubic : IsCubic K33Graph := by
  intro v
  fin_cases v <;> decide

/-- `K33Graph` is bipartite (`2`-colorable). -/
theorem k33_isBipartite : K33Graph.IsBipartite := by
  refine ⟨⟨fun v => if v.val < 3 then (0 : Fin 2) else (1 : Fin 2), ?_⟩⟩
  intro u v huv
  dsimp only [K33Graph] at huv
  by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3 <;> simp [hu, hv] <;> omega

/-- `HeawoodGraph` is cubic (`3`-regular). -/
theorem heawood_isCubic : IsCubic HeawoodGraph := by
  intro v
  fin_cases v <;> decide

/-- `HeawoodGraph` is bipartite (`2`-colorable). -/
theorem heawood_isBipartite : HeawoodGraph.IsBipartite := by
  refine ⟨⟨fun v => if v.val < 7 then (0 : Fin 2) else (1 : Fin 2), ?_⟩⟩
  intro u v huv
  dsimp only [HeawoodGraph] at huv
  by_cases hu : u.val < 7 <;> by_cases hv : v.val < 7 <;> simp [hu, hv] <;> omega

/-- Exact vertex-count identity for a star product `G` of `G₁` and `G₂`: `n + 2 = n₁ + n₂`. -/
theorem isStarProductOf_card {n n₁ n₂ : ℕ}
    {G : SimpleGraph (Fin n)} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h : IsStarProductOf G G₁ G₂) : n + 2 = n₁ + n₂ := by
  rcases h with ⟨x, y, _, _, e, _⟩
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_sum] at hcard
  have hc1 : Fintype.card {u : Fin n₁ // u ≠ x} = n₁ - 1 := by
    rw [Fintype.card_subtype_compl (· = x), Fintype.card_subtype_eq, Fintype.card_fin]
  have hc2 : Fintype.card {v : Fin n₂ // v ≠ y} = n₂ - 1 := by
    rw [Fintype.card_subtype_compl (· = y), Fintype.card_subtype_eq, Fintype.card_fin]
  have hn1 : 1 ≤ n₁ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
  have hn2 : 1 ≤ n₂ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)
  rw [hc1, hc2] at hcard
  omega

end DriveCurated.Batch224.TC1153
