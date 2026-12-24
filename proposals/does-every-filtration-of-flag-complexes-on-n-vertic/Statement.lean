/-
Boundless Curated CS-F-CG-0099: is the number of degree-`k` barcode intervals of a flag-complex
filtration on `n` vertices at most `β_k` of the flag complex of the Turán graph `T(n, k+1)`?

Question (Beers and Botnan, "Extremal Betti Numbers and Persistence in Flag Complexes",
arXiv:2502.21294v1, SoCG 2025, Section 8, Conjecture 1): if `𝒢` is a filtration of graphs on `n`
vertices, does the degree-`k` barcode of the filtration of flag complexes `X(𝒢)` have at most
`β_k(X(T_{n,k+1}))` intervals? Here `T_{n,k+1}` is the Turán graph with `k + 1` balanced parts.
The source proves that `T_{n,k+1}` maximises `β_k` over all flag complexes on `n` vertices. It
proves the conjecture for `k = 1`.

What `Goal` states: for all `n ≥ 1`, all `k ≥ 0` and every finite filtration
`G 0 ≤ G 1 ≤ ⋯ ≤ G m` of simple graphs on `Fin n`, the number of intervals in the degree-`(k+1)`
barcode of `X(G 0) ⊆ ⋯ ⊆ X(G m)` (rational coefficients) is at most `β_{k+1}(X(T_{n,k+2}))`.
The index is shifted by one, so `Goal` covers exactly the homology degrees `≥ 1`. Degree `0` is
excluded. With reduced homology it is trivial, and the source's interest is degree `≥ 1`.

Modelling choices:
* `k`-simplices of `X(G)` are `(k+1)`-element cliques. The boundary map uses the standard sign
  `(-1)^i` for deleting the `i`-th vertex in increasing order.
* `β_{k+1}(G) = dim ker ∂_{k+1} - dim im ∂_{k+2}` over `ℚ`. In degree `≥ 1` this equals reduced
  homology. Barcodes are field-dependent in general; the source works over a field, and `ℚ` is used
  here.
* The barcode is not built explicitly. Its number of intervals is the number of births,
  `β(G 0) + Σᵢ (β(G (i+1)) - rank(H(G i) → H(G (i+1))))`. The rank of the induced map is
  `dim (incl(Z_{k+1}(G i)) + B_{k+1}(G (i+1))) - dim B_{k+1}(G (i+1))`. Every interval, including
  infinite ones, has exactly one birth, so this count is exact.
* Filtrations are sequences of graphs on a fixed vertex set `Fin n`. A vertex that appears later in
  the source's setting is here an isolated vertex from the start. Isolated vertices do not change
  homology in degree `≥ 1`, so the barcode is the same.
* `T_{n,r}` joins `u ≠ v` iff `u mod r ≠ v mod r`. This gives `r` parts of balanced sizes.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.TuranBarcodeFlagComplex

open scoped Classical

/-- `s` is a clique of `G`. -/
def IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

/-- The `k`-simplices of the flag complex `X(G)`: cliques with `k + 1` vertices. -/
abbrev FlagSimplex {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :=
  { s : Finset (Fin n) // IsClique G s ∧ s.card = k + 1 }

/-- Rational `k`-chains of `X(G)`. -/
abbrev Chains {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :=
  FlagSimplex G k → ℚ

/-- The position of `v` in `s` in increasing order (0-based). -/
def vertexRank {n : ℕ} (v : Fin n) (s : Finset (Fin n)) : ℕ :=
  (s.filter (fun u => u < v)).card

/-- The simplicial boundary `∂_{k+1} : C_{k+1} → C_k`. The coefficient of a face `τ = σ \ {v}`
in `∂σ` is `(-1)^{rank of v in σ}`. -/
noncomputable def boundary {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Chains G (k + 1) →ₗ[ℚ] Chains G k where
  toFun c τ :=
    ∑ σ : FlagSimplex G (k + 1),
      if τ.1 ⊆ σ.1 then ∑ v ∈ σ.1 \ τ.1, ((-1 : ℚ) ^ vertexRank v σ.1) * c σ else 0
  map_add' c₁ c₂ := by
    funext τ
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · ring
  map_smul' r c := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · ring

/-- `β_{k+1}(X(G)) = dim ker ∂_{k+1} - dim im ∂_{k+2}`. -/
noncomputable def betti {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Module.finrank ℚ (LinearMap.ker (boundary G k)) -
    Module.finrank ℚ (LinearMap.range (boundary G (k + 1)))

/-- The chain map `C_k(X(G₁)) → C_k(X(G₂))` induced by `G₁ ≤ G₂`. -/
noncomputable def inclusion {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (_h : G₁ ≤ G₂) (k : ℕ) :
    Chains G₁ k →ₗ[ℚ] Chains G₂ k where
  toFun c σ := if hcl : IsClique G₁ σ.1 then c ⟨σ.1, hcl, σ.2.2⟩ else 0
  map_add' c₁ c₂ := by
    funext σ
    show (if hcl : IsClique G₁ σ.1 then (c₁ + c₂) ⟨σ.1, hcl, σ.2.2⟩ else 0) =
      (if hcl : IsClique G₁ σ.1 then c₁ ⟨σ.1, hcl, σ.2.2⟩ else 0) +
      (if hcl : IsClique G₁ σ.1 then c₂ ⟨σ.1, hcl, σ.2.2⟩ else 0)
    split_ifs <;> simp
  map_smul' r c := by
    funext σ
    show (if hcl : IsClique G₁ σ.1 then (r • c) ⟨σ.1, hcl, σ.2.2⟩ else 0) =
      r * (if hcl : IsClique G₁ σ.1 then c ⟨σ.1, hcl, σ.2.2⟩ else 0)
    split_ifs <;> simp

/-- The rank of `H_{k+1}(X(G₁)) → H_{k+1}(X(G₂))`:
`dim (incl(Z_{k+1}(G₁)) + B_{k+1}(G₂)) - dim B_{k+1}(G₂)`. -/
noncomputable def persistentBetti {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) (k : ℕ) :
    ℕ :=
  Module.finrank ℚ
      (Submodule.map (inclusion h (k + 1)) (LinearMap.ker (boundary G₁ k)) ⊔
        LinearMap.range (boundary G₂ (k + 1)) : Submodule ℚ (Chains G₂ (k + 1))) -
    Module.finrank ℚ (LinearMap.range (boundary G₂ (k + 1)))

/-- The number of intervals in the degree-`(k+1)` barcode of `X(G 0) ⊆ ⋯ ⊆ X(G m)`, counted
by births. -/
noncomputable def barcodeCount {n m : ℕ} (G : Fin (m + 1) → SimpleGraph (Fin n))
    (hG : ∀ i : Fin m, G i.castSucc ≤ G i.succ) (k : ℕ) : ℕ :=
  betti (G 0) k + ∑ i : Fin m, (betti (G i.succ) k - persistentBetti (hG i) k)

/-- The Turán graph `T_{n,r}`: `u` and `v` are adjacent iff `u mod r ≠ v mod r`. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Beers–Botnan Conjecture 1 in homology degrees `≥ 1`: every flag filtration on `n` vertices has
at most `β_{k+1}(X(T_{n,k+2}))` intervals in its degree-`(k+1)` barcode. -/
def Goal : Prop :=
  ∀ (n k m : ℕ), 1 ≤ n →
    ∀ (G : Fin (m + 1) → SimpleGraph (Fin n)) (hG : ∀ i : Fin m, G i.castSucc ≤ G i.succ),
      barcodeCount G hG k ≤ betti (turanGraph n (k + 2)) k

end Boundless.Problems.Curated.TuranBarcodeFlagComplex
