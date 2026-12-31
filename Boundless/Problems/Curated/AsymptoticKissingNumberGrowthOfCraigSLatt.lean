import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SC1365: Kissing Number Asymptotics of Craig's Lattices `A_{p-1}^k`

Primary source:
  Léo Ducas, Julian Nowakowski, and Ailsa Robertson,
  "On the Kissing Number of Craig's Lattice and Spherical List Decoding",
  arXiv:2611.22441v1 [cs.IT] (17 Nov 2026), Abstract & Sections I.A, II.3, III.D–E.
  URL: https://arxiv.org/abs/2611.22441

Concurrent related work (which proves `e^{Θ(√n)}` only for modified superlattices / `K_f`):
  - Thijs Laarhoven and Scott Duke Kominers, arXiv:2609.13608v2 (1 Oct 2026).
  - Huck Bennett, Minki Hhan, Zihan Li, and Noah Stephens-Davidowitz, arXiv:2610.14380v1 (9 Oct 2026).

Verbatim open quote (arXiv:2611.22441v1, Abstract):
  "Based on this data, we pose the open question whether the kissing number of A_{p-1}^k with
  k ≈ √p grows like e^{Θ(√n)} in dimension n = p - 1."

Formalization notes:
  - Restores 3rd co-author Ailsa Robertson (omitted in Batch 151 `Module03`).
  - Directly defines Craig's lattice `A_{p-1}^k` (`arXiv:2611.22441v1`, Def. 2) as the coefficient
    embedding of the ideal `(X - 1)^k ⊆ ℤ[X]/(X^p - 1)` in `ℤ^p` via iterated cyclic difference
    `cyclicMulXSubOne`, together with exact Euclidean norm-squared `normSq` and the exact minimal
    nonzero vector set `IsCraigMinimalSet`.
  - Requires `Nat.Prime p` and states both the `k = ⌊√p⌋` (`CraigLatticeKissingSubexponential`,
    §III.E Fig. 5) and `k = ⌊√(p/2)⌋` (`CraigLatticeKissingHalfSqrt`, Eq. 4 & Fig. 3) scalings.
  - Sanity theorems prove `cyclicMulXSubOne_sum_zero` and `inCraigLattice_sum_zero` (Lemma 3's
    zero-sum hyperplane `⟨v, 1_p⟩ = 0` for all `k ≥ 1`).
-/

namespace DriveCurated.Batch151.SC1365

open BigOperators

/-- Multiplication by `X - 1` (equivalently cyclic difference `(u_{i-1} - u_i)` mod `p`) on
    coefficient vectors `ℤ[X]/(X^p - 1) ≃ (Fin p → ℤ)`. -/
def cyclicMulXSubOne {p : ℕ} (hp : 0 < p) (u : Fin p → ℤ) : Fin p → ℤ :=
  fun i => u ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp⟩ - u i

/-- Membership in Craig's lattice `A_{p-1}^k = (X - 1)^k ℤ[X]/(X^p - 1) ⊆ ℤ^p`. -/
def InCraigLattice (p k : ℕ) (hp : 0 < p) (v : Fin p → ℤ) : Prop :=
  ∃ u : Fin p → ℤ, v = (cyclicMulXSubOne hp)^[k] u

/-- Squared Euclidean norm `‖v‖₂²` on `ℤ^p`. -/
def normSq {p : ℕ} (v : Fin p → ℤ) : ℕ :=
  ∑ i : Fin p, (v i).natAbs ^ 2

/-- `S` is the exact finite set of shortest nonzero vectors of `A_{p-1}^k`, so `S.card = κ(A_{p-1}^k)`. -/
def IsCraigMinimalSet (p k : ℕ) (hp : 0 < p) (S : Finset (Fin p → ℤ)) : Prop :=
  ∃ r : ℕ, 0 < r ∧
    (∀ v : Fin p → ℤ, InCraigLattice p k hp v → v ≠ 0 → r ≤ normSq v) ∧
    (∀ v : Fin p → ℤ, v ∈ S ↔ InCraigLattice p k hp v ∧ v ≠ 0 ∧ normSq v = r)

/-- SC1365 Open Question (`arXiv:2611.22441v1`, Abstract & §III.E): For `k = ⌊√p⌋`, does the
    kissing number `κ(A_{p-1}^k)` grow as `e^{Θ(√n)}` in dimension `n = p - 1` for primes `p`? -/
def CraigLatticeKissingSubexponential : Prop :=
  ∃ (c₁ c₂ : ℝ) (p₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ p : ℕ, p₀ ≤ p → (hp : Nat.Prime p) →
      ∃ S : Finset (Fin p → ℤ),
        IsCraigMinimalSet p (Nat.sqrt p) hp.pos S ∧
        Real.exp (c₁ * Real.sqrt ((p - 1 : ℕ) : ℝ)) ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ Real.exp (c₂ * Real.sqrt ((p - 1 : ℕ) : ℝ))

/-- Companion formulation (`arXiv:2611.22441v1`, §I.A Eq. 4 & §III.D): same `e^{Θ(√n)}`
    asymptotics at `k = ⌊√(p / 2)⌋`. -/
def CraigLatticeKissingHalfSqrt : Prop :=
  ∃ (c₁ c₂ : ℝ) (p₀ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ p : ℕ, p₀ ≤ p → (hp : Nat.Prime p) →
      ∃ S : Finset (Fin p → ℤ),
        IsCraigMinimalSet p (Nat.sqrt (p / 2)) hp.pos S ∧
        Real.exp (c₁ * Real.sqrt ((p - 1 : ℕ) : ℝ)) ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ Real.exp (c₂ * Real.sqrt ((p - 1 : ℕ) : ℝ))

/-- Sanity theorem 1: Cyclic difference vectors lie in the hyperplane orthogonal to `1_p`. -/
theorem cyclicMulXSubOne_sum_zero {p : ℕ} (hp : 0 < p) (u : Fin p → ℤ) :
    ∑ i : Fin p, cyclicMulXSubOne hp u i = 0 := by
  let shift : Fin p ≃ Fin p :=
    { toFun := fun i => ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp⟩
      invFun := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩
      left_inv := fun i => by
        ext
        dsimp only
        have hi : i.val < p := i.isLt
        by_cases h0 : i.val = 0
        · have heq : (i.val + p - 1) % p + 1 = p := by
            have hlt : i.val + p - 1 < p := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
          rw [heq, Nat.mod_self]
          exact h0.symm
        · have hge : 1 ≤ i.val := Nat.pos_of_ne_zero h0
          have h1 : (i.val + p - 1) % p = i.val - 1 := by
            have heq : i.val + p - 1 = (i.val - 1) + p := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel hge, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext
        dsimp only
        have hj : j.val < p := j.isLt
        have hmod : (j.val + 1) % p = if j.val + 1 = p then 0 else j.val + 1 := by
          split_ifs with hlast
          · rw [hlast, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        split_ifs with hlast
        · have heq : 0 + p - 1 = p - 1 := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : j.val + 1 + p - 1 = j.val + p := by omega
          rw [heq, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hj }
  have hsub : (∑ i : Fin p, cyclicMulXSubOne hp u i) =
      (∑ i : Fin p, u (shift i)) - ∑ i : Fin p, u i := by
    simp [cyclicMulXSubOne, Finset.sum_sub_distrib, shift]
  rw [hsub, Equiv.sum_comp shift u, sub_self]

/-- Sanity theorem 2: Every vector in Craig's lattice `A_{p-1}^k` (`k ≥ 1`) satisfies `⟨v, 1_p⟩ = 0`. -/
theorem inCraigLattice_sum_zero {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) {v : Fin p → ℤ}
    (hv : InCraigLattice p k hp v) : ∑ i : Fin p, v i = 0 := by
  rcases hv with ⟨u, rfl⟩
  cases k with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact cyclicMulXSubOne_sum_zero hp _

end DriveCurated.Batch151.SC1365
