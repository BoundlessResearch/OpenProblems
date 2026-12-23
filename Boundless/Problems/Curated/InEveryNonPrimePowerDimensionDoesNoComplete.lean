/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B140ccf-ID476): no complete
set of mutually unbiased bases in a non-prime-power dimension carries a group-structured projective
toric design.

Source: Joseph T. Iosue, T. C. Mooney, Adam Ehrenberg, Alexey V. Gorshkov, "Projective toric
designs, quantum state designs, and mutually unbiased bases", Quantum 8, 1546 (2024),
arXiv:2311.13479. The paper proves a fundamental distinction between complete sets of mutually
unbiased bases (MUBs) in prime-power dimensions and in dimension `6`, "and, we conjecture, in all
non-prime-power dimensions", the distinction relating to the group structure of the corresponding
projective toric design.

`Goal` states: for every non-prime-power dimension `d` (equivalently `d ≥ 6` with `d` not a prime
power; `6` is the smallest non-prime-power), no complete set of `d + 1` MUBs in `ℂ^d` carries a
group-structured projective toric design.

Modelling choices.
* A complete set of MUBs is a family `B : Fin (d+1) → Fin d → (Fin d → ℂ)` of `d + 1` orthonormal
  bases with `|⟨b_{r,j}, b_{s,k}⟩|² = 1/d` for distinct bases `r ≠ s` (`IsCompleteMUB`). This is the
  standard definition of a complete set of MUBs.
* The projective toric design attached to such a set is group-structured exactly when, after
  removing one basis (the computational/standard basis, indexed `r₀`), the remaining `d²` basis
  vectors form a set closed under the coordinatewise (Hadamard) product up to a global phase. On
  the projective torus the group operation is coordinatewise multiplication of unimodular vectors
  modulo a global phase, so a finite subset is a subgroup precisely when it is closed under that
  operation; `HasGroupToricStructure` encodes exactly this closure. The factor `√d` rescales the
  Hadamard product `u ⊙ v` (whose entries have modulus `1/d`) back to the modulus `1/√d` of a MUB
  vector, and the nonzero scalar `c` is the global phase (forced to be unimodular because both
  sides have the same per-entry modulus).
* The statement is a conditional: it does not assert that complete MUB sets exist in non-prime-power
  dimensions (itself a famous open problem), only that *if* one exists it is not group-structured.
  This matches the paper's conjecture, which the paper proves in dimension `6`. Because `N(6) = 3`
  (there is no complete set of MUBs in dimension `6`), the `d = 6` instance is now vacuous, but the
  conjecture ranges over all non-prime-power `d`, so it remains open.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.ProjectiveToricMUB

/-- Complex inner product on `ℂ^d`, `⟨u, v⟩ = ∑ᵢ conj(uᵢ) vᵢ`. -/
def cInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, star (u i) * v i

/-- A family of `d + 1` orthonormal bases of `ℂ^d` is a complete set of mutually unbiased bases
    (MUBs) when `|⟨b_{r,j}, b_{s,k}⟩|² = 1/d` for every pair of distinct bases `r ≠ s`. -/
def IsCompleteMUB (d : ℕ) (B : Fin (d + 1) → Fin d → (Fin d → ℂ)) : Prop :=
  (∀ r j k, cInner (B r j) (B r k) = if j = k then 1 else 0) ∧
  (∀ r s j k, r ≠ s → Complex.normSq (cInner (B r j) (B s k)) = (1 : ℝ) / (d : ℝ))

/-- Entrywise (Hadamard) product of two vectors in `ℂ^d`. -/
def toricMul {d : ℕ} (u v : Fin d → ℂ) : Fin d → ℂ :=
  fun i => u i * v i

/-- The complete MUB set carries a group-structured projective toric design when, after deleting one
    basis `r₀`, the set `S` of the remaining basis vectors is closed under the Hadamard product up to
    a global phase (with the `√d` rescaling that returns the product to the MUB normalisation). -/
def HasGroupToricStructure (d : ℕ) (B : Fin (d + 1) → Fin d → (Fin d → ℂ)) : Prop :=
  ∃ r₀ : Fin (d + 1),
    let S : Set (Fin d → ℂ) := {v | ∃ r : Fin (d + 1), r ≠ r₀ ∧ ∃ j : Fin d, v = B r j}
    ∀ u ∈ S, ∀ v ∈ S, ∃ w ∈ S, ∃ c : ℂ, c ≠ 0 ∧
      ∀ i : Fin d, (Real.sqrt (d : ℝ) : ℂ) * toricMul u v i = c * w i

/-- `d` is a prime power `p^k` with `k ≥ 1`. -/
def IsPrimePowerNat (d : ℕ) : Prop :=
  ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ d = p ^ k

/-- The conjecture: for every non-prime-power dimension `d ≥ 6`, no complete set of `d + 1` MUBs in
    `ℂ^d` carries a group-structured projective toric design. -/
def Goal : Prop :=
  ∀ d : ℕ, 6 ≤ d → ¬ IsPrimePowerNat d →
    ∀ B : Fin (d + 1) → Fin d → (Fin d → ℂ),
      IsCompleteMUB d B → ¬ HasGroupToricStructure d B

end Boundless.Problems.Curated.ProjectiveToricMUB
