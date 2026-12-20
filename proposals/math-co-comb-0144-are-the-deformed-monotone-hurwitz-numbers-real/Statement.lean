/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B122fm-FM440): are the deformed
monotone Hurwitz numbers real-rooted polynomials whose roots interlace?

Source: X. Coulter, N. Do and E. Moskovsky, "Integration on complex Grassmannians, deformed monotone
Hurwitz numbers, and interlacing phenomena", arXiv:2308.04015v1 (Canad. J. Math. 2025),
Conjecture 3.13 (real-rootedness) and Conjecture 3.14 (interlacing).

Definitions from the source (Definitions 2.10, 2.11, 3.1). A monotone factorisation of `σ ∈ S_k`
of length `r` is a sequence of transpositions `τ_i = (a_i b_i)`, `a_i < b_i`, with
`τ_1 τ_2 ⋯ τ_r = σ` and `b_1 ≤ b_2 ≤ ⋯ ≤ b_r`; it is transitive if the `τ_i` generate a transitive
subgroup of `S_k`; its hive number is the number of distinct `b_i`. For `σ` of cycle type
`(μ_1, …, μ_n)` (fixed points counted as 1-cycles, so `n` is the number of cycles) and `g ≥ 0`,
  `H_{g,n}(μ_1, …, μ_n)(t) = (μ_1 ⋯ μ_n)⁻¹ · Σ t^(hive number)`,
the sum over transitive monotone factorisations of `σ` of length `r = |μ| + 2g − 2 + n`.

What `Goal` states. Both conjectures, for all `g ≥ 0`, `k ≥ 1` and all permutations `σ ∈ S_k`:
* (3.13) `hurwitzPoly g σ = H_{g,n}(μ)` is real-rooted;
* (3.14) `H_{g,n}(μ)` interlaces `H_{g,n}(μ')` whenever `μ'` arises from `μ` by adding 1 to one part,
  i.e. for every `σ' ∈ S_{k+1}` whose cycle type is that of `σ` with one part `m` replaced by `m + 1`.

Modelling choices.
* `H_{g,n}` is defined directly by the source's weighted count of transitive monotone
  factorisations (Definition 3.1), so no value is left free. The source notes the count depends
  only on the cycle type of `σ` ("let σ be any permutation with n cycles of lengths μ_1, …, μ_n");
  the statement quantifies over all permutations, which is the same as quantifying over cycle types.
  The order convention of the product does not affect the count (the weighted sum is a symmetric
  function of the commuting Jucys–Murphy elements). A Python brute force of this definition
  reproduces the table in Appendix A of the source for small cases (e.g. `(2,2)` at `g = 0, 1`).
* Polynomials have rational coefficients; real-rootedness means the polynomial, viewed over `ℝ`,
  has as many real roots (with multiplicity) as its degree. The zero polynomial (`k = 1`, `g ≥ 1`)
  counts as real-rooted, which is vacuous.
* Interlacing follows the source: `P` of degree `n`, `Q` of degree `n + 1`, both real-rooted, with
  sorted roots `b_1 ≤ a_1 ≤ b_2 ≤ ⋯ ≤ a_n ≤ b_{n+1}`; for `n = 0` this reduces to the source's
  convention that a constant `P` interlaces an affine `Q`.
* `k ≥ 1` matches the source's `n ≥ 1` (at least one cycle).
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Multiset.Sort

namespace Boundless.Problems.Curated.DeformedMonotoneHurwitzInterlacing

open Polynomial

/-- The cycle type of `σ ∈ S_k` with fixed points counted as parts equal to 1 (a partition of `k`). -/
def cycleParts {k : ℕ} (σ : Equiv.Perm (Fin k)) : Multiset ℕ :=
  σ.partition.parts

/-- A sequence `τ : Fin r → Fin k × Fin k`, read as transpositions `(a_i b_i) = (τ i).1 (τ i).2`,
is a transitive monotone factorisation of `σ`: `a_i < b_i`, `b_1 ≤ ⋯ ≤ b_r`,
`τ_1 τ_2 ⋯ τ_r = σ`, and the transpositions generate a transitive subgroup of `S_k`. -/
def IsTransitiveMonotoneFactorisation {k r : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Fin r → Fin k × Fin k) : Prop :=
  (∀ i, (τ i).1 < (τ i).2) ∧
  Monotone (fun i => (τ i).2) ∧
  (List.ofFn (fun i => Equiv.swap (τ i).1 (τ i).2)).prod = σ ∧
  ∀ x y : Fin k, ∃ π ∈ Subgroup.closure (Set.range (fun i => Equiv.swap (τ i).1 (τ i).2)),
    π x = y

/-- Hive number: the number of distinct `b_i`. -/
def hiveNumber {k r : ℕ} (τ : Fin r → Fin k × Fin k) : ℕ :=
  (Finset.univ.image (fun i => (τ i).2)).card

open Classical in
/-- The connected deformed monotone Hurwitz number `H_{g,n}(μ_1, …, μ_n)` (Definition 3.1 of
arXiv:2308.04015) for `σ ∈ S_k` of cycle type `μ` with `n` cycles: the sum of `t^(hive number)` over
transitive monotone factorisations of `σ` of length `k + 2g − 2 + n`, divided by `μ_1 ⋯ μ_n`. -/
noncomputable def hurwitzPoly (g : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℚ[X] :=
  let n := (cycleParts σ).card
  let r := k + n + 2 * g - 2
  C (((cycleParts σ).prod : ℚ)⁻¹) *
    ∑ τ ∈ (Finset.univ : Finset (Fin r → Fin k × Fin k)).filter
        (fun τ => IsTransitiveMonotoneFactorisation σ τ),
      X ^ hiveNumber τ

/-- A rational polynomial is real-rooted: over `ℝ` it has `natDegree` roots counted with
multiplicity. -/
def RealRooted (p : ℚ[X]) : Prop :=
  (p.map (Rat.castHom ℝ)).roots.card = p.natDegree

/-- The sorted list of real roots (with multiplicity) of a rational polynomial. -/
noncomputable def sortedRoots (p : ℚ[X]) : List ℝ :=
  (p.map (Rat.castHom ℝ)).roots.sort (· ≤ ·)

/-- `P` interlaces `Q` (source, Section 3.3): `deg Q = deg P + 1`, both real-rooted, and the sorted
roots satisfy `b_1 ≤ a_1 ≤ b_2 ≤ a_2 ≤ ⋯ ≤ a_n ≤ b_{n+1}`. For `deg P = 0` this is the source's
convention that a constant interlaces an affine polynomial. -/
def Interlaces (P Q : ℚ[X]) : Prop :=
  Q.natDegree = P.natDegree + 1 ∧ RealRooted P ∧ RealRooted Q ∧
    ∀ i < P.natDegree,
      (sortedRoots Q).getD i 0 ≤ (sortedRoots P).getD i 0 ∧
      (sortedRoots P).getD i 0 ≤ (sortedRoots Q).getD (i + 1) 0

/-- Conjecture 3.13 (real-rootedness): every `H_{g,n}(μ)` is real-rooted. -/
def RealRootednessConjecture : Prop :=
  ∀ (g k : ℕ) (σ : Equiv.Perm (Fin k)), 1 ≤ k → RealRooted (hurwitzPoly g σ)

/-- Conjecture 3.14 (interlacing): `H_{g,n}(μ)` interlaces `H_{g,n}(μ')` whenever `μ'` is `μ` with
one part increased by 1. -/
def InterlacingConjecture : Prop :=
  ∀ (g k : ℕ) (σ : Equiv.Perm (Fin k)) (σ' : Equiv.Perm (Fin (k + 1))), 1 ≤ k →
    (∃ m ∈ cycleParts σ, cycleParts σ' = (m + 1) ::ₘ (cycleParts σ).erase m) →
    Interlaces (hurwitzPoly g σ) (hurwitzPoly g σ')

/-- Coulter–Do–Moskovsky Conjectures 3.13 and 3.14. -/
def Goal : Prop :=
  RealRootednessConjecture ∧ InterlacingConjecture

end Boundless.Problems.Curated.DeformedMonotoneHurwitzInterlacing
