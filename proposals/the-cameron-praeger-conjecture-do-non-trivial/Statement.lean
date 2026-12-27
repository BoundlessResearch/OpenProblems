/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B190ai-AS1550): the
Cameron–Praeger conjecture on block-transitive 6-designs.

A `6-(v, k, λ)` design is a set `B` of `k`-subsets (blocks) of a `v`-set such that every
`6`-subset lies in exactly `λ` blocks. Cameron and Praeger (Block-transitive t-designs II:
large t, Finite geometry and combinatorics (Deinze 1992), CUP 1993) conjectured that there are
no non-trivial block-transitive 6-designs, that is, none whose automorphism group is transitive
on the blocks and whose block set is not the complete set of all `k`-subsets. Since
block-transitive 5-designs exist, this says `5` is the largest `t` for which a non-trivial
block-transitive `t`-design exists (a `t`-design with `t ≥ 6` is also a 6-design).

Status: the general conjecture (arbitrary index `λ`) is open. Huber (2010) reduced the Steiner
case `λ = 1` to the groups `PΓL(2, p^e)`, `p ∈ {2, 3}`, `e` an odd prime power; Wang, Huang and
Liu (arXiv:2611.06081, November 2026, unrefereed) claim to eliminate these, which would settle
`λ = 1`. Chen and Liu proved nonexistence for `k ≤ 100` and any `λ`; Wang, Huang, Zhang and
Liu (Electron. Res. Arch. 34 (2026)) treat `λ = 2` with `k ∣ v`.

`Goal` states the full conjecture for all `v, k, λ`.

Formalisation choices:
* Points are `Fin v`, blocks are `Finset (Fin v)`, the design is `B : Finset (Finset (Fin v))`.
* Non-triviality: `6 < k < v`, `λ ≥ 1`, and `B` misses some `k`-subset (so `B` is not the
  complete design). The case `k = v` (a single block) is excluded by `k < v`.
* An automorphism is a permutation `g` of the points with `b ∈ B ↔ g(b) ∈ B`; block-transitive
  means any block can be mapped to any other by an automorphism.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm

open scoped Classical

namespace Boundless.Problems.Curated.CameronPraegerBlockTransitive6Designs

/-- `B` is a `t-(v, k, λ)` design: all blocks have size `k` and every `t`-subset of the points
lies in exactly `λ` blocks. -/
def IsTDesign (v t k lam : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card = k) ∧
  ∀ T : Finset (Fin v), T.card = t → (B.filter (fun b => T ⊆ b)).card = lam

/-- A permutation of the points is an automorphism of `B` if it preserves the block set. -/
def IsDesignAut {v : ℕ} (B : Finset (Finset (Fin v))) (g : Equiv.Perm (Fin v)) : Prop :=
  ∀ b : Finset (Fin v), b ∈ B ↔ b.map g.toEmbedding ∈ B

/-- The automorphism group of `B` is transitive on blocks. -/
def IsBlockTransitive (v : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ g : Equiv.Perm (Fin v), IsDesignAut B g ∧ b₁.map g.toEmbedding = b₂

/-- Cameron–Praeger conjecture: no non-trivial block-transitive `6-(v, k, λ)` design exists. -/
def Goal : Prop :=
  ∀ (v k lam : ℕ) (B : Finset (Finset (Fin v))),
    6 < k → k < v → 1 ≤ lam →
    (∃ s : Finset (Fin v), s.card = k ∧ s ∉ B) →
    IsTDesign v 6 k lam B →
    ¬ IsBlockTransitive v B

end Boundless.Problems.Curated.CameronPraegerBlockTransitive6Designs
