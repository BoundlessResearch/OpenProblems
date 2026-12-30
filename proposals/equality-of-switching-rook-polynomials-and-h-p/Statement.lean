/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# FM573: Equality of Switching Rook Polynomials and h-Polynomials for Collections of Cells

Primary source:
  Francesco Navarra, Ayesha Asloob Qureshi, and Giancarlo Rinaldo,
  "Switching rook polynomial of collections of cells",
  arXiv:2511.22346v1 [math.AC] (November 27, 2025), Section 2, Conjecture 2.4.
  URL: https://arxiv.org/abs/2511.22346

Verbatim open quote (Abstract):
  "Motivated by this evidence, we conjecture that the correspondence holds in general,
  and we prove it for certain convex collections of cells by algebraic tools."

Conjecture 2.4 (Section 2):
  "Let P be a collection of cells. Then the switching rook polynomial of P coincides with the
  h-polynomial of K[P], and the rook number of P equals the regularity of K[P]."

Formalization notes:
  - A finite collection of cells `P : Finset (ℤ × ℤ)` models unit squares `[i, i+1] × [j, j+1]`
    with lower-left corners `(i, j) ∈ P`, vertex set `cellVertices P`, coordinate ring
    `K[P] = MvPolynomial (cellVertices P) K / innerTwoMinorIdeal K P`, graded Hilbert function
    `hilbertFnOf K P k`, and formal Hilbert-Poincaré series `hilbertSeriesOf K P`.
  - Since `switchingRookPoly P` has constant term `1` (`switchingRookCoeff P 0 = 1`) and
    nonnegative coefficients, `(switchingRookPoly P).eval 1 ≠ 0`; hence the existence of `d : ℕ`
    with `hilbertSeries P * (1 - PowerSeries.X) ^ d = (switchingRookPoly P).toPowerSeries` over
    `ℚ` uniquely identifies `switchingRookPoly P` as the `h`-polynomial `h_{ℚ[P]}(t)` (and `d`
    as the Krull dimension).
  - The second clause of Conjecture 2.4 (`reg(K[P]) = r(P)`) is discussed in prose in `FM573.md`.
-/

namespace DriveCurated.Batch188.FM573

/-- Vertex set `V(P) ⊆ ℤ × ℤ` of a finite collection of cells `P`, where each cell `(i, j) ∈ P`
contributes its four unit-square corner vertices `(i, j), (i+1, j), (i, j+1), (i+1, j+1)`. -/
def cellVertices (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.biUnion fun c => {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

/-- Predicate asserting that `[a, b]` (`a = (a₁, a₂)`, `b = (b₁, b₂)`) is a proper inner interval
of `P`: `a₁ < b₁`, `a₂ < b₂`, and every grid cell `(i, j)` with `a₁ ≤ i < b₁` and `a₂ ≤ j < b₂`
belongs to `P`. -/
def IsInnerInterval (P : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  a.1 < b.1 ∧ a.2 < b.2 ∧
    ∀ i ∈ Finset.Ico a.1 b.1, ∀ j ∈ Finset.Ico a.2 b.2, (i, j) ∈ P

theorem IsInnerInterval.lowerLeft_cell_mem {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : IsInnerInterval P a b) : (a.1, a.2) ∈ P :=
  h.2.2 a.1 (Finset.mem_Ico.mpr ⟨le_rfl, h.1⟩) a.2 (Finset.mem_Ico.mpr ⟨le_rfl, h.2.1⟩)

theorem IsInnerInterval.lowerLeft_mem {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : IsInnerInterval P a b) : a ∈ cellVertices P := by
  refine Finset.mem_biUnion.mpr ⟨(a.1, a.2), h.lowerLeft_cell_mem, ?_⟩
  have heq : (a.1, a.2) = a := Prod.ext rfl rfl
  rw [← heq]
  simp

theorem IsInnerInterval.upperRight_mem {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : IsInnerInterval P a b) : b ∈ cellVertices P := by
  have h1 : a.1 < b.1 := h.1
  have h2 : a.2 < b.2 := h.2.1
  have hcell : (b.1 - 1, b.2 - 1) ∈ P :=
    h.2.2 (b.1 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (b.2 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  refine Finset.mem_biUnion.mpr ⟨(b.1 - 1, b.2 - 1), hcell, ?_⟩
  have heq : (b.1 - 1 + 1, b.2 - 1 + 1) = b :=
    Prod.ext (sub_add_cancel b.1 1) (sub_add_cancel b.2 1)
  rw [← heq]
  simp

theorem IsInnerInterval.upperLeft_mem {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : IsInnerInterval P a b) : (a.1, b.2) ∈ cellVertices P := by
  have h2 : a.2 < b.2 := h.2.1
  have hcell : (a.1, b.2 - 1) ∈ P :=
    h.2.2 a.1 (Finset.mem_Ico.mpr ⟨le_rfl, h.1⟩)
      (b.2 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  refine Finset.mem_biUnion.mpr ⟨(a.1, b.2 - 1), hcell, ?_⟩
  have heq : (a.1, b.2 - 1 + 1) = (a.1, b.2) :=
    Prod.ext rfl (sub_add_cancel b.2 1)
  rw [← heq]
  simp

theorem IsInnerInterval.lowerRight_mem {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : IsInnerInterval P a b) : (b.1, a.2) ∈ cellVertices P := by
  have h1 : a.1 < b.1 := h.1
  have hcell : (b.1 - 1, a.2) ∈ P :=
    h.2.2 (b.1 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      a.2 (Finset.mem_Ico.mpr ⟨le_rfl, h.2.1⟩)
  refine Finset.mem_biUnion.mpr ⟨(b.1 - 1, a.2), hcell, ?_⟩
  have heq : (b.1 - 1 + 1, a.2) = (b.1, a.2) :=
    Prod.ext (sub_add_cancel b.1 1) rfl
  rw [← heq]
  simp

/-- The inner 2-minor `x_a x_b - x_c x_d` associated with an inner interval `[a, b]` of `P`,
where `c = (a.1, b.2)` and `d = (b.1, a.2)` are the anti-diagonal corners. -/
noncomputable def innerTwoMinor (K : Type*) [Field K] (P : Finset (ℤ × ℤ))
    (a b : ℤ × ℤ) (h : IsInnerInterval P a b) : MvPolynomial (cellVertices P) K :=
  MvPolynomial.X ⟨a, h.lowerLeft_mem⟩ * MvPolynomial.X ⟨b, h.upperRight_mem⟩ -
    MvPolynomial.X ⟨(a.1, b.2), h.upperLeft_mem⟩ * MvPolynomial.X ⟨(b.1, a.2), h.lowerRight_mem⟩

/-- The ideal of inner 2-minors `I_P ⊆ K[x_v : v ∈ V(P)]`. -/
noncomputable def innerTwoMinorIdeal (K : Type*) [Field K] (P : Finset (ℤ × ℤ)) :
    Ideal (MvPolynomial (cellVertices P) K) :=
  Ideal.span { f | ∃ (a b : ℤ × ℤ) (h : IsInnerInterval P a b), f = innerTwoMinor K P a b h }

/-- Degree-`k` graded Hilbert function `H_{K[P]}(k) = dim_K (K[P])_k`. -/
noncomputable def hilbertFnOf (K : Type*) [Field K] (P : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  let V : Submodule K (MvPolynomial (cellVertices P) K) :=
    MvPolynomial.homogeneousSubmodule (cellVertices P) K k
  let I : Submodule K (MvPolynomial (cellVertices P) K) :=
    Submodule.restrictScalars K (innerTwoMinorIdeal K P)
  Module.finrank K (V ⧸ Submodule.comap V.subtype I)

/-- Formal Hilbert–Poincaré series `HP_{K[P]}(t) = ∑_k H_{K[P]}(k) t^k ∈ ℤ⟦t⟧`. -/
noncomputable def hilbertSeriesOf (K : Type*) [Field K] (P : Finset (ℤ × ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (hilbertFnOf K P k : ℤ)

/-- Graded Hilbert function over `ℚ`. -/
noncomputable def hilbertFn (P : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  hilbertFnOf ℚ P k

/-- Hilbert–Poincaré series of `ℚ[P] = S_P / I_P`. -/
noncomputable def hilbertSeries (P : Finset (ℤ × ℤ)) : PowerSeries ℤ :=
  hilbertSeriesOf ℚ P

/-- Two cells `c₁, c₂ : ℤ × ℤ` are in attacking position inside `P` if they lie in the same row
or same column of `P`, i.e., every integer cell on the horizontal or vertical segment between them
belongs to `P`. -/
def CellsAttacking (P : Finset (ℤ × ℤ)) (c₁ c₂ : ℤ × ℤ) : Prop :=
  (c₁.2 = c₂.2 ∧ ∀ i ∈ Finset.Icc (min c₁.1 c₂.1) (max c₁.1 c₂.1), (i, c₁.2) ∈ P) ∨
  (c₁.1 = c₂.1 ∧ ∀ j ∈ Finset.Icc (min c₁.2 c₂.2) (max c₁.2 c₂.2), (c₁.1, j) ∈ P)

/-- A configuration `R` is pairwise non-attacking in `P`. -/
def IsNonAttackingPairwise (P R : Finset (ℤ × ℤ)) : Prop :=
  ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → ¬ CellsAttacking P c₁ c₂

section RookPolynomial

open Classical

/-- Finite set of all `k`-rook configurations (non-attacking `k`-cell subsets) in `P`. -/
noncomputable def nonAttackingRookConfigs (P : Finset (ℤ × ℤ)) (k : ℕ) :
    Finset (Finset (ℤ × ℤ)) :=
  (P.powersetCard k).filter fun R => IsNonAttackingPairwise P R

/-- Single rook-switch relation: `R₂` is obtained from `R₁` by replacing two rooks `c₁, c₂ ∈ R₁`
occupying diagonal (or anti-diagonal) corner cells of an inner rectangle of `P` with the opposite
corner cells `(c₁.1, c₂.2)` and `(c₂.1, c₁.2)`. -/
def SingleSwitch (P : Finset (ℤ × ℤ)) (R₁ R₂ : Finset (ℤ × ℤ)) : Prop :=
  ∃ c₁ ∈ R₁, ∃ c₂ ∈ R₁,
    c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 ∧
    IsInnerInterval P (min c₁.1 c₂.1, min c₁.2 c₂.2)
      (max c₁.1 c₂.1 + 1, max c₁.2 c₂.2 + 1) ∧
    R₂ = insert (c₁.1, c₂.2) (insert (c₂.1, c₁.2) ((R₁.erase c₁).erase c₂))

/-- Switch-equivalence setoid generated by `SingleSwitch P` on `k`-rook configurations of `P`. -/
def switchSetoid (P : Finset (ℤ × ℤ)) (k : ℕ) :
    Setoid { R : Finset (ℤ × ℤ) // R ∈ nonAttackingRookConfigs P k } :=
  Relation.EqvGen.setoid fun R₁ R₂ => SingleSwitch P R₁.1 R₂.1

/-- The `k`-th switching rook coefficient `r̃_k(P) = |R_k(P) / ∼|`. -/
noncomputable def switchingRookCoeff (P : Finset (ℤ × ℤ)) (k : ℕ) : ℕ :=
  Nat.card (Quotient (switchSetoid P k))

/-- The switching rook polynomial `r̃_P(t) = ∑_{k=0}^{|P|} r̃_k(P) t^k ∈ ℤ[t]`. -/
noncomputable def switchingRookPoly (P : Finset (ℤ × ℤ)) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (P.card + 1),
    Polynomial.C (switchingRookCoeff P k : ℤ) * Polynomial.X ^ k

end RookPolynomial

/--
**Navarra–Qureshi–Rinaldo Conjecture (`arXiv:2511.22346v1`, Conjecture 2.4, h-polynomial equality):**
For every finite collection of cells `P : Finset (ℤ × ℤ)`, the switching rook polynomial
`r̃_P(t)` coincides with the `h`-polynomial of `ℚ[P] = S_P / I_P`, equivalently there exists
`d : ℕ` (the Krull dimension of `ℚ[P]`) such that
`HP_{ℚ[P]}(t) * (1 - t)^d = r̃_P(t)` in `PowerSeries ℤ`.
-/
def SwitchingRookEqHPolyConjecture : Prop :=
  ∀ P : Finset (ℤ × ℤ), ∃ d : ℕ,
    hilbertSeries P * (1 - PowerSeries.X) ^ d = (switchingRookPoly P).toPowerSeries

theorem innerTwoMinorIdeal_empty (K : Type*) [Field K] :
    innerTwoMinorIdeal K ∅ = ⊥ := by
  rw [innerTwoMinorIdeal]
  have hempty :
      ({ f : MvPolynomial (cellVertices ∅) K |
        ∃ (a b : ℤ × ℤ) (h : IsInnerInterval ∅ a b), f = innerTwoMinor K ∅ a b h } : Set _) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h, _⟩ =>
      Finset.notMem_empty _ h.lowerLeft_cell_mem
  rw [hempty, Ideal.span_empty]

theorem nonAttackingRookConfigs_zero (P : Finset (ℤ × ℤ)) :
    nonAttackingRookConfigs P 0 = {∅} := by
  ext R
  simp only [nonAttackingRookConfigs, Finset.mem_filter, Finset.powersetCard_zero,
    Finset.mem_singleton]
  refine ⟨fun h => h.1, fun h => ⟨h, fun c₁ hc₁ => ?_⟩⟩
  subst h
  exact False.elim (Finset.notMem_empty c₁ hc₁)

theorem switchingRookCoeff_zero (P : Finset (ℤ × ℤ)) :
    switchingRookCoeff P 0 = 1 := by
  have hzero := nonAttackingRookConfigs_zero P
  have hmem : (∅ : Finset (ℤ × ℤ)) ∈ nonAttackingRookConfigs P 0 := by
    rw [hzero]
    exact Finset.mem_singleton_self ∅
  have : Subsingleton (Quotient (switchSetoid P 0)) := ⟨fun q₁ q₂ => by
    rcases Quotient.exists_rep q₁ with ⟨⟨r₁, hr₁⟩, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨⟨r₂, hr₂⟩, rfl⟩
    rw [hzero] at hr₁ hr₂
    have hr1 : r₁ = ∅ := Finset.mem_singleton.mp hr₁
    have hr2 : r₂ = ∅ := Finset.mem_singleton.mp hr₂
    subst hr1 hr2
    rfl⟩
  exact Nat.card_of_subsingleton (Quotient.mk (switchSetoid P 0) ⟨∅, hmem⟩)

open Classical in
theorem switchingRookCoeff_gt (P : Finset (ℤ × ℤ)) (k : ℕ) (hk : P.card < k) :
    switchingRookCoeff P k = 0 := by
  have hpow : P.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr hk
  have hempty : nonAttackingRookConfigs P k = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun R hR => by
      have hR' : R ∈ P.powersetCard k := Finset.filter_subset _ _ hR
      rw [hpow] at hR'
      exact Finset.notMem_empty R hR'
  have : IsEmpty (Quotient (switchSetoid P k)) := ⟨fun q => by
    rcases Quotient.exists_rep q with ⟨⟨_, hr⟩, _⟩
    rw [hempty] at hr
    exact Finset.notMem_empty _ hr⟩
  exact Nat.card_of_isEmpty

theorem switchingRookPoly_empty : switchingRookPoly ∅ = 1 := by
  rw [switchingRookPoly, Finset.card_empty, Nat.zero_add, Finset.sum_range_one,
    switchingRookCoeff_zero, Nat.cast_one, Polynomial.C_1, pow_zero, mul_one]

end DriveCurated.Batch188.FM573
