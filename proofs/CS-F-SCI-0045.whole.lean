import Boundless.Problems.Curated.DoesEveryQuadratizationOfTheCyclicOdeSystem
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CS-F-SCI-0045: refutation of the Hemery-Fages-Soliman conjecture on cyclic quadratizations

For every `n ≥ 1` the system `xᵢ' = x_{i+1}² + ∏ⱼ xⱼ²` has a monomial quadratization with at most
`3 n² + n` variables.  This refutes the exponential lower bound of Conjecture 1 of
arXiv:2007.08910, both for monomial quadratizations (`Goal`) and for quadratizations by arbitrary
complex polynomials (`GoalPolynomial`).

## The new variables

Write `e_l` for the unit vectors and read indices modulo `n`.  The exponent vectors are

* `arc l L       = 2 (e_l + ⋯ + e_{l+L-1})` for `1 ≤ L ≤ n`,
* `arcOne l L    = arc l L + e_{l+L}` for `0 ≤ L < n`,
* `arcOneTwo l L = arc l L + e_{l+L} + 2 e_{l+L+1}` for `0 ≤ L < n`,
* `four l        = 4 e_l`.

## Why the derivatives are quadratic

Differentiating `x^m` at a position `j` of its support produces two monomials.

* The product term gives `x^m / x_j * ∏ₖ xₖ² = x^m * (∏ₖ xₖ² / x_j)`, and the second factor is the
  variable `arcOne (j + 1) (n - 1)`.
* The quadratic term gives `x^m / x_j * x_{j+1}²`.  If `j = l + t` lies inside an arc, this monomial
  splits at `j` into `arcOneTwo l t` and the part of `m` that starts at `j + 1`, which is again of
  one of the four shapes.  The remaining positions are checked directly.
-/

namespace BR.SCI0045

open MvPolynomial Boundless.Problems.Curated.QuadratizationExponentialLowerBound
open scoped Fin.CommRing

variable {N : ℕ}

/-- `2 (e_l + e_{l+1} + ... + e_{l+L-1})`, with indices read modulo `N + 1`. -/
noncomputable def arc (l : Fin (N + 1)) (L : ℕ) : Fin (N + 1) →₀ ℕ :=
  ∑ t ∈ Finset.range L, Finsupp.single (l + (t : Fin (N + 1))) 2

/-- An arc followed by a `1`. -/
noncomputable def arcOne (l : Fin (N + 1)) (L : ℕ) : Fin (N + 1) →₀ ℕ :=
  arc l L + Finsupp.single (l + (L : Fin (N + 1))) 1

/-- An arc followed by a `1` and a `2`. -/
noncomputable def arcOneTwo (l : Fin (N + 1)) (L : ℕ) : Fin (N + 1) →₀ ℕ :=
  arcOne l L + Finsupp.single (l + (L : Fin (N + 1)) + 1) 2

/-- `4 e_l`. -/
noncomputable def four (l : Fin (N + 1)) : Fin (N + 1) →₀ ℕ := Finsupp.single l 4

/-- The exponent vector of `prod_j x_j^2`. -/
noncomputable def twos (N : ℕ) : Fin (N + 1) →₀ ℕ := ∑ j : Fin (N + 1), Finsupp.single j 2

lemma arcOneTwo_eq (l : Fin (N + 1)) (L : ℕ) : arcOneTwo l L =
    arcOne l L + Finsupp.single (l + (L : Fin (N + 1)) + 1) 2 := rfl

lemma arc_zero (l : Fin (N + 1)) : arc l 0 = 0 := by simp [arc]

lemma arc_succ (l : Fin (N + 1)) (L : ℕ) :
    arc l (L + 1) = arc l L + Finsupp.single (l + (L : Fin (N + 1))) 2 := by
  simp only [arc, Finset.sum_range_succ]

lemma arc_add (l : Fin (N + 1)) (L M : ℕ) :
    arc l (L + M) = arc l L + arc (l + (L : Fin (N + 1))) M := by
  induction M with
  | zero => simp [arc_zero]
  | succ M ih =>
    rw [← Nat.add_assoc, arc_succ, ih, arc_succ, add_assoc]
    congr 3
    push_cast
    ring

lemma arc_one (l : Fin (N + 1)) : arc l 1 = Finsupp.single l 2 := by
  simp [arc]

lemma arcOneTwo_zero (l : Fin (N + 1)) :
    arcOneTwo l 0 = Finsupp.single l 1 + Finsupp.single (l + 1) 2 := by
  simp [arcOneTwo, arcOne, arc]

/-- A full turn covers every coordinate exactly once. -/
lemma arc_full (l : Fin (N + 1)) : arc l (N + 1) = twos N := by
  unfold arc twos
  rw [Finset.sum_range]
  simp only [Fin.cast_val_eq_self]
  exact Fintype.sum_equiv (Equiv.addLeft l) _ _ (fun _ => rfl)

/-- `prod_k x_k^2 / x_j` is a new variable. -/
lemma arcOne_full (j : Fin (N + 1)) :
    arcOne (j + 1) N + Finsupp.single j 1 = twos N := by
  have h : j + 1 + (N : Fin (N + 1)) = j := by
    have h0 : ((N + 1 : ℕ) : Fin (N + 1)) = 0 := by simp
    calc j + 1 + (N : Fin (N + 1)) = j + ((N + 1 : ℕ) : Fin (N + 1)) := by push_cast; ring
      _ = j := by rw [h0, add_zero]
  rw [← arc_full (j + 1), arc_succ, arcOne, h, add_assoc, ← Finsupp.single_add]

/-- The index set of the new variables. -/
abbrev Idx (N : ℕ) : Type := (Fin (N + 1) × Fin (N + 1)) ⊕ (Fin (N + 1) × Fin (N + 1)) ⊕
  (Fin (N + 1) × Fin (N + 1)) ⊕ Fin (N + 1)

/-- The new variables. -/
noncomputable def var : Idx N → (Fin (N + 1) →₀ ℕ)
  | .inl p => arc p.1 (p.2.val + 1)
  | .inr (.inl p) => arcOne p.1 p.2.val
  | .inr (.inr (.inl p)) => arcOneTwo p.1 p.2.val
  | .inr (.inr (.inr l)) => four l

/-- The quadratization. -/
noncomputable def quad (N : ℕ) : Finset (Fin (N + 1) →₀ ℕ) := by
  classical exact Finset.univ.image (var (N := N))

lemma mem_quad (i : Idx N) : var i ∈ quad N := by
  classical
  unfold quad
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma exists_of_mem_quad {m : Fin (N + 1) →₀ ℕ} (h : m ∈ quad N) : ∃ i : Idx N, var i = m := by
  classical
  unfold quad at h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

lemma arc_mem (l : Fin (N + 1)) {L : ℕ} (h1 : 1 ≤ L) (h : L ≤ N + 1) : arc l L ∈ quad N := by
  have := mem_quad (N := N) (.inl (l, ⟨L - 1, by omega⟩))
  simpa [var, Nat.sub_add_cancel h1] using this

lemma arcOne_mem (l : Fin (N + 1)) {L : ℕ} (h : L ≤ N) : arcOne l L ∈ quad N :=
  mem_quad (N := N) (.inr (.inl (l, ⟨L, by omega⟩)))

lemma arcOneTwo_mem (l : Fin (N + 1)) {L : ℕ} (h : L ≤ N) : arcOneTwo l L ∈ quad N :=
  mem_quad (N := N) (.inr (.inr (.inl (l, ⟨L, by omega⟩))))

lemma four_mem (l : Fin (N + 1)) : four l ∈ quad N :=
  mem_quad (N := N) (.inr (.inr (.inr l)))

lemma card_quad (N : ℕ) : (quad N).card ≤ 3 * (N + 1) ^ 2 + (N + 1) := by
  classical
  unfold quad
  refine Finset.card_image_le.trans ?_
  simp [Idx, Fintype.card_sum, Fintype.card_prod]
  nlinarith

lemma zero_notMem_quad : (0 : Fin (N + 1) →₀ ℕ) ∉ quad N := by
  intro h
  obtain ⟨i, hi⟩ := exists_of_mem_quad h
  rcases i with p | p | p | l
  · have := congrArg (fun f => f (p.1 + ((p.2.val : ℕ) : Fin (N + 1)))) hi
    simp [var, arc_succ] at this
  · have := congrArg (fun f => f (p.1 + ((p.2.val : ℕ) : Fin (N + 1)))) hi
    simp [var, arcOne] at this
  · have := congrArg (fun f => f (p.1 + ((p.2.val : ℕ) : Fin (N + 1)))) hi
    simp [var, arcOneTwo, arcOne] at this
  · have := congrArg (fun f => f l) hi
    simp [var, four] at this

/-- `e` is a variable or a product of two variables. -/
def Rep (N : ℕ) (e : Fin (N + 1) →₀ ℕ) : Prop :=
  e ∈ quad N ∨ ∃ a ∈ quad N, ∃ b ∈ quad N, e = a + b

/-- Support of an arc. -/
lemma exists_of_arc_ne_zero {l j : Fin (N + 1)} {L : ℕ} (h : arc l L j ≠ 0) :
    ∃ t < L, j = l + (t : Fin (N + 1)) := by
  unfold arc at h
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  by_contra hj
  exact hne (Finsupp.single_eq_of_ne hj)

/-- Splitting an arc at one of its positions. -/
lemma arc_split (l : Fin (N + 1)) (t M : ℕ) :
    arc l (t + 1 + M) = arc l t + Finsupp.single (l + (t : Fin (N + 1))) 2 +
      arc (l + (t : Fin (N + 1)) + 1) M := by
  rw [arc_add, arc_succ]
  congr 2
  push_cast
  ring

lemma ne_zero_or {f g : Fin (N + 1) →₀ ℕ} {j : Fin (N + 1)} (h : (f + g) j ≠ 0) :
    f j ≠ 0 ∨ g j ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by simp [hc.1, hc.2])

lemma eq_of_single_ne_zero {i j : Fin (N + 1)} {k : ℕ}
    (h : (Finsupp.single i k : Fin (N + 1) →₀ ℕ) j ≠ 0) : j = i := by
  by_contra hj
  exact h (Finsupp.single_eq_of_ne hj)

lemma ne_zero_of_add {m' m : Fin (N + 1) →₀ ℕ} {j : Fin (N + 1)}
    (h : m' + Finsupp.single j 1 = m) : m j ≠ 0 := by
  rw [← h]
  simp

/-- Closure under the quadratic term `x_{j+1}^2`. -/
lemma rep_quadratic (i : Idx N) (m' : Fin (N + 1) →₀ ℕ) (j : Fin (N + 1))
    (h : m' + Finsupp.single j 1 = var i) : Rep N (m' + Finsupp.single (j + 1) 2) := by
  have hj := ne_zero_of_add h
  have two (k : Fin (N + 1)) : (Finsupp.single k 2 : Fin (N + 1) →₀ ℕ) =
      Finsupp.single k 1 + Finsupp.single k 1 := by rw [← Finsupp.single_add]
  rcases i with ⟨l, L, hL⟩ | ⟨l, L, hL⟩ | ⟨l, L, hL⟩ | l
  · -- an arc
    simp only [var] at h hj
    obtain ⟨t, ht, rfl⟩ := exists_of_arc_ne_zero hj
    obtain ⟨M, hM⟩ : ∃ M, L + 1 = t + 1 + M := ⟨L - t, by omega⟩
    rw [hM, arc_split, two] at h
    have hm : m' = arcOne l t + arc (l + (t : Fin (N + 1)) + 1) M := by
      apply add_right_cancel (b := Finsupp.single (l + (t : Fin (N + 1))) 1)
      rw [h, arcOne]
      abel
    have hs : m' + Finsupp.single (l + (t : Fin (N + 1)) + 1) 2 =
        arcOneTwo l t + arc (l + (t : Fin (N + 1)) + 1) M := by
      rw [hm, arcOneTwo]
      abel
    rw [hs]
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · left
      rw [arc_zero, add_zero]
      exact arcOneTwo_mem _ (by omega)
    · exact Or.inr ⟨_, arcOneTwo_mem _ (by omega), _, arc_mem _ hpos (by omega), rfl⟩
  · -- an arc followed by a one
    simp only [var] at h hj
    rcases ne_zero_or hj with hj | hj
    · obtain ⟨t, ht, rfl⟩ := exists_of_arc_ne_zero hj
      obtain ⟨M, hM⟩ : ∃ M, L = t + 1 + M := ⟨L - t - 1, by omega⟩
      subst hM
      have he : l + ((t + 1 + M : ℕ) : Fin (N + 1)) =
          l + (t : Fin (N + 1)) + 1 + (M : Fin (N + 1)) := by push_cast; ring
      rw [arcOne, arc_split, two, he] at h
      have hm : m' = arcOne l t + arcOne (l + (t : Fin (N + 1)) + 1) M := by
        apply add_right_cancel (b := Finsupp.single (l + (t : Fin (N + 1))) 1)
        rw [h, arcOne, arcOne]
        abel
      refine Or.inr ⟨arcOneTwo l t, arcOneTwo_mem _ (by omega),
        arcOne (l + (t : Fin (N + 1)) + 1) M, arcOne_mem _ (by omega), ?_⟩
      rw [hm, arcOneTwo]
      abel
    · obtain rfl := eq_of_single_ne_zero hj
      have hm : m' = arc l L := add_right_cancel h
      rw [hm, ← arc_one]
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · left
        rw [arc_zero, zero_add]
        exact arc_mem _ le_rfl (by omega)
      · exact Or.inr ⟨_, arc_mem _ hpos (by omega), _, arc_mem _ le_rfl (by omega), rfl⟩
  · -- an arc followed by a one and a two
    simp only [var] at h hj
    rcases ne_zero_or hj with hj | hj
    · rcases ne_zero_or hj with hj | hj
      · obtain ⟨t, ht, rfl⟩ := exists_of_arc_ne_zero hj
        obtain ⟨M, hM⟩ : ∃ M, L = t + 1 + M := ⟨L - t - 1, by omega⟩
        subst hM
        have he : l + ((t + 1 + M : ℕ) : Fin (N + 1)) =
            l + (t : Fin (N + 1)) + 1 + (M : Fin (N + 1)) := by push_cast; ring
        rw [arcOneTwo, arcOne, arc_split, two (l + (t : Fin (N + 1))), he] at h
        have hm : m' = arcOne l t + arcOneTwo (l + (t : Fin (N + 1)) + 1) M := by
          apply add_right_cancel (b := Finsupp.single (l + (t : Fin (N + 1))) 1)
          rw [h, arcOneTwo, arcOne, arcOne]
          abel
        refine Or.inr ⟨arcOneTwo l t, arcOneTwo_mem _ (by omega),
          arcOneTwo (l + (t : Fin (N + 1)) + 1) M, arcOneTwo_mem _ (by omega), ?_⟩
        rw [hm, arcOneTwo_eq l t]
        abel
      · obtain rfl := eq_of_single_ne_zero hj
        have hm : m' = arc l L + Finsupp.single (l + (L : Fin (N + 1)) + 1) 2 := by
          apply add_right_cancel (b := Finsupp.single (l + (L : Fin (N + 1))) 1)
          rw [h, arcOneTwo, arcOne]
          abel
        have hs : m' + Finsupp.single (l + (L : Fin (N + 1)) + 1) 2 =
            arc l L + four (l + (L : Fin (N + 1)) + 1) := by
          rw [hm, four, add_assoc, ← Finsupp.single_add]
        rw [hs]
        rcases Nat.eq_zero_or_pos L with rfl | hpos
        · left
          rw [arc_zero, zero_add]
          exact four_mem _
        · exact Or.inr ⟨_, arc_mem _ hpos (by omega), _, four_mem _, rfl⟩
    · obtain rfl := eq_of_single_ne_zero hj
      have hm : m' = arcOne l L + Finsupp.single (l + (L : Fin (N + 1)) + 1) 1 := by
        apply add_right_cancel (b := Finsupp.single (l + (L : Fin (N + 1)) + 1) 1)
        rw [h, arcOneTwo, two]
        abel
      refine Or.inr ⟨arcOne l L, arcOne_mem _ (by omega),
        arcOneTwo (l + (L : Fin (N + 1)) + 1) 0, arcOneTwo_mem _ (by omega), ?_⟩
      rw [hm, arcOneTwo_zero, add_assoc]
  · -- a fourth power
    simp only [var, four] at h hj
    obtain rfl := eq_of_single_ne_zero hj
    have hm : m' = Finsupp.single j 3 := by
      apply add_right_cancel (b := Finsupp.single j 1)
      rw [h, ← Finsupp.single_add]
    refine Or.inr ⟨arc j 1, arc_mem _ le_rfl (by omega), arcOneTwo j 0,
      arcOneTwo_mem _ (by omega), ?_⟩
    rw [hm, arcOneTwo_zero, arc_one, ← add_assoc, ← Finsupp.single_add]

/-- Closure under the product term `prod_k x_k^2`. -/
lemma rep_product {m' : Fin (N + 1) →₀ ℕ} {j : Fin (N + 1)}
    (h : m' + Finsupp.single j 1 ∈ quad N) : Rep N (m' + twos N) := by
  refine Or.inr ⟨_, h, arcOne (j + 1) N, arcOne_mem _ le_rfl, ?_⟩
  rw [← arcOne_full j]
  abel

lemma rhs_eq (R : Type) [CommRing R] (i : Fin (N + 1)) :
    rhs R (N + 1) i = monomial (Finsupp.single (i + 1) 2) 1 + monomial (twos N) 1 := by
  unfold rhs twos
  rw [finRotate_apply, monomial_sum_one, X_pow_eq_monomial]
  simp only [X_pow_eq_monomial]

/-- The monomials occurring in the derivative of `x^m`. -/
lemma mem_support_lieDeriv {m e : Fin (N + 1) →₀ ℕ}
    (h : e ∈ (lieDeriv (monomial m (1 : ℚ))).support) :
    ∃ (j : Fin (N + 1)) (m' : Fin (N + 1) →₀ ℕ), m' + Finsupp.single j 1 = m ∧
      (e = m' + Finsupp.single (j + 1) 2 ∨ e = m' + twos N) := by
  classical
  rw [mem_support_iff, lieDeriv, coeff_sum] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [pderiv_monomial, rhs_eq, mul_add, monomial_mul_monomial, monomial_mul_monomial,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial] at hj
  have hm : m j ≠ 0 := by
    intro h0
    simp [h0] at hj
  refine ⟨j, m - Finsupp.single j 1, ?_, ?_⟩
  · exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm))
  · by_contra hc
    push Not at hc
    rw [ite_eq_right (fun h => hc.1 h.symm), ite_eq_right (fun h => hc.2 h.symm)] at hj
    simp at hj

/-- The arcs form a monomial quadratization. -/
theorem isMonomialQuadratization_quad (N : ℕ) : IsMonomialQuadratization (N + 1) (quad N) := by
  refine ⟨zero_notMem_quad, ⟨0, ?_⟩, ?_⟩
  · have := arcOne_mem (0 : Fin (N + 1)) (Nat.zero_le N)
    simpa [arcOne, arc_zero] using this
  · intro m hm e he
    obtain ⟨j, m', h, hc⟩ := mem_support_lieDeriv he
    right
    rcases hc with rfl | rfl
    · obtain ⟨i, hi⟩ := exists_of_mem_quad hm
      exact rep_quadratic i m' j (h.trans hi.symm)
    · exact rep_product (h ▸ hm)

/-- Quadratic upper bound for every dimension. -/
theorem exists_small_quadratization (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (Fin n →₀ ℕ), IsMonomialQuadratization n S ∧ S.card ≤ 3 * n ^ 2 + n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  exact ⟨quad N, isMonomialQuadratization_quad N, card_quad N⟩

/-! ### Quadratizations by polynomials -/

/-- Polynomials of degree at most two in the family `w`. -/
def quadratics {ℓ : ℕ} (w : Fin ℓ → MvPolynomial (Fin (N + 1)) ℂ) :
    Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ) where
  carrier := {f | ∃ q : MvPolynomial (Fin ℓ) ℂ, q.totalDegree ≤ 2 ∧ aeval w q = f}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), map_add _ _ _⟩
  smul_mem' := by
    rintro c f ⟨p, hp, rfl⟩
    exact ⟨c • p, (totalDegree_smul_le c p).trans hp, map_smul _ _ _⟩

/-- The variables of `quad N` as an indexed family of monomials. -/
noncomputable def family (N : ℕ) (j : Fin (quad N).card) : MvPolynomial (Fin (N + 1)) ℂ :=
  monomial ((quad N).equivFin.symm j).val 1

lemma family_index {m : Fin (N + 1) →₀ ℕ} (h : m ∈ quad N) :
    family N ((quad N).equivFin ⟨m, h⟩) = monomial m 1 := by
  simp [family]

lemma monomial_mem_quadratics {e : Fin (N + 1) →₀ ℕ} (h : Rep N e) :
    monomial e 1 ∈ quadratics (family N) := by
  rcases h with h | ⟨a, ha, b, hb, rfl⟩
  · refine ⟨X ((quad N).equivFin ⟨e, h⟩), ?_, ?_⟩
    · rw [totalDegree_X]
      norm_num
    · rw [aeval_X, family_index h]
  · refine ⟨X ((quad N).equivFin ⟨a, ha⟩) * X ((quad N).equivFin ⟨b, hb⟩), ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    · rw [map_mul, aeval_X, aeval_X, family_index ha, family_index hb, monomial_mul_monomial,
        one_mul]

/-- The same variables form a quadratization in the sense of arbitrary polynomials. -/
theorem isPolynomialQuadratization_family (N : ℕ) :
    IsPolynomialQuadratization (N + 1) (quad N).card (family N) := by
  constructor
  · have h : Finsupp.single 0 1 ∈ quad N := by
      have := arcOne_mem (0 : Fin (N + 1)) (Nat.zero_le N)
      simpa [arcOne, arc_zero] using this
    exact ⟨0, _, family_index h⟩
  · intro i
    obtain ⟨⟨m, hm⟩, rfl⟩ := (quad N).equivFin.surjective i
    rw [family_index hm]
    suffices h : lieDeriv (monomial m (1 : ℂ)) ∈ quadratics (family N) from h
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [pderiv_monomial, rhs_eq, mul_add, monomial_mul_monomial, monomial_mul_monomial]
    by_cases h0 : m j = 0
    · simp [h0]
    · have hm' : m - Finsupp.single j 1 + Finsupp.single j 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))
      obtain ⟨k, hk⟩ := exists_of_mem_quad hm
      have h1 := monomial_mem_quadratics (rep_quadratic k _ j (hm'.trans hk.symm))
      have h2 := monomial_mem_quadratics (rep_product (hm'.symm ▸ hm))
      have key (e : Fin (N + 1) →₀ ℕ) (r : ℂ) : monomial e r = r • monomial e (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [key _ (1 * (m j : ℂ) * 1), key (m - Finsupp.single j 1 + twos N)]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- Quadratic upper bound for quadratizations by arbitrary polynomials. -/
theorem exists_small_polynomial_quadratization (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → MvPolynomial (Fin n) ℂ),
      IsPolynomialQuadratization n ℓ w ∧ ℓ ≤ 3 * n ^ 2 + n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, _, isPolynomialQuadratization_family N, card_quad N⟩

/-! ### Growth -/

/-- No exponential lower bound is compatible with a quadratic upper bound. -/
lemma not_exp_le {c : ℝ} (hc : 0 < c) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧ ((3 * n ^ 2 + n : ℕ) : ℝ) < Real.exp (c * n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (24 / c ^ 3)
  refine ⟨max (max n₀ 1) k, by omega, by omega, ?_⟩
  set n : ℕ := max (max n₀ 1) k with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnk : 24 / c ^ 3 < n := hk.trans_le (by exact_mod_cast (show k ≤ n by omega))
  have hc3 : 0 < c ^ 3 := by positivity
  rw [div_lt_iff₀ hc3] at hnk
  have hexp := Real.pow_div_factorial_le_exp (x := c * n) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at hexp
  refine lt_of_lt_of_le ?_ hexp
  rw [lt_div_iff₀ (by norm_num)]
  push_cast
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hnk hn2]

end BR.SCI0045

/-- The exponential lower bound for monomial quadratizations is false. -/
theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.QuadratizationExponentialLowerBound.Goal) := by
  rintro ⟨c, hc, n₀, h⟩
  obtain ⟨n, hn₀, hn1, hlt⟩ := BR.SCI0045.not_exp_le hc n₀
  obtain ⟨S, hS, hcard⟩ := BR.SCI0045.exists_small_quadratization n hn1
  have h1 := h n hn₀ S hS
  have h2 : (S.card : ℝ) ≤ ((3 * n ^ 2 + n : ℕ) : ℝ) := by exact_mod_cast hcard
  exact absurd (h1.trans h2) (not_le.mpr hlt)

/-- The stronger statement for arbitrary polynomials is false as well. -/
theorem BR.disproof_polynomial :
    ¬ (Boundless.Problems.Curated.QuadratizationExponentialLowerBound.GoalPolynomial) := by
  rintro ⟨c, hc, n₀, h⟩
  obtain ⟨n, hn₀, hn1, hlt⟩ := BR.SCI0045.not_exp_le hc n₀
  obtain ⟨ℓ, w, hw, hcard⟩ := BR.SCI0045.exists_small_polynomial_quadratization n hn1
  have h1 := h n hn₀ ℓ w hw
  have h2 : (ℓ : ℝ) ≤ ((3 * n ^ 2 + n : ℕ) : ℝ) := by exact_mod_cast hcard
  exact absurd (h1.trans h2) (not_le.mpr hlt)

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.QuadratizationExponentialLowerBound.Goal) :=
  BR.disproof
