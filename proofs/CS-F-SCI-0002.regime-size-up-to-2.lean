import Boundless.Problems.Curated.CrouzeixConjecture
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CrouzeixSmall

open Boundless.Problems.Curated.CrouzeixConjecture
open Matrix Polynomial

private lemma norm2_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ norm2 v :=
  Real.sqrt_nonneg _

private lemma sum_norm_sq_nonneg {n : ℕ} (v : Fin n → ℂ) :
    0 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm2_sq {n : ℕ} (v : Fin n → ℂ) :
    norm2 v ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (sum_norm_sq_nonneg v)

private lemma norm2_fin2_sq (v : Fin 2 → ℂ) :
    norm2 v ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [norm2_sq, Fin.sum_univ_two]

private lemma norm2_fin2_eq_one {v : Fin 2 → ℂ} (h : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1) :
    norm2 v = 1 := by
  unfold norm2
  rw [Fin.sum_univ_two, h, Real.sqrt_one]

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma exists_complex_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set r : ℝ := ‖z‖
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [show r = ‖z‖ from rfl, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hr_nonneg : 0 ≤ r := norm_nonneg z
  have h1 : 0 ≤ (r + z.re) / 2 := by nlinarith
  have h2 : 0 ≤ (r - z.re) / 2 := by nlinarith
  set u : ℝ := Real.sqrt ((r + z.re) / 2)
  set v : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt h1
  have hv : v ^ 2 = (r - z.re) / 2 := Real.sq_sqrt h2
  have huv_nonneg : 0 ≤ 2 * u * v := by positivity
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by nlinarith
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      nlinarith
    · simp only [sq, Complex.mul_im]
      have h2uv : 2 * u * v = z.im := by nlinarith
      linarith
  · refine ⟨⟨u, -v⟩, ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      nlinarith
    · simp only [sq, Complex.mul_im]
      have h2uv : 2 * u * v = -z.im := by nlinarith
      linarith

private lemma mobius_norm_sq_identity (z β : ℂ) :
    ‖1 - star β * z‖ ^ 2 - ‖z - β‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖β‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma mobius_denom_ne_zero {z β : ℂ} (hz : ‖z‖ < 1) (hβ : ‖β‖ < 1) :
    1 - star β * z ≠ 0 := by
  intro h
  have h1 : star β * z = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖star β * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, norm_star] at h2
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hβ0 : 0 ≤ ‖β‖ := norm_nonneg β
  nlinarith

private lemma mobius_norm_lt_one {z β : ℂ} (hz : ‖z‖ < 1) (hβ : ‖β‖ < 1) :
    ‖(z - β) / (1 - star β * z)‖ < 1 := by
  have hd : 1 - star β * z ≠ 0 := mobius_denom_ne_zero hz hβ
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  have hsq : ‖1 - star β * z‖ ^ 2 - ‖z - β‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖β‖ ^ 2) :=
    mobius_norm_sq_identity z β
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hβ0 : 0 ≤ ‖β‖ := norm_nonneg β
  have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖β‖ ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith)
  have h1 : 0 ≤ ‖1 - star β * z‖ := norm_nonneg _
  have h2 : 0 ≤ ‖z - β‖ := norm_nonneg _
  nlinarith

private lemma upper_tri_norm_bound (α β γ : ℂ) (v : Fin 2 → ℂ)
    (hα : ‖α‖ ≤ 2) (hβ : ‖β‖ ≤ 2)
    (hγ : ‖γ‖ ^ 2 ≤ (4 - ‖α‖ ^ 2) * (4 - ‖β‖ ^ 2) / 4) :
    norm2 ((Matrix.of ![![α, γ], ![0, β]]) *ᵥ v) ≤ 2 * norm2 v := by
  set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![α, γ], ![0, β]]
  have h_nonneg : 0 ≤ 2 * norm2 v := by
    have := norm2_nonneg v
    linarith
  have h_sq : norm2 (B *ᵥ v) ^ 2 ≤ (2 * norm2 v) ^ 2 := by
    rw [norm2_fin2_sq, mul_pow, norm2_fin2_sq]
    have hB0 : (B *ᵥ v) 0 = α * v 0 + γ * v 1 := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB1 : (B *ᵥ v) 1 = β * v 1 := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hB0, hB1, norm_mul]
    set a := ‖α‖
    set b := ‖β‖
    set c := ‖γ‖
    set X := ‖v 0‖
    set Y := ‖v 1‖
    have ha0 : 0 ≤ a := norm_nonneg α
    have hb0 : 0 ≤ b := norm_nonneg β
    have hc0 : 0 ≤ c := norm_nonneg γ
    have hX0 : 0 ≤ X := norm_nonneg (v 0)
    have hY0 : 0 ≤ Y := norm_nonneg (v 1)
    have htri : ‖α * v 0 + γ * v 1‖ ≤ a * X + c * Y := by
      calc ‖α * v 0 + γ * v 1‖
          ≤ ‖α * v 0‖ + ‖γ * v 1‖ := norm_add_le _ _
        _ = a * X + c * Y := by rw [norm_mul, norm_mul]
    have htri_sq : ‖α * v 0 + γ * v 1‖ ^ 2 ≤ (a * X + c * Y) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have ha_sq : a ^ 2 ≤ 4 := by nlinarith
    have hb_sq : b ^ 2 ≤ 4 := by nlinarith
    have hkey : (a * X + c * Y) ^ 2 + (b * Y) ^ 2 ≤ 4 * (X ^ 2 + Y ^ 2) := by
      by_cases ha2 : 4 - a ^ 2 = 0
      · have hc0' : c = 0 := by nlinarith
        rw [hc0']
        nlinarith [sq_nonneg X, sq_nonneg Y]
      · have ha_pos : 0 < 4 - a ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm ha2)
        have hmul : 0 ≤ (4 - a ^ 2) * (4 * (X ^ 2 + Y ^ 2) -
            ((a * X + c * Y) ^ 2 + (b * Y) ^ 2)) := by
          have hid : (4 - a ^ 2) * (4 * (X ^ 2 + Y ^ 2) -
              ((a * X + c * Y) ^ 2 + (b * Y) ^ 2)) =
              ((4 - a ^ 2) * X - a * c * Y) ^ 2 +
              ((4 - a ^ 2) * (4 - b ^ 2) - 4 * c ^ 2) * Y ^ 2 := by ring
          rw [hid]
          have hdisc : 0 ≤ (4 - a ^ 2) * (4 - b ^ 2) - 4 * c ^ 2 := by linarith
          nlinarith [sq_nonneg ((4 - a ^ 2) * X - a * c * Y), sq_nonneg Y]
        nlinarith
    linarith
  have h1 := norm2_nonneg (B *ᵥ v)
  nlinarith

private lemma crouzeix_zero : CrouzeixAt 0 := by
  intro A p M _ v
  have hv : norm2 v = 0 := by simp [norm2]
  have hAv : norm2 ((Polynomial.aeval A p) *ᵥ v) = 0 := by simp [norm2]
  rw [hv, hAv]
  simp

private lemma aeval_fin1 (A : Matrix (Fin 1) (Fin 1) ℂ) (p : Polynomial ℂ) :
    (Polynomial.aeval A p) 0 0 = p.eval (A 0 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, eval_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial]
    have hpow : (A ^ n) 0 0 = (A 0 0) ^ n := by
      induction n with
      | zero => simp
      | succ k hk =>
        rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, hk]
    simp [Algebra.algebraMap_eq_smul_one, hpow]

private lemma crouzeix_one : CrouzeixAt 1 := by
  intro A p M hM v
  have hmem : A 0 0 ∈ numRange A := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · simp [norm2]
    · simp [Matrix.mulVec, dotProduct]
  have hle : ‖p.eval (A 0 0)‖ ≤ M := hM (A 0 0) hmem
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hle
  have hv0 : 0 ≤ norm2 v := norm2_nonneg v
  have h_eq : norm2 ((Polynomial.aeval A p) *ᵥ v) = ‖p.eval (A 0 0)‖ * norm2 v := by
    unfold norm2
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hmv : ((Polynomial.aeval A p) *ᵥ v) 0 = p.eval (A 0 0) * v 0 := by
      simp [Matrix.mulVec, dotProduct, aeval_fin1]
    rw [hmv, norm_mul, mul_pow, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [h_eq]
  nlinarith

private def IsUnitary2 (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

private lemma norm2_unitary_mulVec {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsUnitary2 U) (v : Fin 2 → ℂ) : norm2 (U *ᵥ v) = norm2 v := by
  have hsq : norm2 (U *ᵥ v) ^ 2 = norm2 v ^ 2 := by
    have hc : (((norm2 (U *ᵥ v) ^ 2 : ℝ) : ℂ)) = ((norm2 v ^ 2 : ℝ) : ℂ) := by
      rw [norm2_sq, norm2_sq]
      push_cast
      have h1 : ∀ w : Fin 2 → ℂ,
          ∑ i : Fin 2, (‖w i‖ : ℂ) ^ 2 = ∑ i : Fin 2, star (w i) * w i := by
        intro w
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.ofReal_pow, star_mul_self_eq_norm_sq]
      rw [h1, h1]
      have h2 : ∑ i : Fin 2, star ((U *ᵥ v) i) * (U *ᵥ v) i =
          ∑ j : Fin 2, star (v j) * ((U.conjTranspose * U) *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, star_add, star_mul]
        ring
      rw [h2, hU.1, Matrix.one_mulVec]
    exact Complex.ofReal_injective hc
  have h1 := norm2_nonneg (U *ᵥ v)
  have h2 := norm2_nonneg v
  nlinarith

private lemma aeval_conj_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsUnitary2 U) (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (U.conjTranspose * A * U) p =
      U.conjTranspose * Polynomial.aeval A p * U := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial]
    have hpow : (U.conjTranspose * A * U) ^ n = U.conjTranspose * A ^ n * U := by
      induction n with
      | zero =>
        simp [hU.1]
      | succ k hk =>
        rw [pow_succ, pow_succ, hk]
        calc U.conjTranspose * A ^ k * U * (U.conjTranspose * A * U)
            = U.conjTranspose * A ^ k * (U * U.conjTranspose) * A * U := by
              simp only [Matrix.mul_assoc]
          _ = U.conjTranspose * (A ^ k * A) * U := by
              rw [hU.2, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hpow, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.mul_assoc]

private lemma numRange_conj_unitary_subset {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsUnitary2 U) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    numRange (U.conjTranspose * A * U) ⊆ numRange A := by
  intro z ⟨x, hx1, hxz⟩
  refine ⟨U *ᵥ x, by rw [norm2_unitary_mulVec hU, hx1], ?_⟩
  rw [hxz]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, star_add, star_mul]
  ring

private lemma crouzeix_of_unitary_conj {A U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsUnitary2 U)
    (hT : ∀ (p : Polynomial ℂ) (M : ℝ),
      (∀ z ∈ numRange (U.conjTranspose * A * U), ‖p.eval z‖ ≤ M) →
      ∀ v : Fin 2 → ℂ,
        norm2 ((Polynomial.aeval (U.conjTranspose * A * U) p) *ᵥ v) ≤ 2 * M * norm2 v) :
    ∀ (p : Polynomial ℂ) (M : ℝ),
      (∀ z ∈ numRange A, ‖p.eval z‖ ≤ M) →
      ∀ v : Fin 2 → ℂ, norm2 ((Polynomial.aeval A p) *ᵥ v) ≤ 2 * M * norm2 v := by
  intro p M hM v
  have hM' : ∀ z ∈ numRange (U.conjTranspose * A * U), ‖p.eval z‖ ≤ M :=
    fun z hz => hM z (numRange_conj_unitary_subset hU A hz)
  have h1 := hT p M hM' (U.conjTranspose *ᵥ v)
  rw [aeval_conj_unitary hU A p] at h1
  have hU' : IsUnitary2 U.conjTranspose := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]; exact hU.2
    · rw [Matrix.conjTranspose_conjTranspose]; exact hU.1
  have hLHS : (U.conjTranspose * Polynomial.aeval A p * U) *ᵥ (U.conjTranspose *ᵥ v) =
      U.conjTranspose *ᵥ ((Polynomial.aeval A p) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU.2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hLHS, norm2_unitary_mulVec hU', norm2_unitary_mulVec hU'] at h1
  exact h1

private lemma unitary_from_unit_vec {e : Fin 2 → ℂ} (he : ‖e 0‖ ^ 2 + ‖e 1‖ ^ 2 = 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    IsUnitary2 (Matrix.of ![![e 0, -(star (e 1)) * ζ], ![e 1, star (e 0) * ζ]]) := by
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![e 0, -(star (e 1)) * ζ], ![e 1, star (e 0) * ζ]]
  have hζ1 : star ζ * ζ = 1 := by
    rw [star_mul_self_eq_norm_sq, hζ]
    simp
  have hζ2 : ζ * star ζ = 1 := by rw [mul_comm]; exact hζ1
  have hec : star (e 0) * e 0 + star (e 1) * e 1 = 1 := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
    exact_mod_cast he
  have hec' : e 0 * star (e 0) + e 1 * star (e 1) = 1 := by
    rw [mul_comm (e 0), mul_comm (e 1)]
    exact hec
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.sum_univ_two, star_mul, star_neg, star_star, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, ite_true, ite_false, Fin.reduceEq]
    · exact hec
    · ring
    · ring
    · calc _ = (e 0 * star (e 0) + e 1 * star (e 1)) * (star ζ * ζ) := by ring
        _ = 1 := by rw [hec', hζ1, mul_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.sum_univ_two, star_mul, star_neg, star_star, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, ite_true, ite_false, Fin.reduceEq]
    · calc _ = e 0 * star (e 0) + e 1 * star (e 1) * (ζ * star ζ) := by ring
        _ = 1 := by rw [hζ2, mul_one, hec']
    · calc _ = e 0 * star (e 1) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ2, sub_self, mul_zero]
    · calc _ = e 1 * star (e 0) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ2, sub_self, mul_zero]
    · calc _ = e 1 * star (e 1) + e 0 * star (e 0) * (ζ * star ζ) := by ring
        _ = 1 := by rw [hζ2, mul_one, add_comm, hec']

private lemma exists_unit_eigenvector (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (l : ℂ) (e : Fin 2 → ℂ), ‖e 0‖ ^ 2 + ‖e 1‖ ^ 2 = 1 ∧ A *ᵥ e = l • e := by
  by_cases h10 : A 1 0 = 0
  · refine ⟨A 0 0, ![1, 0], by simp, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
  · set tr := A 0 0 + A 1 1
    set det := A 0 0 * A 1 1 - A 0 1 * A 1 0
    obtain ⟨δ, hδ⟩ := exists_complex_sq (tr ^ 2 - 4 * det)
    set l : ℂ := (tr + δ) / 2
    have hchar : (A 0 0 - l) * (A 1 1 - l) - A 0 1 * A 1 0 = 0 := by
      have h1 : l ^ 2 - tr * l + det = 0 := by
        have h2 : (2 * l - tr) ^ 2 = tr ^ 2 - 4 * det := by
          rw [show 2 * l - tr = δ by ring, hδ]
        linear_combination h2 / 4
      linear_combination h1
    set u : Fin 2 → ℂ := ![l - A 1 1, A 1 0]
    have hu_nz : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
      have hpos : 0 < ‖A 1 0‖ := norm_pos_iff.mpr h10
      have h0 : 0 ≤ ‖u 0‖ ^ 2 := sq_nonneg _
      have h1 : 0 < ‖u 1‖ ^ 2 := by
        rw [show u 1 = A 1 0 from rfl]
        exact sq_pos_of_pos hpos
      linarith
    set r : ℝ := Real.sqrt (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_nz
    have hr_sq : r ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := Real.sq_sqrt (le_of_lt hu_nz)
    set e : Fin 2 → ℂ := fun i => (r : ℂ)⁻¹ * u i
    refine ⟨l, e, ?_, ?_⟩
    · simp only [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      field_simp
      linarith
    · ext i
      fin_cases i
      · simp only [e, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hrow : A 0 0 * (l - A 1 1) + A 0 1 * A 1 0 = l * (l - A 1 1) := by
          linear_combination -hchar
        calc A 0 0 * ((r : ℂ)⁻¹ * (l - A 1 1)) + A 0 1 * ((r : ℂ)⁻¹ * A 1 0)
            = (r : ℂ)⁻¹ * (A 0 0 * (l - A 1 1) + A 0 1 * A 1 0) := by ring
          _ = (r : ℂ)⁻¹ * (l * (l - A 1 1)) := by rw [hrow]
          _ = l * ((r : ℂ)⁻¹ * (l - A 1 1)) := by ring
      · simp only [e, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.mk_one]
        ring

private lemma exists_schur_upper (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ) (c : ℝ),
      IsUnitary2 U ∧ 0 ≤ c ∧
      U.conjTranspose * A * U = Matrix.of ![![l₁, (c : ℂ)], ![0, l₂]] := by
  obtain ⟨l₁, e, he, heig⟩ := exists_unit_eigenvector A
  set U₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![e 0, -(star (e 1)) * 1], ![e 1, star (e 0) * 1]]
  set w : ℂ := (U₀.conjTranspose * A * U₀) 0 1
  set ζ : ℂ := if w = 0 then 1 else star w / (‖w‖ : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    by_cases hw : w = 0
    · simp [ζ, hw]
    · simp only [ζ, hw, ite_false, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self (norm_ne_zero_iff.mpr hw)
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![e 0, -(star (e 1)) * ζ], ![e 1, star (e 0) * ζ]]
  have hU : IsUnitary2 U := unitary_from_unit_vec he ζ hζ
  have he0 : A 0 0 * e 0 + A 0 1 * e 1 = l₁ * e 0 := by
    have := congr_fun heig 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have he1 : A 1 0 * e 0 + A 1 1 * e 1 = l₁ * e 1 := by
    have := congr_fun heig 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hec : star (e 0) * e 0 + star (e 1) * e 1 = 1 := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
    exact_mod_cast he
  refine ⟨U, l₁, (U.conjTranspose * A * U) 1 1, ‖w‖, hU, norm_nonneg w, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Fin.isValue, Fin.zero_eta]
    calc (star (e 0) * A 0 0 + star (e 1) * A 1 0) * e 0 +
          (star (e 0) * A 0 1 + star (e 1) * A 1 1) * e 1
        = star (e 0) * (A 0 0 * e 0 + A 0 1 * e 1) +
          star (e 1) * (A 1 0 * e 0 + A 1 1 * e 1) := by ring
      _ = l₁ * (star (e 0) * e 0 + star (e 1) * e 1) := by rw [he0, he1]; ring
      _ = l₁ := by rw [hec, mul_one]
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one]
    have h01 : (U.conjTranspose * A * U) 0 1 = w * ζ := by
      simp only [U, w, U₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue]
      ring
    rw [h01]
    by_cases hw : w = 0
    · simp [ζ, hw]
    · simp only [ζ, hw, ite_false]
      have hwnz : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      calc w * (star w / (‖w‖ : ℂ))
          = (star w * w) / (‖w‖ : ℂ) := by ring
        _ = ((‖w‖ ^ 2 : ℝ) : ℂ) / (‖w‖ : ℂ) := by rw [star_mul_self_eq_norm_sq]
        _ = (‖w‖ : ℂ) := by
          push_cast
          field_simp [hwnz]
  · simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      star_mul, star_neg, star_star, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    calc _ = star ζ * (-(e 1) * (A 0 0 * e 0 + A 0 1 * e 1) +
          e 0 * (A 1 0 * e 0 + A 1 1 * e 1)) := by ring
      _ = star ζ * (-(e 1) * (l₁ * e 0) + e 0 * (l₁ * e 1)) := by rw [he0, he1]
      _ = 0 := by ring
  · rfl

private lemma aeval_diag (l₁ l₂ : ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.of ![![l₁, (0 : ℂ)], ![0, l₂]]) p =
      Matrix.of ![![p.eval l₁, 0], ![0, p.eval l₂]] := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l₁, (0 : ℂ)], ![0, l₂]]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, eval_add, eval_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | monomial n c =>
    rw [aeval_monomial, eval_monomial]
    have hpow : D ^ n = Matrix.of ![![l₁ ^ n, 0], ![0, l₂ ^ n]] := by
      induction n with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      | succ k hk =>
        rw [pow_succ, hk]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [hpow, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma crouzeix_diag (l₁ l₂ : ℂ) (p : Polynomial ℂ) (M : ℝ)
    (hM : ∀ z ∈ numRange (Matrix.of ![![l₁, (0 : ℂ)], ![0, l₂]]), ‖p.eval z‖ ≤ M)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![l₁, (0 : ℂ)], ![0, l₂]]) p) *ᵥ v) ≤
      2 * M * norm2 v := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l₁, (0 : ℂ)], ![0, l₂]]
  have h1 : l₁ ∈ numRange D := by
    refine ⟨![1, 0], by simp [norm2], ?_⟩
    simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : l₂ ∈ numRange D := by
    refine ⟨![0, 1], by simp [norm2], ?_⟩
    simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hle1 : ‖p.eval l₁‖ ≤ M := hM l₁ h1
  have hle2 : ‖p.eval l₂‖ ≤ M := hM l₂ h2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hle1
  rw [aeval_diag]
  have hsq : norm2 ((Matrix.of ![![p.eval l₁, 0], ![0, p.eval l₂]]) *ᵥ v) ^ 2 ≤
      (2 * M * norm2 v) ^ 2 := by
    rw [norm2_fin2_sq, mul_pow, mul_pow, norm2_fin2_sq]
    have hm0 : ((Matrix.of ![![p.eval l₁, 0], ![0, p.eval l₂]]) *ᵥ v) 0 =
        p.eval l₁ * v 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hm1 : ((Matrix.of ![![p.eval l₁, 0], ![0, p.eval l₂]]) *ᵥ v) 1 =
        p.eval l₂ * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm0, hm1, norm_mul, norm_mul, mul_pow, mul_pow]
    have h1' : ‖p.eval l₁‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
    have h2' : ‖p.eval l₂‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle2 2
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have hL := norm2_nonneg ((Matrix.of ![![p.eval l₁, 0], ![0, p.eval l₂]]) *ᵥ v)
  have hR : 0 ≤ 2 * M * norm2 v := by
    have := norm2_nonneg v
    nlinarith
  nlinarith

private lemma aeval_jordan (l : ℂ) (c : ℝ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.of ![![l, (c : ℂ)], ![0, l]]) p =
      Matrix.of ![![p.eval l, (c : ℂ) * p.derivative.eval l], ![0, p.eval l]] := by
  set J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l, (c : ℂ)], ![0, l]]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, eval_add, derivative_add, eval_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]
  | monomial n a =>
    rw [aeval_monomial, eval_monomial, derivative_monomial, eval_monomial]
    have hpow : J ^ n =
        Matrix.of ![![l ^ n, (c : ℂ) * ((n : ℂ) * l ^ (n - 1))], ![0, l ^ n]] := by
      induction n with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      | succ k hk =>
        rw [pow_succ, hk]
        ext i j
        fin_cases i <;> fin_cases j
        · simp [J, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        · simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring
        · simp [J, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [J, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [hpow, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

private lemma sphere_subset_numRange_jordan (l : ℂ) {c : ℝ} (hc : 0 < c) :
    ∀ z : ℂ, ‖z - l‖ = c / 2 → z ∈ numRange (Matrix.of ![![l, (c : ℂ)], ![0, l]]) := by
  intro z hz
  set J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l, (c : ℂ)], ![0, l]]
  set u : ℂ := ((2 / c : ℝ) : ℂ) * (z - l)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / c), hz]
    field_simp
  set s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x : Fin 2 → ℂ := ![(s : ℂ)⁻¹, (s : ℂ)⁻¹ * u]
  refine ⟨x, ?_, ?_⟩
  · apply norm2_fin2_eq_one
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos), hu, mul_one]
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    field_simp
    linarith
  · symm
    simp only [J, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    have hsc : (starRingEnd ℂ) (s : ℂ)⁻¹ = (s : ℂ)⁻¹ := by simp
    have hsuc : (starRingEnd ℂ) ((s : ℂ)⁻¹ * u) = (s : ℂ)⁻¹ * (starRingEnd ℂ) u := by simp
    rw [hsc, hsuc]
    have hu1 : star u * u = 1 := by
      rw [star_mul_self_eq_norm_sq, hu]
      simp
    have hu1' : (starRingEnd ℂ) u * u = 1 := by
      simpa [Complex.star_def] using hu1
    have hs_c : ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have h1 : (s : ℂ) ^ 2 = 2 := by exact_mod_cast hs_sq
      have h2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [h2]
      exact h1.symm
    have hcu : (c : ℂ) * u = 2 * (z - l) := by
      simp only [u]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      push_cast
      field_simp [hc0]
    calc _ = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * (l + (c : ℂ) * u + l * ((starRingEnd ℂ) u * u)) := by ring
      _ = (2 : ℂ)⁻¹ * (l + 2 * (z - l) + l * 1) := by rw [hs_c, hcu, hu1']
      _ = z := by ring

private lemma crouzeix_jordan_unit (l : ℂ) {c : ℝ} (hc : 0 < c)
    (p : Polynomial ℂ) {r₀ : ℝ} (hr₀ : r₀ < 1)
    (hM : ∀ z ∈ numRange (Matrix.of ![![l, (c : ℂ)], ![0, l]]), ‖p.eval z‖ ≤ r₀)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![l, (c : ℂ)], ![0, l]]) p) *ᵥ v) ≤ 2 * norm2 v := by
  set J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l, (c : ℂ)], ![0, l]]
  have hl_mem : l ∈ numRange J := by
    refine ⟨![1, 0], by simp [norm2], ?_⟩
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hl_le : ‖p.eval l‖ ≤ r₀ := hM l hl_mem
  have hl_lt : ‖p.eval l‖ < 1 := lt_of_le_of_lt hl_le hr₀
  have hfr_ball : ∀ w ∈ frontier (Metric.ball l (c / 2)), ‖w - l‖ = c / 2 := by
    intro w hw
    rw [Metric.isOpen_ball.frontier_eq] at hw
    have hcl : w ∈ Metric.closedBall l (c / 2) :=
      (Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall) hw.1
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    have hnb : ¬‖w - l‖ < c / 2 := by
      intro hlt
      exact hw.2 (by rwa [Metric.mem_ball, dist_eq_norm])
    exact le_antisymm hcl (not_lt.mp hnb)
  have hcl_le : ∀ z ∈ closure (Metric.ball l (c / 2)), ‖p.eval z‖ ≤ r₀ := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      p.differentiable.differentiableOn.diffContOnCl ?_ hz
    intro w hw
    exact hM w (sphere_subset_numRange_jordan l hc w (hfr_ball w hw))
  have hroot : (p - Polynomial.C (p.eval l)).IsRoot l := by
    simp [Polynomial.IsRoot]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_eval : ∀ z : ℂ, p.eval z - p.eval l = (z - l) * q.eval z := by
    intro z
    have h := congr_arg (Polynomial.eval z) hq
    simpa [eval_sub, eval_mul, eval_X, eval_C] using h
  have hq_deriv : q.eval l = p.derivative.eval l := by
    have h1 := congr_arg Polynomial.derivative hq
    simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
      one_mul] at h1
    have h2 := congr_arg (Polynomial.eval l) h1
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h2
    exact h2.symm
  set f : ℂ → ℂ := fun z => q.eval z / (1 - star (p.eval l) * p.eval z)
  have hf_diff : DifferentiableOn ℂ f (closure (Metric.ball l (c / 2))) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w => q.eval w) z := q.differentiable z
    have h2 : DifferentiableAt ℂ (fun w => 1 - star (p.eval l) * p.eval w) z :=
      (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul (p.differentiable z))
    have hnz : 1 - star (p.eval l) * p.eval z ≠ 0 :=
      mobius_denom_ne_zero (lt_of_le_of_lt (hcl_le z hz) hr₀) hl_lt
    exact (h1.div h2 hnz).differentiableWithinAt
  have hf_le : ‖f l‖ ≤ 2 / c := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hf_diff.diffContOnCl ?_ (subset_closure (Metric.mem_ball_self (by positivity)))
    intro w hw
    have hws : ‖w - l‖ = c / 2 := hfr_ball w hw
    have hw_nz : w - l ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hws
      linarith
    have hfw : f w = ((p.eval w - p.eval l) / (1 - star (p.eval l) * p.eval w)) / (w - l) := by
      simp only [f]
      rw [hq_eval w]
      field_simp [hw_nz]
    rw [hfw, norm_div, hws]
    have hpw_lt : ‖p.eval w‖ < 1 :=
      lt_of_le_of_lt (hM w (sphere_subset_numRange_jordan l hc w hws)) hr₀
    have hmob : ‖(p.eval w - p.eval l) / (1 - star (p.eval l) * p.eval w)‖ ≤ 1 :=
      le_of_lt (mobius_norm_lt_one hpw_lt hl_lt)
    calc ‖(p.eval w - p.eval l) / (1 - star (p.eval l) * p.eval w)‖ / (c / 2)
        ≤ 1 / (c / 2) := by gcongr
      _ = 2 / c := by field_simp
  have hfl : ‖f l‖ = ‖p.derivative.eval l‖ / (1 - ‖p.eval l‖ ^ 2) := by
    simp only [f, hq_deriv, norm_div, star_mul_self_eq_norm_sq]
    have hre : (1 : ℂ) - ((‖p.eval l‖ ^ 2 : ℝ) : ℂ) = (((1 - ‖p.eval l‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hre, Complex.norm_real, Real.norm_of_nonneg]
    have h0 := norm_nonneg (p.eval l)
    nlinarith
  rw [hfl] at hf_le
  have hden_pos : 0 < 1 - ‖p.eval l‖ ^ 2 := by
    have h0 := norm_nonneg (p.eval l)
    nlinarith
  have hcderiv : c * ‖p.derivative.eval l‖ ≤ 2 * (1 - ‖p.eval l‖ ^ 2) := by
    have h1 : ‖p.derivative.eval l‖ ≤ (2 / c) * (1 - ‖p.eval l‖ ^ 2) :=
      (div_le_iff₀ hden_pos).mp hf_le
    have h2 : c * ‖p.derivative.eval l‖ ≤ c * ((2 / c) * (1 - ‖p.eval l‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
    have h3 : c * ((2 / c) * (1 - ‖p.eval l‖ ^ 2)) = 2 * (1 - ‖p.eval l‖ ^ 2) := by
      field_simp [ne_of_gt hc]
    linarith
  rw [aeval_jordan]
  apply upper_tri_norm_bound
  · linarith
  · linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc)]
    have h0 : 0 ≤ c * ‖p.derivative.eval l‖ := by positivity
    have h1 : 0 ≤ ‖p.eval l‖ := norm_nonneg _
    have h2 : c * ‖p.derivative.eval l‖ ≤ (4 - ‖p.eval l‖ ^ 2) / 2 := by nlinarith
    have h3 : (c * ‖p.derivative.eval l‖) ^ 2 ≤ ((4 - ‖p.eval l‖ ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ h0 h2 2
    nlinarith

private lemma crouzeix_jordan (l : ℂ) {c : ℝ} (hc : 0 < c)
    (p : Polynomial ℂ) (M : ℝ)
    (hM : ∀ z ∈ numRange (Matrix.of ![![l, (c : ℂ)], ![0, l]]), ‖p.eval z‖ ≤ M)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![l, (c : ℂ)], ![0, l]]) p) *ᵥ v) ≤
      2 * M * norm2 v := by
  set J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l, (c : ℂ)], ![0, l]]
  have hl_mem : l ∈ numRange J := by
    refine ⟨![1, 0], by simp [norm2], ?_⟩
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM l hl_mem)
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ : ℝ := ε / (2 * norm2 v + 1)
  have hδ : 0 < δ := by
    have := norm2_nonneg v
    positivity
  set M' : ℝ := M + δ
  have hM' : 0 < M' := by linarith
  set p₁ : Polynomial ℂ := Polynomial.C ((M' : ℂ)⁻¹) * p
  have hp₁ : ∀ z ∈ numRange J, ‖p₁.eval z‖ ≤ M / M' := by
    intro z hz
    simp only [p₁, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hM')]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM z hz) (le_of_lt hM')
  have hr₀ : M / M' < 1 := (div_lt_one hM').mpr (by linarith)
  have hbound := crouzeix_jordan_unit l hc p₁ hr₀ hp₁ v
  have haeval : Polynomial.aeval J p₁ = (M' : ℂ)⁻¹ • Polynomial.aeval J p := by
    simp [p₁, Algebra.algebraMap_eq_smul_one]
  rw [haeval, Matrix.smul_mulVec] at hbound
  have hnorm_smul : norm2 ((M' : ℂ)⁻¹ • (Polynomial.aeval J p *ᵥ v)) =
      M'⁻¹ * norm2 (Polynomial.aeval J p *ᵥ v) := by
    unfold norm2
    have hsum : ∑ i : Fin 2, ‖((M' : ℂ)⁻¹ • (Polynomial.aeval J p *ᵥ v)) i‖ ^ 2 =
        M'⁻¹ ^ 2 * ∑ i : Fin 2, ‖(Polynomial.aeval J p *ᵥ v) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hM'), mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hnorm_smul] at hbound
  have hscaled : norm2 (Polynomial.aeval J p *ᵥ v) ≤ 2 * M' * norm2 v := by
    have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hM')
    have hL : M' * (M'⁻¹ * norm2 (Polynomial.aeval J p *ᵥ v)) =
        norm2 (Polynomial.aeval J p *ᵥ v) := by
      field_simp [ne_of_gt hM']
    linarith
  have hε_bound : 2 * δ * norm2 v ≤ ε := by
    have hv0 := norm2_nonneg v
    have hpos : 0 < 2 * norm2 v + 1 := by linarith
    have h1 : 2 * δ * norm2 v = ε * (2 * norm2 v / (2 * norm2 v + 1)) := by
      simp only [δ]; ring
    rw [h1]
    have h2 : 2 * norm2 v / (2 * norm2 v + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    nlinarith
  calc norm2 (Polynomial.aeval J p *ᵥ v)
      ≤ 2 * (M + δ) * norm2 v := hscaled
    _ = 2 * M * norm2 v + 2 * δ * norm2 v := by ring
    _ ≤ 2 * M * norm2 v + ε := by linarith

private lemma aeval_canonical (b : ℝ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]) p =
      Matrix.of ![![p.eval 1, (b : ℂ) * (p.eval 1 - p.eval (-1))], ![0, p.eval (-1)]] := by
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, eval_add, eval_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  | monomial n a =>
    rw [aeval_monomial, eval_monomial, eval_monomial]
    have hpow : A₀ ^ n =
        Matrix.of ![![1, (b : ℂ) * (1 - (-1 : ℂ) ^ n)], ![0, (-1 : ℂ) ^ n]] := by
      induction n with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      | succ k hk =>
        rw [pow_succ, hk]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [A₀, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, pow_succ]
        · ring
        · ring
        · ring
        · ring
    rw [hpow, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

private lemma joukowsky_circle_subset_numRange {b : ℝ} (hb : 0 < b) :
    let ρ : ℝ := Real.sqrt (1 + b ^ 2) + b
    ∀ w : ℂ, ‖w‖ = ρ →
      (w + w⁻¹) / 2 ∈ numRange (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]) := by
  intro ρ w hw
  set a : ℝ := Real.sqrt (1 + b ^ 2)
  have ha_sq : a ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_gt1 : 1 < a := by
    have h1 : (1 : ℝ) < 1 + b ^ 2 := by nlinarith
    have h0 : 0 ≤ a := Real.sqrt_nonneg _
    nlinarith
  have hρ_pos : 0 < ρ := by linarith
  have hρ_inv : ρ⁻¹ = a - b := by
    have hprod : ρ * (a - b) = 1 := by
      have : ρ = a + b := rfl
      rw [this]
      nlinarith
    exact inv_eq_of_mul_eq_one_right hprod
  set u : ℂ := w / (ρ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
      div_self (ne_of_gt hρ_pos)]
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hu_norm] at this
    nlinarith
  have hw_eq : w = (ρ : ℂ) * u := by
    simp only [u]
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
    field_simp [hρc]
  have hwinv_eq : w⁻¹ = ((ρ⁻¹ : ℝ) : ℂ) * star u := by
    have hu_inv : u⁻¹ = star u := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_comm, star_mul_self_eq_norm_sq, hu_norm]
      simp
    rw [hw_eq, mul_inv, hu_inv]
    simp
  have hjouk : (w + w⁻¹) / 2 = ⟨a * u.re, b * u.im⟩ := by
    rw [hwinv_eq, hw_eq]
    apply Complex.ext
    · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
      have hsum : ρ + ρ⁻¹ = 2 * a := by
        have : ρ = a + b := rfl
        linarith
      calc (ρ * u.re + ρ⁻¹ * u.re) / 2 = (ρ + ρ⁻¹) / 2 * u.re := by ring
        _ = a * u.re := by rw [hsum]; ring
    · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, add_zero]
      have hdiff : ρ - ρ⁻¹ = 2 * b := by
        have : ρ = a + b := rfl
        linarith
      calc (ρ * u.im + ρ⁻¹ * -u.im) / 2 = (ρ - ρ⁻¹) / 2 * u.im := by ring
        _ = b * u.im := by rw [hdiff]; ring
  set t : ℝ := u.re / a
  have ht_pos : 0 < (1 + t) / 2 := by
    have hure : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have h1 : -1 ≤ u.re := by nlinarith
    have h2 : -a < u.re := by linarith
    have h3 : -1 < t := by
      simp only [t]
      rw [lt_div_iff₀ (by linarith : 0 < a)]
      linarith
    linarith
  set r₀ : ℝ := Real.sqrt ((1 + t) / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr ht_pos
  have hr₀_sq : r₀ ^ 2 = (1 + t) / 2 := Real.sq_sqrt (le_of_lt ht_pos)
  set y : ℂ := ⟨(b / a) * u.re, u.im⟩
  have hy_sq : ‖y‖ ^ 2 = 1 - t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [y, t]
    have ha0 : a ≠ 0 := by linarith
    field_simp
    nlinarith [ha_sq, hu_sq]
  set x : Fin 2 → ℂ := ![(r₀ : ℂ), y / ((2 * r₀ : ℝ) : ℂ)]
  refine ⟨x, ?_, ?_⟩
  · apply norm2_fin2_eq_one
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₀_pos),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * r₀), div_pow, hy_sq]
    have hr0 : r₀ ≠ 0 := ne_of_gt hr₀_pos
    field_simp
    nlinarith
  · rw [hjouk]
    simp only [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_div₀]
    have h1 : ((starRingEnd ℂ) y / ((2 * r₀ : ℝ) : ℂ)) * (y / ((2 * r₀ : ℝ) : ℂ)) =
        (((1 - t) / 2 : ℝ) : ℂ) := by
      have hys : (starRingEnd ℂ) y * y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.star_def] using star_mul_self_eq_norm_sq y
      calc ((starRingEnd ℂ) y / ((2 * r₀ : ℝ) : ℂ)) * (y / ((2 * r₀ : ℝ) : ℂ))
          = ((starRingEnd ℂ) y * y) / (((2 * r₀ : ℝ) : ℂ) ^ 2) := by ring
        _ = ((1 - t ^ 2 : ℝ) : ℂ) / (((4 * r₀ ^ 2 : ℝ)) : ℂ) := by
            rw [hys, hy_sq]
            push_cast
            ring
        _ = (((1 - t) / 2 : ℝ) : ℂ) := by
            have hr0 : r₀ ≠ 0 := ne_of_gt hr₀_pos
            have hreal : (1 - t ^ 2) / (4 * r₀ ^ 2) = (1 - t) / 2 := by
              field_simp
              nlinarith
            exact_mod_cast hreal
    have h2 : (r₀ : ℂ) * ((2 * b : ℂ) * (y / ((2 * r₀ : ℝ) : ℂ))) = (b : ℂ) * y := by
      have hr0c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr₀_pos)
      push_cast
      field_simp [hr0c]
    have h3 : (r₀ : ℂ) * (1 * (r₀ : ℂ) + (2 * b : ℂ) * (y / ((2 * r₀ : ℝ) : ℂ))) +
        (starRingEnd ℂ) y / ((2 * r₀ : ℝ) : ℂ) *
          (0 * (r₀ : ℂ) + -1 * (y / ((2 * r₀ : ℝ) : ℂ))) =
        ((r₀ ^ 2 : ℝ) : ℂ) + (b : ℂ) * y - (((1 - t) / 2 : ℝ) : ℂ) := by
      have hr2 : (r₀ : ℂ) * (r₀ : ℂ) = ((r₀ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      calc (r₀ : ℂ) * (1 * (r₀ : ℂ) + (2 * b : ℂ) * (y / ((2 * r₀ : ℝ) : ℂ))) +
            (starRingEnd ℂ) y / ((2 * r₀ : ℝ) : ℂ) *
              (0 * (r₀ : ℂ) + -1 * (y / ((2 * r₀ : ℝ) : ℂ)))
          = (r₀ : ℂ) * (r₀ : ℂ) + (r₀ : ℂ) * ((2 * b : ℂ) * (y / ((2 * r₀ : ℝ) : ℂ))) -
            ((starRingEnd ℂ) y / ((2 * r₀ : ℝ) : ℂ)) * (y / ((2 * r₀ : ℝ) : ℂ)) := by ring
        _ = ((r₀ ^ 2 : ℝ) : ℂ) + (b : ℂ) * y - (((1 - t) / 2 : ℝ) : ℂ) := by rw [hr2, h2, h1]
    rw [h3]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, y, t]
      have ha0 : a ≠ 0 := by linarith
      have hreal : r₀ ^ 2 + b * (b / a * u.re) - (1 - u.re / a) / 2 = a * u.re := by
        rw [show r₀ ^ 2 = (1 + u.re / a) / 2 from hr₀_sq]
        calc (1 + u.re / a) / 2 + b * (b / a * u.re) - (1 - u.re / a) / 2
            = u.re * (1 + b ^ 2) / a := by field_simp [ha0]; ring
          _ = u.re * a ^ 2 / a := by rw [← ha_sq]
          _ = a * u.re := by field_simp [ha0]
      exact hreal.symm
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, sub_zero, y]
      ring

private lemma piece_b_poly1 {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4) :
    (1 + 4 * y) * (1 + y ^ 2) ^ 4 ≤ (1 + 3 * y ^ 3) * (1 + y) ^ 4 := by
  set u : ℝ := 4 * y
  set v : ℝ := 1 - 4 * y
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid : 16384 * ((1 + 3 * y ^ 3) * (1 + y) ^ 4 - (1 + 4 * y) * (1 + y ^ 2) ^ 4) =
      y ^ 2 * (32768 * v ^ 7 + 192512 * u * v ^ 6 + 474112 * u ^ 2 * v ^ 5 +
        628224 * u ^ 3 * v ^ 4 + 475648 * u ^ 4 * v ^ 3 + 198960 * u ^ 5 * v ^ 2 +
        39004 * u ^ 6 * v + 1832 * u ^ 7) := by
    simp only [u, v]
    ring
  have hpos : 0 ≤ y ^ 2 * (32768 * v ^ 7 + 192512 * u * v ^ 6 + 474112 * u ^ 2 * v ^ 5 +
      628224 * u ^ 3 * v ^ 4 + 475648 * u ^ 4 * v ^ 3 + 198960 * u ^ 5 * v ^ 2 +
      39004 * u ^ 6 * v + 1832 * u ^ 7) := by positivity
  linarith

private lemma piece_b_poly2 {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 1 / 4) :
    (1 + 3 * y ^ 3) * (1 + y ^ 4) ^ 4 ≤ (1 - y ^ 6) * (1 + y ^ 3) ^ 4 := by
  set w : ℝ := y ^ 3
  have hw0 : 0 ≤ w := by positivity
  have hw64 : w ≤ 1 / 64 := by
    have h2 : y ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hy0 hy4 3
    linarith
  have hy4_le : 1 + y ^ 4 ≤ 1 + w / 4 := by
    have : y ^ 4 = y * w := by simp only [w]; ring
    nlinarith
  have hstep1 : (1 + y ^ 4) ^ 4 ≤ (1 + w / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hy4_le 4
  have hstep2 : (1 + 3 * w) * (1 + w / 4) ^ 4 ≤ (1 - w ^ 2) * (1 + w) ^ 4 := by
    have hid : 256 * ((1 - w ^ 2) * (1 + w) ^ 4 - (1 + 3 * w) * (1 + w / 4) ^ 4) =
        w ^ 2 * (416 - 304 * w - 1329 * w ^ 2 - 1027 * w ^ 3 - 256 * w ^ 4) := by ring
    have hw2 : w ^ 2 ≤ w := by nlinarith
    have hw3 : w ^ 3 ≤ w := by nlinarith
    have hw4 : w ^ 4 ≤ w := by nlinarith
    have hlin : 0 ≤ 416 - 304 * w - 1329 * w ^ 2 - 1027 * w ^ 3 - 256 * w ^ 4 := by nlinarith
    have hprod : 0 ≤ w ^ 2 * (416 - 304 * w - 1329 * w ^ 2 - 1027 * w ^ 3 - 256 * w ^ 4) :=
      mul_nonneg (sq_nonneg w) hlin
    linarith
  have hwsq : w ^ 2 = y ^ 6 := by simp only [w]; ring
  rw [← hwsq]
  nlinarith [show 0 ≤ 1 + 3 * w by positivity]

private lemma piece_b_blaschke_bound {ρ : ℝ} (hρ : 2 < ρ) :
    (4 / ρ) * ((1 + ρ⁻¹ ^ 4) / (1 + ρ⁻¹ ^ 2)) ^ 4 *
      ((1 + ρ⁻¹ ^ 8) / (1 + ρ⁻¹ ^ 6)) ^ 4 *
      ((1 + ρ⁻¹ ^ 12) / (1 + ρ⁻¹ ^ 10)) ^ 4 / (1 - ρ⁻¹ ^ 13) ^ 2 ≤
    4 * ρ / (ρ ^ 2 + 4) := by
  set t : ℝ := ρ⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by linarith)
  have ht2 : t < 1 / 2 := (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  set y : ℝ := t ^ 2
  have hy0 : 0 ≤ y := sq_nonneg t
  have hy4 : y ≤ 1 / 4 := by nlinarith
  have h13 : 1 - y ^ 6 ≤ (1 - t ^ 13) ^ 2 := by
    have ht13 : 2 * t ^ 13 ≤ y ^ 6 := by
      have : t ^ 13 = t * y ^ 6 := by simp only [y]; ring
      rw [this]
      have hy6 : 0 ≤ y ^ 6 := by positivity
      nlinarith
    nlinarith [sq_nonneg (t ^ 13)]
  have h13_pos : 0 < 1 - t ^ 13 := by
    have : t ^ 13 < 1 := pow_lt_one₀ (le_of_lt ht0) (by linarith) (by norm_num)
    linarith
  have h10_12 : ((1 + t ^ 12) / (1 + t ^ 10)) ^ 4 ≤ 1 := by
    have hle : 1 + t ^ 12 ≤ 1 + t ^ 10 := by
      have : t ^ 12 = t ^ 2 * t ^ 10 := by ring
      have ht10 : 0 ≤ t ^ 10 := by positivity
      nlinarith
    have hdiv : (1 + t ^ 12) / (1 + t ^ 10) ≤ 1 := (div_le_one (by positivity)).mpr hle
    exact pow_le_one₀ (by positivity) hdiv
  have hprod12 : (1 + 4 * y) * (1 + y ^ 2) ^ 4 * (1 + y ^ 4) ^ 4 ≤
      (1 - y ^ 6) * (1 + y) ^ 4 * (1 + y ^ 3) ^ 4 := by
    have hp1 := piece_b_poly1 hy0 hy4
    have hp2 := piece_b_poly2 hy0 hy4
    have hpos1 : 0 ≤ 1 + 3 * y ^ 3 := by positivity
    have hpos2 : 0 ≤ (1 + y ^ 4) ^ 4 := by positivity
    have hpos3 : 0 ≤ (1 + y) ^ 4 := by positivity
    calc (1 + 4 * y) * (1 + y ^ 2) ^ 4 * (1 + y ^ 4) ^ 4
        ≤ (1 + 3 * y ^ 3) * (1 + y) ^ 4 * (1 + y ^ 4) ^ 4 := by gcongr
      _ = (1 + y) ^ 4 * ((1 + 3 * y ^ 3) * (1 + y ^ 4) ^ 4) := by ring
      _ ≤ (1 + y) ^ 4 * ((1 - y ^ 6) * (1 + y ^ 3) ^ 4) := by gcongr
      _ = (1 - y ^ 6) * (1 + y) ^ 4 * (1 + y ^ 3) ^ 4 := by ring
  have hmain : (1 + 4 * y) * (1 + y ^ 2) ^ 4 * (1 + y ^ 4) ^ 4 ≤
      (1 - t ^ 13) ^ 2 * (1 + y) ^ 4 * (1 + y ^ 3) ^ 4 := by
    have hpos : 0 ≤ (1 + y) ^ 4 * (1 + y ^ 3) ^ 4 := by positivity
    nlinarith
  have hfrac : ((1 + y ^ 2) / (1 + y)) ^ 4 * ((1 + y ^ 4) / (1 + y ^ 3)) ^ 4 /
      (1 - t ^ 13) ^ 2 ≤ 1 / (1 + 4 * y) := by
    rw [div_pow, div_pow, div_mul_div_comm, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h4t : 4 * t / (1 + 4 * y) = 4 * ρ / (ρ ^ 2 + 4) := by
    have hρ0 : ρ ≠ 0 := by linarith
    simp only [y, t]
    field_simp [hρ0]
  have hy2 : t ^ 4 = y ^ 2 := by simp only [y]; ring
  have hy3 : t ^ 6 = y ^ 3 := by simp only [y]; ring
  have hy4' : t ^ 8 = y ^ 4 := by simp only [y]; ring
  calc (4 / ρ) * ((1 + t ^ 4) / (1 + t ^ 2)) ^ 4 *
        ((1 + t ^ 8) / (1 + t ^ 6)) ^ 4 *
        ((1 + t ^ 12) / (1 + t ^ 10)) ^ 4 / (1 - t ^ 13) ^ 2
      ≤ (4 / ρ) * ((1 + t ^ 4) / (1 + t ^ 2)) ^ 4 *
        ((1 + t ^ 8) / (1 + t ^ 6)) ^ 4 * 1 / (1 - t ^ 13) ^ 2 := by
          gcongr
    _ = (4 * t) * (((1 + y ^ 2) / (1 + y)) ^ 4 * ((1 + y ^ 4) / (1 + y ^ 3)) ^ 4 /
        (1 - t ^ 13) ^ 2) := by
          rw [hy2, hy3, hy4']
          simp only [t, y, div_eq_mul_inv]
          ring
    _ ≤ (4 * t) * (1 / (1 + 4 * y)) := by gcongr
    _ = 4 * ρ / (ρ ^ 2 + 4) := by rw [← h4t]; ring

private lemma piece_a_pick_to_crouzeix {ρ a c d : ℝ} (hρ : 2 < ρ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hd1 : d ≤ (a + c) ^ 2)
    (hd2 : (ρ ^ 2 - 4) ^ 2 * d ≤ 16 * ρ ^ 2 * (1 - a ^ 2) * (1 - c ^ 2)) :
    ((ρ - ρ⁻¹) / 2) ^ 2 * d ≤ (4 - a ^ 2) * (4 - c ^ 2) / 4 := by
  set R : ℝ := ρ ^ 2
  have hR : 4 < R := by nlinarith
  have hb_sq : ((ρ - ρ⁻¹) / 2) ^ 2 = (R - 1) ^ 2 / (4 * R) := by
    have hρ0 : ρ ≠ 0 := by linarith
    simp only [R]
    field_simp [hρ0]
    ring
  rw [hb_sq]
  suffices hgoal : (R - 1) ^ 2 * d ≤ R * (4 - a ^ 2) * (4 - c ^ 2) by
    have h4R : 0 < 4 * R := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h4R (by norm_num : (0 : ℝ) < 4)]
    linarith
  set s : ℝ := a + c
  set p : ℝ := a * c
  have hp0 : 0 ≤ p := mul_nonneg ha0 hc0
  have hp1 : p ≤ 1 := by nlinarith
  have h1_id : (1 - a ^ 2) * (1 - c ^ 2) = 1 - s ^ 2 + 2 * p + p ^ 2 := by
    simp only [s, p]; ring
  have h4_id : (4 - a ^ 2) * (4 - c ^ 2) = 16 - 4 * s ^ 2 + 8 * p + p ^ 2 := by
    simp only [s, p]; ring
  by_contra hlt
  push Not at hlt
  have hfail1 : R * ((4 - a ^ 2) * (4 - c ^ 2)) < (R - 1) ^ 2 * s ^ 2 := by
    have h1 : (R - 1) ^ 2 * d ≤ (R - 1) ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_left hd1 (sq_nonneg _)
    linarith [mul_assoc R (4 - a ^ 2) (4 - c ^ 2)]
  have hfail2 : (R - 4) ^ 2 * ((4 - a ^ 2) * (4 - c ^ 2)) <
      16 * (R - 1) ^ 2 * ((1 - a ^ 2) * (1 - c ^ 2)) := by
    have hmul1 : (R - 4) ^ 2 * (R * (4 - a ^ 2) * (4 - c ^ 2)) <
        (R - 4) ^ 2 * ((R - 1) ^ 2 * d) :=
      mul_lt_mul_of_pos_left hlt (by nlinarith)
    have hmul2 : (R - 1) ^ 2 * ((R - 4) ^ 2 * d) ≤
        (R - 1) ^ 2 * (16 * R * (1 - a ^ 2) * (1 - c ^ 2)) :=
      mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
    have hR0 : 0 < R := by linarith
    nlinarith
  rw [h4_id] at hfail1 hfail2
  rw [h1_id] at hfail2
  have hf1' : R * (4 + p) ^ 2 < (R + 1) ^ 2 * s ^ 2 := by nlinarith
  have hf2' : 12 * (R ^ 2 - 4) * s ^ 2 <
      16 * (R - 1) ^ 2 * (1 + p) ^ 2 - (R - 4) ^ 2 * (4 + p) ^ 2 := by nlinarith
  by_cases hRp : R * p ≤ 4
  · have hcomb : 12 * (R ^ 2 - 4) * (R * (4 + p) ^ 2) <
        (R + 1) ^ 2 * (16 * (R - 1) ^ 2 * (1 + p) ^ 2 - (R - 4) ^ 2 * (4 + p) ^ 2) := by
      have hpos1 : 0 < 12 * (R ^ 2 - 4) := by nlinarith
      have hpos2 : 0 < (R + 1) ^ 2 := by nlinarith
      have hm1 := mul_lt_mul_of_pos_left hf1' hpos1
      have hm2 := mul_lt_mul_of_pos_left hf2' hpos2
      linarith
    have hsq_lt : ((R + 4) * (R - 1) * (4 + p)) ^ 2 <
        (4 * (R + 1) * (R - 1) * (1 + p)) ^ 2 := by
      have hid : ((R + 4) * (R - 1) * (4 + p)) ^ 2 -
          (4 * (R + 1) * (R - 1) * (1 + p)) ^ 2 =
          12 * (R ^ 2 - 4) * (R * (4 + p) ^ 2) -
          (R + 1) ^ 2 * (16 * (R - 1) ^ 2 * (1 + p) ^ 2 - (R - 4) ^ 2 * (4 + p) ^ 2) := by ring
      linarith
    have hB_pos : 0 < 4 * (R + 1) * (R - 1) * (1 + p) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
    have hlin : (R + 4) * (R - 1) * (4 + p) < 4 * (R + 1) * (R - 1) * (1 + p) :=
      lt_of_pow_lt_pow_left₀ 2 (le_of_lt hB_pos) hsq_lt
    have hdiff : (R + 4) * (R - 1) * (4 + p) - 4 * (R + 1) * (R - 1) * (1 + p) =
        3 * (R - 1) * (4 - R * p) := by ring
    have hdiff_nn : 0 ≤ 3 * (R - 1) * (4 - R * p) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · push Not at hRp
    have hs4p : 4 * p ≤ s ^ 2 := by
      have : s ^ 2 - 4 * p = (a - c) ^ 2 := by simp only [s, p]; ring
      nlinarith [sq_nonneg (a - c)]
    have hge : 16 * (R - 1) ^ 2 * (1 + p) ^ 2 - (R - 4) ^ 2 * (4 + p) ^ 2 ≤
        48 * (R ^ 2 - 4) * p := by
      have hid : 48 * (R ^ 2 - 4) * p -
          (16 * (R - 1) ^ 2 * (1 + p) ^ 2 - (R - 4) ^ 2 * (4 + p) ^ 2) =
          3 * (R * p - 4) * (3 * (R - 4) + (5 * R - 8) * (1 - p)) := by ring
      have hpos : 0 ≤ 3 * (R * p - 4) * (3 * (R - 4) + (5 * R - 8) * (1 - p)) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      linarith
    have hmul : 48 * (R ^ 2 - 4) * p ≤ 12 * (R ^ 2 - 4) * s ^ 2 := by
      have hR2 : 0 ≤ 12 * (R ^ 2 - 4) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hs4p hR2
      linarith
    linarith

private lemma norm_one_add_mul_circle {ρ c : ℝ} {w : ℂ} (hρ : 0 < ρ) (hw : ‖w‖ = ρ) :
    ‖(1 : ℂ) + (c : ℂ) * w‖ = ‖(1 : ℂ) + ((c * ρ ^ 2 : ℝ) : ℂ) * w⁻¹‖ := by
  have hstar_w : star w = ((ρ ^ 2 : ℝ) : ℂ) * w⁻¹ := by
    have hw_nz : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h1 : star w * w = ((ρ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul_self_eq_norm_sq, hw]
    calc star w = (star w * w) * w⁻¹ := by field_simp [hw_nz]
      _ = ((ρ ^ 2 : ℝ) : ℂ) * w⁻¹ := by rw [h1]
  rw [← norm_star, star_add, star_one, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, hstar_w]
  congr 1
  push_cast
  ring

private lemma blaschke_factor_ne_zero {ρ r : ℝ} (hr : 0 < r) (hr1 : r * ρ < 1)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) : (1 : ℂ) + (r : ℂ) * w ≠ 0 := by
  intro h
  have h1 : (r : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖(r : ℂ) * w‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at h2
  nlinarith

private noncomputable def blaschkePair (r : ℝ) (w : ℂ) : ℂ :=
  ((1 : ℂ) + (r : ℂ) * w) * ((1 : ℂ) + (r : ℂ) * w⁻¹)

private noncomputable def blaschkeProd (r₁ r₂ r₃ : ℝ) (w : ℂ) : ℂ :=
  (blaschkePair r₁ w * blaschkePair r₂ w * blaschkePair r₃ w) ^ 2

private lemma differentiableOn_blaschkePair (r : ℝ) {S : Set ℂ} (hS : ∀ w ∈ S, w ≠ 0) :
    DifferentiableOn ℂ (blaschkePair r) S := by
  have h1 : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) + (r : ℂ) * w) S :=
    (differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)
  have h2 : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) + (r : ℂ) * w⁻¹) S :=
    (differentiableOn_const 1).add ((differentiableOn_const _).mul
      (DifferentiableOn.inv differentiableOn_id hS))
  exact h1.mul h2

private lemma differentiableOn_blaschkeProd (r₁ r₂ r₃ : ℝ) {S : Set ℂ} (hS : ∀ w ∈ S, w ≠ 0) :
    DifferentiableOn ℂ (blaschkeProd r₁ r₂ r₃) S :=
  (((differentiableOn_blaschkePair r₁ hS).mul
    (differentiableOn_blaschkePair r₂ hS)).mul
    (differentiableOn_blaschkePair r₃ hS)).pow 2

private lemma blaschkeProd_inv (r₁ r₂ r₃ : ℝ) (w : ℂ) :
    blaschkeProd r₁ r₂ r₃ w⁻¹ = blaschkeProd r₁ r₂ r₃ w := by
  simp only [blaschkeProd, blaschkePair, inv_inv]
  ring

private lemma norm_blaschkeProd (r₁ r₂ r₃ : ℝ) (w : ℂ) :
    ‖blaschkeProd r₁ r₂ r₃ w‖ =
      (‖(1 : ℂ) + (r₁ : ℂ) * w‖ * ‖(1 : ℂ) + (r₁ : ℂ) * w⁻¹‖ *
       ‖(1 : ℂ) + (r₂ : ℂ) * w‖ * ‖(1 : ℂ) + (r₂ : ℂ) * w⁻¹‖ *
       ‖(1 : ℂ) + (r₃ : ℂ) * w‖ * ‖(1 : ℂ) + (r₃ : ℂ) * w⁻¹‖) ^ 2 := by
  simp only [blaschkeProd, blaschkePair, norm_pow, norm_mul]
  ring

private lemma norm_blaschkeProd_one {r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) :
    ‖blaschkeProd r₁ r₂ r₃ 1‖ = (1 + r₁) ^ 4 * (1 + r₂) ^ 4 * (1 + r₃) ^ 4 := by
  rw [norm_blaschkeProd]
  have hr : ∀ r : ℝ, 0 ≤ r → ‖(1 : ℂ) + (r : ℂ) * 1‖ = 1 + r := by
    intro r hr0
    have : (1 : ℂ) + (r : ℂ) * 1 = (((1 + r : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [inv_one, hr r₁ hr₁, hr r₂ hr₂, hr r₃ hr₃]
  ring

private lemma blaschkePair_ne_zero {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr1 : r * ρ < 1)
    {w : ℂ} (hw1 : ρ⁻¹ ≤ ‖w‖) (hw2 : ‖w‖ ≤ ρ) : blaschkePair r w ≠ 0 := by
  have hwi : ‖w⁻¹‖ ≤ ρ := by
    rw [norm_inv]
    exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hρ) hw1) hρ).mpr hw1
  exact mul_ne_zero (blaschke_factor_ne_zero hr hr1 hw2) (blaschke_factor_ne_zero hr hr1 hwi)

private lemma crouzeix_canonical_unit {b : ℝ} (hb : 0 < b)
    (p : Polynomial ℂ) {r₀ : ℝ} (hr₀ : r₀ < 1)
    (hM : ∀ z ∈ numRange (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]), ‖p.eval z‖ ≤ r₀)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]) p) *ᵥ v) ≤
      2 * norm2 v := by
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]
  have h1_mem : (1 : ℂ) ∈ numRange A₀ := by
    refine ⟨![1, 0], by simp [norm2], ?_⟩
    simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1_mem : (-1 : ℂ) ∈ numRange A₀ := by
    refine ⟨![0, 1], by simp [norm2], ?_⟩
    simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set α : ℂ := p.eval 1
  set β : ℂ := p.eval (-1)
  have hα_le : ‖α‖ ≤ r₀ := hM 1 h1_mem
  have hβ_le : ‖β‖ ≤ r₀ := hM (-1) hm1_mem
  have hα_lt : ‖α‖ < 1 := lt_of_le_of_lt hα_le hr₀
  have hβ_lt : ‖β‖ < 1 := lt_of_le_of_lt hβ_le hr₀
  rw [aeval_canonical]
  apply upper_tri_norm_bound
  · linarith
  · linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb), mul_pow]
  set a : ℝ := Real.sqrt (1 + b ^ 2)
  set ρ : ℝ := a + b
  have ha_sq : a ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_gt1 : 1 < a := by
    have h0 : 0 ≤ a := Real.sqrt_nonneg _
    nlinarith
  have hρ_gt1 : 1 < ρ := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hρ_inv : ρ⁻¹ = a - b := inv_eq_of_mul_eq_one_right (by nlinarith)
  have hb_ρ : b = (ρ - ρ⁻¹) / 2 := by linarith
  by_cases hρ2 : ρ ≤ 2
  · have hb34 : b ≤ 3 / 4 := by
      have h1 : 1 / 2 ≤ ρ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hρ_pos]
        linarith
      linarith
    have htri : ‖α - β‖ ≤ 2 := by
      calc ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le α β
        _ ≤ 2 := by linarith
    have htri_sq : ‖α - β‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (α - β)]
    have hb_sq : b ^ 2 ≤ 9 / 16 := by nlinarith
    have h4a : 3 ≤ 4 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
    have h4b : 3 ≤ 4 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
    nlinarith
  · push Not at hρ2
    set U : Set ℂ := {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}
    set K : Set ℂ := {w : ℂ | ρ⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hUK : U ⊆ K := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    have hcl_sub : closure U ⊆ K := hK_closed.closure_subset_iff.mpr hUK
    have hU_bdd : Bornology.IsBounded U :=
      Metric.isBounded_ball.subset (fun w hw => by
        rw [Metric.mem_ball, dist_zero_right]
        exact hw.2)
    have hfr_sub : ∀ w ∈ frontier U, ‖w‖ = ρ⁻¹ ∨ ‖w‖ = ρ := by
      intro w hw
      rw [hU_open.frontier_eq] at hw
      have hK_w : w ∈ K := hcl_sub hw.1
      have hnotU : ¬(ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ) := hw.2
      rcases eq_or_lt_of_le hK_w.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le hK_w.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ hnotU
    have h1_memU : (1 : ℂ) ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [norm_one]
        exact inv_lt_one_of_one_lt₀ hρ_gt1
      · rw [norm_one]
        exact hρ_gt1
    have hJ_mem_nr : ∀ w : ℂ, ‖w‖ = ρ⁻¹ ∨ ‖w‖ = ρ → (w + w⁻¹) / 2 ∈ numRange A₀ := by
      intro w hw
      rcases hw with hlo | hhi
      · have hwinv : ‖w⁻¹‖ = ρ := by rw [norm_inv, hlo, inv_inv]
        have heq : (w + w⁻¹) / 2 = (w⁻¹ + (w⁻¹)⁻¹) / 2 := by rw [inv_inv, add_comm]
        rw [heq]
        exact joukowsky_circle_subset_numRange hb w⁻¹ hwinv
      · exact joukowsky_circle_subset_numRange hb w hhi
    have hK_nz : ∀ w ∈ K, w ≠ 0 := fun w hw =>
      norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hρ_pos) hw.1))
    have hJ_diff : DifferentiableOn ℂ (fun w : ℂ => (w + w⁻¹) / 2) K := by
      intro w hw
      have hw0 : w ≠ 0 := hK_nz w hw
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z + z⁻¹) w :=
        differentiableAt_id.add (differentiableAt_id.inv hw0)
      exact (h1.div_const 2).differentiableWithinAt
    have hpJ_diff : DifferentiableOn ℂ (fun w : ℂ => p.eval ((w + w⁻¹) / 2)) (closure U) :=
      (p.differentiable.differentiableOn.comp hJ_diff (Set.mapsTo_univ _ _)).mono hcl_sub
    have hpJ_le : ∀ w ∈ closure U, ‖p.eval ((w + w⁻¹) / 2)‖ ≤ r₀ := by
      intro w hw
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hpJ_diff.diffContOnCl ?_ hw
      intro z hz
      exact hM _ (hJ_mem_nr z (hfr_sub z hz))
    have hroot : (p - Polynomial.C β).IsRoot (-1) := by
      simp [Polynomial.IsRoot, β]
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq₁_eval : ∀ z : ℂ, p.eval z - β = (z + 1) * q₁.eval z := by
      intro z
      have h := congr_arg (Polynomial.eval z) hq₁
      simp only [eval_sub, eval_C, eval_mul, eval_X, sub_neg_eq_add] at h
      exact h
    set t : ℝ := ρ⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hρ_pos
    have ht_lt : t < 1 / 2 := (inv_lt_comm₀ hρ_pos (by norm_num)).mpr (by linarith)
    set H : ℂ → ℂ := fun w =>
      ((ρ : ℂ) * q₁.eval ((w + w⁻¹) / 2) / (2 * (1 - star β * p.eval ((w + w⁻¹) / 2)))) *
        (blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) w / blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) w)
    have hpow_lt : ∀ k : ℕ, 2 ≤ k → t ^ k * ρ < 1 := by
      intro k hk
      have h1 : t ^ k * ρ = t ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ, t]
          field_simp [ne_of_gt hρ_pos]
      rw [h1]
      exact pow_lt_one₀ (le_of_lt ht_pos) (by linarith) (by omega)
    have hdenF_nz : ∀ w ∈ K, blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) w ≠ 0 := by
      intro w hw
      have h4 := blaschkePair_ne_zero hρ_pos (by positivity) (hpow_lt 4 (by norm_num)) hw.1 hw.2
      have h8 := blaschkePair_ne_zero hρ_pos (by positivity) (hpow_lt 8 (by norm_num)) hw.1 hw.2
      have h12 := blaschkePair_ne_zero hρ_pos (by positivity) (hpow_lt 12 (by norm_num)) hw.1 hw.2
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h4 h8) h12)
    have hH_diff : DifferentiableOn ℂ H (closure U) := by
      intro w hw
      have hwK : w ∈ K := hcl_sub hw
      have hw0 : w ≠ 0 := hK_nz w hwK
      have hJw : DifferentiableAt ℂ (fun z : ℂ => (z + z⁻¹) / 2) w :=
        (differentiableAt_id.add (differentiableAt_id.inv hw0)).div_const 2
      have hqJw : DifferentiableAt ℂ (fun z : ℂ => q₁.eval ((z + z⁻¹) / 2)) w :=
        DifferentiableAt.comp (g := fun x => q₁.eval x) (f := fun z => (z + z⁻¹) / 2)
          w (q₁.differentiable _) hJw
      have hpJw : DifferentiableAt ℂ (fun z : ℂ => p.eval ((z + z⁻¹) / 2)) w :=
        DifferentiableAt.comp (g := fun x => p.eval x) (f := fun z => (z + z⁻¹) / 2)
          w (p.differentiable _) hJw
      have h1 : DifferentiableAt ℂ
          (fun z : ℂ => (ρ : ℂ) * q₁.eval ((z + z⁻¹) / 2) /
            (2 * (1 - star β * p.eval ((z + z⁻¹) / 2)))) w := by
        refine ((differentiableAt_const _).mul hqJw).div ?_ ?_
        · exact (differentiableAt_const 2).mul
            ((differentiableAt_const 1).sub ((differentiableAt_const _).mul hpJw))
        · exact mul_ne_zero (by norm_num)
            (mobius_denom_ne_zero (lt_of_le_of_lt (hpJ_le w hw) hr₀) hβ_lt)
      have h2 := differentiableOn_blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) hK_nz w hwK
      have h3 := differentiableOn_blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) hK_nz w hwK
      exact h1.differentiableWithinAt.mul ((h2.div h3 (hdenF_nz w hwK)).mono hcl_sub)
    have hH_sym : ∀ w : ℂ, H w⁻¹ = H w := by
      intro w
      have hJ : (w⁻¹ + (w⁻¹)⁻¹) / 2 = (w + w⁻¹) / 2 := by rw [inv_inv, add_comm]
      simp only [H, hJ, blaschkeProd_inv]
    have hH_circle : ∀ w : ℂ, ‖w‖ = ρ → ‖H w‖ ≤ 1 / (1 - t ^ 13) ^ 2 := by
      intro w hw
      have hw_nz : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hJ_add : (w + w⁻¹) / 2 + 1 = (w + 1) * (w⁻¹ + 1) / 2 := by
        field_simp [hw_nz]
        ring
      have hw1_nz : w + 1 ≠ 0 := by
        intro h0
        have : w = -1 := eq_neg_of_add_eq_zero_left h0
        rw [this, norm_neg, norm_one] at hw
        linarith
      have hwi1_nz : w⁻¹ + 1 ≠ 0 := by
        intro h0
        have : w⁻¹ = -1 := eq_neg_of_add_eq_zero_left h0
        have h1 : ‖w⁻¹‖ = 1 := by rw [this, norm_neg, norm_one]
        rw [norm_inv, hw] at h1
        have : ρ = 1 := by
          have := congr_arg Inv.inv h1
          simpa using this
        linarith
      have hHw_eq : H w =
          ((p.eval ((w + w⁻¹) / 2) - β) / (1 - star β * p.eval ((w + w⁻¹) / 2))) *
          ((ρ : ℂ) / ((w + 1) * (w⁻¹ + 1)) *
            (blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) w /
              blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) w)) := by
        simp only [H]
        rw [hq₁_eval ((w + w⁻¹) / 2), hJ_add]
        have h1w_nz : 1 + w ≠ 0 := by rwa [add_comm]
        field_simp [hw1_nz, h1w_nz, hwi1_nz]
      rw [hHw_eq, norm_mul]
      have hmob_le : ‖(p.eval ((w + w⁻¹) / 2) - β) /
          (1 - star β * p.eval ((w + w⁻¹) / 2))‖ ≤ 1 :=
        le_of_lt (mobius_norm_lt_one
          (lt_of_le_of_lt (hM _ (joukowsky_circle_subset_numRange hb w hw)) hr₀) hβ_lt)
      have htel : ‖(ρ : ℂ) / ((w + 1) * (w⁻¹ + 1)) *
          (blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) w /
            blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) w)‖ =
          1 / ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖ ^ 2 := by
        have ht_r2 : ∀ k : ℕ, 2 ≤ k → t ^ k * ρ ^ 2 = t ^ (k - 2) := by
          intro k hk
          rcases k with _ | _ | m
          · omega
          · omega
          · have hsub : m + 1 + 1 - 2 = m := by omega
            rw [hsub]
            simp only [pow_succ, t]
            field_simp [ne_of_gt hρ_pos]
        have hn2 : ‖(1 : ℂ) + ((t ^ 2 : ℝ) : ℂ) * w‖ = ‖(1 : ℂ) + w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 2)
          rw [ht_r2 2 (by norm_num)] at this
          simpa using this
        have hn4 : ‖(1 : ℂ) + ((t ^ 4 : ℝ) : ℂ) * w‖ =
            ‖(1 : ℂ) + ((t ^ 2 : ℝ) : ℂ) * w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 4)
          rw [ht_r2 4 (by norm_num)] at this
          exact this
        have hn6 : ‖(1 : ℂ) + ((t ^ 6 : ℝ) : ℂ) * w‖ =
            ‖(1 : ℂ) + ((t ^ 4 : ℝ) : ℂ) * w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 6)
          rw [ht_r2 6 (by norm_num)] at this
          exact this
        have hn8 : ‖(1 : ℂ) + ((t ^ 8 : ℝ) : ℂ) * w‖ =
            ‖(1 : ℂ) + ((t ^ 6 : ℝ) : ℂ) * w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 8)
          rw [ht_r2 8 (by norm_num)] at this
          exact this
        have hn10 : ‖(1 : ℂ) + ((t ^ 10 : ℝ) : ℂ) * w‖ =
            ‖(1 : ℂ) + ((t ^ 8 : ℝ) : ℂ) * w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 10)
          rw [ht_r2 10 (by norm_num)] at this
          exact this
        have hn12 : ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w‖ =
            ‖(1 : ℂ) + ((t ^ 10 : ℝ) : ℂ) * w⁻¹‖ := by
          have := norm_one_add_mul_circle hρ_pos hw (c := t ^ 12)
          rw [ht_r2 12 (by norm_num)] at this
          exact this
        have hpref : ‖(w + 1) * (w⁻¹ + 1)‖ = ρ * ‖(1 : ℂ) + w⁻¹‖ ^ 2 := by
          have heq : (w + 1) * (w⁻¹ + 1) = w * (1 + w⁻¹) ^ 2 := by
            field_simp [hw_nz]
            ring
          rw [heq, norm_mul, norm_pow, hw]
        have hpos_i : ∀ r : ℝ, 0 < r → r * ρ < 1 →
            0 < ‖(1 : ℂ) + (r : ℂ) * w⁻¹‖ := by
          intro r hr hr1
          have hwi : ‖w⁻¹‖ ≤ ρ := by
            rw [norm_inv, hw]
            exact le_of_lt (lt_trans (inv_lt_one_of_one_lt₀ hρ_gt1) hρ_gt1)
          exact norm_pos_iff.mpr (blaschke_factor_ne_zero hr hr1 hwi)
        have h1wi_pos : 0 < ‖(1 : ℂ) + w⁻¹‖ := by
          rw [add_comm]
          exact norm_pos_iff.mpr hwi1_nz
        have h2wi_pos := hpos_i (t ^ 2) (by positivity) (hpow_lt 2 (by norm_num))
        have h4wi_pos := hpos_i (t ^ 4) (by positivity) (hpow_lt 4 (by norm_num))
        have h6wi_pos := hpos_i (t ^ 6) (by positivity) (hpow_lt 6 (by norm_num))
        have h8wi_pos := hpos_i (t ^ 8) (by positivity) (hpow_lt 8 (by norm_num))
        have h10wi_pos := hpos_i (t ^ 10) (by positivity) (hpow_lt 10 (by norm_num))
        have h12wi_pos := hpos_i (t ^ 12) (by positivity) (hpow_lt 12 (by norm_num))
        rw [norm_mul, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
          hpref, norm_blaschkeProd, norm_blaschkeProd, hn2, hn4, hn6, hn8, hn10, hn12]
        set N1 := ‖(1 : ℂ) + w⁻¹‖
        set N2 := ‖(1 : ℂ) + ((t ^ 2 : ℝ) : ℂ) * w⁻¹‖
        set N4 := ‖(1 : ℂ) + ((t ^ 4 : ℝ) : ℂ) * w⁻¹‖
        set N6 := ‖(1 : ℂ) + ((t ^ 6 : ℝ) : ℂ) * w⁻¹‖
        set N8 := ‖(1 : ℂ) + ((t ^ 8 : ℝ) : ℂ) * w⁻¹‖
        set N10 := ‖(1 : ℂ) + ((t ^ 10 : ℝ) : ℂ) * w⁻¹‖
        set N12 := ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖
        have hρ0 : ρ ≠ 0 := ne_of_gt hρ_pos
        field_simp [hρ0, ne_of_gt h1wi_pos, ne_of_gt h2wi_pos, ne_of_gt h4wi_pos,
          ne_of_gt h6wi_pos, ne_of_gt h8wi_pos, ne_of_gt h10wi_pos, ne_of_gt h12wi_pos]
      rw [htel]
      have hlb : 1 - t ^ 13 ≤ ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-(((t ^ 12 : ℝ) : ℂ) * w⁻¹))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 12), norm_inv, hw] at h1
        have heq : t ^ 12 * ρ⁻¹ = t ^ 13 := by simp only [t]; ring
        linarith
      have h13_pos : 0 < 1 - t ^ 13 := by
        have : t ^ 13 < 1 := pow_lt_one₀ ht_pos.le (by linarith) (by norm_num)
        linarith
      have hsq_lb : (1 - t ^ 13) ^ 2 ≤ ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖ ^ 2 :=
        pow_le_pow_left₀ (le_of_lt h13_pos) hlb 2
      have hdiv_le : 1 / ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖ ^ 2 ≤ 1 / (1 - t ^ 13) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq_lb
      calc ‖(p.eval ((w + w⁻¹) / 2) - β) / (1 - star β * p.eval ((w + w⁻¹) / 2))‖ *
            (1 / ‖(1 : ℂ) + ((t ^ 12 : ℝ) : ℂ) * w⁻¹‖ ^ 2)
          ≤ 1 * (1 / (1 - t ^ 13) ^ 2) :=
            mul_le_mul hmob_le hdiv_le (by positivity) (by norm_num)
        _ = 1 / (1 - t ^ 13) ^ 2 := one_mul _
    have hH1_le : ‖H 1‖ ≤ 1 / (1 - t ^ 13) ^ 2 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hH_diff.diffContOnCl ?_
        (subset_closure h1_memU)
      intro w hw
      rcases hfr_sub w hw with hlo | hhi
      · rw [← hH_sym w]
        exact hH_circle w⁻¹ (by rw [norm_inv, hlo, inv_inv])
      · exact hH_circle w hhi
    have hH1_eval : ‖H 1‖ =
        ‖(α - β) / (1 - star β * α)‖ *
        (ρ / 4 * ((1 + t ^ 2) / (1 + t ^ 4)) ^ 4 *
          ((1 + t ^ 6) / (1 + t ^ 8)) ^ 4 *
          ((1 + t ^ 10) / (1 + t ^ 12)) ^ 4) := by
      have hJ1 : ((1 : ℂ) + (1 : ℂ)⁻¹) / 2 = 1 := by norm_num
      have hq1 : 2 * q₁.eval 1 = α - β := by
        have := hq₁_eval 1
        simp only [α] at *
        linear_combination -this
      have hH1_eq : H 1 =
          ((α - β) / (1 - star β * α)) *
          ((ρ : ℂ) / 4 * (blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) 1 /
            blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) 1)) := by
        simp only [H, hJ1]
        have hp1 : p.eval 1 = α := rfl
        have hq1' : q₁.eval 1 = (α - β) / 2 := by linear_combination hq1 / 2
        rw [hp1, hq1']
        have hden0 : 1 - star β * α ≠ 0 := mobius_denom_ne_zero hα_lt hβ_lt
        field_simp [hden0]
        ring
      have hfac : ‖(ρ : ℂ) / 4 * (blaschkeProd (t ^ 2) (t ^ 6) (t ^ 10) 1 /
            blaschkeProd (t ^ 4) (t ^ 8) (t ^ 12) 1)‖ =
          ρ / 4 * ((1 + t ^ 2) / (1 + t ^ 4)) ^ 4 *
            ((1 + t ^ 6) / (1 + t ^ 8)) ^ 4 *
            ((1 + t ^ 10) / (1 + t ^ 12)) ^ 4 := by
        rw [norm_mul, norm_div, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ_pos), show ‖(4 : ℂ)‖ = 4 by norm_num,
          norm_blaschkeProd_one (by positivity) (by positivity) (by positivity),
          norm_blaschkeProd_one (by positivity) (by positivity) (by positivity)]
        simp only [div_pow]
        have ha4 : 1 + t ^ 4 ≠ 0 := by positivity
        have ha8 : 1 + t ^ 8 ≠ 0 := by positivity
        have ha12 : 1 + t ^ 12 ≠ 0 := by positivity
        field_simp [ha4, ha8, ha12]
      rw [hH1_eq, norm_mul, hfac]
    rw [hH1_eval] at hH1_le
    have hmob_bound : ‖(α - β) / (1 - star β * α)‖ ≤ 4 * ρ / (ρ ^ 2 + 4) := by
      have hposF : 0 < ρ / 4 * ((1 + t ^ 2) / (1 + t ^ 4)) ^ 4 *
          ((1 + t ^ 6) / (1 + t ^ 8)) ^ 4 * ((1 + t ^ 10) / (1 + t ^ 12)) ^ 4 := by positivity
      have hstep : ‖(α - β) / (1 - star β * α)‖ ≤
          (4 / ρ) * ((1 + t ^ 4) / (1 + t ^ 2)) ^ 4 *
          ((1 + t ^ 8) / (1 + t ^ 6)) ^ 4 *
          ((1 + t ^ 12) / (1 + t ^ 10)) ^ 4 / (1 - t ^ 13) ^ 2 := by
        have h1 := (le_div_iff₀ hposF).mpr hH1_le
        have h2 : 1 / (1 - t ^ 13) ^ 2 /
            (ρ / 4 * ((1 + t ^ 2) / (1 + t ^ 4)) ^ 4 *
              ((1 + t ^ 6) / (1 + t ^ 8)) ^ 4 *
              ((1 + t ^ 10) / (1 + t ^ 12)) ^ 4) =
            (4 / ρ) * ((1 + t ^ 4) / (1 + t ^ 2)) ^ 4 *
              ((1 + t ^ 8) / (1 + t ^ 6)) ^ 4 *
              ((1 + t ^ 12) / (1 + t ^ 10)) ^ 4 / (1 - t ^ 13) ^ 2 := by
          have hρ0 : ρ ≠ 0 := ne_of_gt hρ_pos
          have ha2 : 1 + t ^ 2 ≠ 0 := by positivity
          have ha4 : 1 + t ^ 4 ≠ 0 := by positivity
          have ha6 : 1 + t ^ 6 ≠ 0 := by positivity
          have ha8 : 1 + t ^ 8 ≠ 0 := by positivity
          have ha10 : 1 + t ^ 10 ≠ 0 := by positivity
          have ha12 : 1 + t ^ 12 ≠ 0 := by positivity
          field_simp [hρ0, ha2, ha4, ha6, ha8, ha10, ha12]
        linarith
      exact le_trans hstep (piece_b_blaschke_bound hρ2)
    have hd2 : (ρ ^ 2 - 4) ^ 2 * ‖α - β‖ ^ 2 ≤
        16 * ρ ^ 2 * (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2) := by
      have hden_pos : 0 < ‖1 - star β * α‖ :=
        norm_pos_iff.mpr (mobius_denom_ne_zero hα_lt hβ_lt)
      rw [norm_div, div_le_iff₀ hden_pos] at hmob_bound
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmob_bound 2
      rw [mul_pow, div_pow] at hsq
      have hid := mobius_norm_sq_identity α β
      have hden_sq : ‖1 - star β * α‖ ^ 2 = ‖α - β‖ ^ 2 + (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2) := by
        linarith
      rw [hden_sq] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (ρ ^ 2 + 4) ^ 2)
      have hsimp : (4 * ρ) ^ 2 / (ρ ^ 2 + 4) ^ 2 *
          (‖α - β‖ ^ 2 + (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2)) * (ρ ^ 2 + 4) ^ 2 =
          16 * ρ ^ 2 * (‖α - β‖ ^ 2 + (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2)) := by
        have hnz : (ρ ^ 2 + 4) ^ 2 ≠ 0 := by positivity
        field_simp [hnz]
        ring
      rw [hsimp] at hmul
      have hid2 : 16 * ρ ^ 2 * (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2) -
          (ρ ^ 2 - 4) ^ 2 * ‖α - β‖ ^ 2 =
          16 * ρ ^ 2 * (‖α - β‖ ^ 2 + (1 - ‖α‖ ^ 2) * (1 - ‖β‖ ^ 2)) -
          ‖α - β‖ ^ 2 * (ρ ^ 2 + 4) ^ 2 := by ring
      linarith
    have hd1 : ‖α - β‖ ^ 2 ≤ (‖α‖ + ‖β‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le α β) 2
    rw [hb_ρ]
    exact piece_a_pick_to_crouzeix hρ2 (norm_nonneg α) (le_of_lt hα_lt)
      (norm_nonneg β) (le_of_lt hβ_lt) hd1 hd2

private lemma crouzeix_canonical {b : ℝ} (hb : 0 < b)
    (p : Polynomial ℂ) (M : ℝ)
    (hM : ∀ z ∈ numRange (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]), ‖p.eval z‖ ≤ M)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]) p) *ᵥ v) ≤
      2 * M * norm2 v := by
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]
  have h1_mem : (1 : ℂ) ∈ numRange A₀ := by
    refine ⟨![1, 0], by simp [norm2], ?_⟩
    simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 h1_mem)
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ : ℝ := ε / (2 * norm2 v + 1)
  have hδ : 0 < δ := by
    have := norm2_nonneg v
    positivity
  set M' : ℝ := M + δ
  have hM' : 0 < M' := by linarith
  set p₁ : Polynomial ℂ := Polynomial.C ((M' : ℂ)⁻¹) * p
  have hp₁ : ∀ z ∈ numRange A₀, ‖p₁.eval z‖ ≤ M / M' := by
    intro z hz
    simp only [p₁, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hM')]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM z hz) (le_of_lt hM')
  have hr₀ : M / M' < 1 := (div_lt_one hM').mpr (by linarith)
  have hbound := crouzeix_canonical_unit hb p₁ hr₀ hp₁ v
  have haeval : Polynomial.aeval A₀ p₁ = (M' : ℂ)⁻¹ • Polynomial.aeval A₀ p := by
    simp [p₁, Algebra.algebraMap_eq_smul_one]
  rw [haeval, Matrix.smul_mulVec] at hbound
  have hnorm_smul : norm2 ((M' : ℂ)⁻¹ • (Polynomial.aeval A₀ p *ᵥ v)) =
      M'⁻¹ * norm2 (Polynomial.aeval A₀ p *ᵥ v) := by
    unfold norm2
    have hsum : ∑ i : Fin 2, ‖((M' : ℂ)⁻¹ • (Polynomial.aeval A₀ p *ᵥ v)) i‖ ^ 2 =
        M'⁻¹ ^ 2 * ∑ i : Fin 2, ‖(Polynomial.aeval A₀ p *ᵥ v) i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hM'), mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hnorm_smul] at hbound
  have hscaled : norm2 (Polynomial.aeval A₀ p *ᵥ v) ≤ 2 * M' * norm2 v := by
    have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hM')
    have hL : M' * (M'⁻¹ * norm2 (Polynomial.aeval A₀ p *ᵥ v)) =
        norm2 (Polynomial.aeval A₀ p *ᵥ v) := by
      field_simp [ne_of_gt hM']
    linarith
  have hε_bound : 2 * δ * norm2 v ≤ ε := by
    have hv0 := norm2_nonneg v
    have hpos : 0 < 2 * norm2 v + 1 := by linarith
    have h1 : 2 * δ * norm2 v = ε * (2 * norm2 v / (2 * norm2 v + 1)) := by
      simp only [δ]; ring
    rw [h1]
    have h2 : 2 * norm2 v / (2 * norm2 v + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    nlinarith
  calc norm2 (Polynomial.aeval A₀ p *ᵥ v)
      ≤ 2 * (M + δ) * norm2 v := hscaled
    _ = 2 * M * norm2 v + 2 * δ * norm2 v := by ring
    _ ≤ 2 * M * norm2 v + ε := by linarith

private lemma crouzeix_distinct {l₁ l₂ : ℂ} (hne : l₁ ≠ l₂) {c : ℝ} (hc : 0 < c)
    (p : Polynomial ℂ) (M : ℝ)
    (hM : ∀ z ∈ numRange (Matrix.of ![![l₁, (c : ℂ)], ![0, l₂]]), ‖p.eval z‖ ≤ M)
    (v : Fin 2 → ℂ) :
    norm2 ((Polynomial.aeval (Matrix.of ![![l₁, (c : ℂ)], ![0, l₂]]) p) *ᵥ v) ≤
      2 * M * norm2 v := by
  set T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![l₁, (c : ℂ)], ![0, l₂]]
  set μ : ℂ := (l₁ + l₂) / 2
  set δ : ℂ := (l₁ - l₂) / 2
  have hδ_nz : δ ≠ 0 := by
    intro h0
    have : l₁ - l₂ = 0 := by linear_combination 2 * h0
    exact hne (sub_eq_zero.mp this)
  set b : ℝ := c / (2 * ‖δ‖)
  have hb : 0 < b := div_pos hc (by positivity)
  set ζ : ℂ := δ / (‖δ‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg δ)]
    exact div_self (norm_ne_zero_iff.mpr hδ_nz)
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, ζ]]
  have hD : IsUnitary2 D := by
    have hζ1 : (starRingEnd ℂ) ζ * ζ = 1 := by
      simpa [Complex.star_def] using (by rw [star_mul_self_eq_norm_sq, hζ_norm]; simp :
        star ζ * ζ = 1)
    have hζ2 : ζ * (starRingEnd ℂ) ζ = 1 := by rw [mul_comm]; exact hζ1
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      exact hζ1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two]
      exact hζ2
  set A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (2 * b : ℂ)], ![0, -1]]
  have hT_eq : D.conjTranspose * T * D =
      Polynomial.aeval A₀ (Polynomial.C μ + Polynomial.C δ * Polynomial.X) := by
    simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, T, A₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, Fin.reduceEq,
        star_one, star_zero]
    · simp only [μ, δ]; ring
    · simp only [ζ, b]
      have hδn : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hδ_nz)
      push_cast
      field_simp [hδn]
      ring
    · ring
    · have hζ1 : star ζ * ζ = 1 := by rw [star_mul_self_eq_norm_sq, hζ_norm]; simp
      calc (0 * l₁ + star ζ * 0) * 0 + (0 * (c : ℂ) + star ζ * l₂) * ζ
          = l₂ * (star ζ * ζ) := by ring
        _ = l₂ := by rw [hζ1, mul_one]
        _ = μ * 1 + (δ * 0 * (2 * (b : ℂ)) + δ * 1 * -1) := by simp only [μ, δ]; ring
  set lin : Polynomial ℂ := Polynomial.C μ + Polynomial.C δ * Polynomial.X
  set q : Polynomial ℂ := p.comp lin
  have hq_M : ∀ z ∈ numRange A₀, ‖q.eval z‖ ≤ M := by
    intro z ⟨x, hx1, hxz⟩
    rw [show q.eval z = p.eval (μ + δ * z) by simp [q, lin, eval_comp]]
    apply hM
    refine numRange_conj_unitary_subset hD T ?_
    refine ⟨x, hx1, ?_⟩
    rw [hT_eq, hxz]
    have hx_sq : star (x 0) * x 0 + star (x 1) * x 1 = 1 := by
      rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]
      have h1 := norm2_fin2_sq x
      rw [hx1] at h1
      exact_mod_cast (by linarith : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1)
    simp only [lin, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    symm
    calc star (x 0) * (μ * x 0 + δ * (A₀ *ᵥ x) 0) +
          star (x 1) * (μ * x 1 + δ * (A₀ *ᵥ x) 1)
        = μ * (star (x 0) * x 0 + star (x 1) * x 1) +
          δ * (star (x 0) * (A₀ *ᵥ x) 0 + star (x 1) * (A₀ *ᵥ x) 1) := by ring
      _ = μ + δ * (star (x 0) * (A₀ *ᵥ x) 0 + star (x 1) * (A₀ *ᵥ x) 1) := by
          rw [hx_sq, mul_one]
  have hbound := crouzeix_canonical hb q M hq_M (D.conjTranspose *ᵥ v)
  have hq_aeval : Polynomial.aeval A₀ q = D.conjTranspose * Polynomial.aeval T p * D := by
    rw [← aeval_conj_unitary hD T p, hT_eq, ← Polynomial.aeval_comp]
  rw [hq_aeval] at hbound
  have hD' : IsUnitary2 D.conjTranspose := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_conjTranspose]; exact hD.2
    · rw [Matrix.conjTranspose_conjTranspose]; exact hD.1
  have hLHS : (D.conjTranspose * Polynomial.aeval T p * D) *ᵥ (D.conjTranspose *ᵥ v) =
      D.conjTranspose *ᵥ (Polynomial.aeval T p *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hD.2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hLHS, norm2_unitary_mulVec hD', norm2_unitary_mulVec hD'] at hbound
  exact hbound

private lemma crouzeix_two : CrouzeixAt 2 := by
  intro A
  obtain ⟨U, l₁, l₂, c, hU, hc0, hT⟩ := exists_schur_upper A
  refine crouzeix_of_unitary_conj hU ?_
  rw [hT]
  by_cases hc : c = 0
  · subst hc
    simpa using crouzeix_diag l₁ l₂
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    by_cases hl : l₁ = l₂
    · subst hl
      exact crouzeix_jordan l₁ hc_pos
    · exact crouzeix_distinct hl hc_pos

private theorem small_size_proof : SmallSize := by
  intro n hn
  match n with
  | 0 => exact crouzeix_zero
  | 1 => exact crouzeix_one
  | 2 => exact crouzeix_two
  | _ + 3 => omega

end CrouzeixSmall

theorem BR.solution : Boundless.Problems.Curated.CrouzeixConjecture.SmallSize :=
  CrouzeixSmall.small_size_proof
