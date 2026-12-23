import Boundless.Problems.FL.NoiseFloorParticipation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Normed

namespace Boundless.Problems.FL.NoiseFloorParticipation

open Matrix Finset

/-! No.No.No. Section 1: Characteristic Polynomial & Spectrum of `A τ c` -/

open Filter Topology Polynomial

private lemma sum_univ_two_terms {ι α : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    (a b : ι) (hab : a ≠ b) (f : ι → α)
    (h0 : ∀ x : ι, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : ι, f x = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb, Finset.sum_eq_zero]
  · simp
  · intro x hx
    simp only [Finset.mem_erase] at hx
    exact h0 x hx.2.1 hx.1

private noncomputable def charPoly (τ : ℕ) (c : ℝ) : ℂ[X] :=
  X ^ (τ + 1) - X ^ τ + C (c : ℂ)

private lemma charPoly_eval (τ : ℕ) (c : ℝ) (z : ℂ) :
    (charPoly τ c).eval z = z ^ (τ + 1) - z ^ τ + (c : ℂ) := by
  simp [charPoly]

private lemma charPoly_eq_add (τ : ℕ) (c : ℝ) :
    charPoly τ c = X ^ (τ + 1) + (-X ^ τ + C (c : ℂ)) := by
  simp [charPoly, sub_eq_add_neg, add_assoc]

private lemma degree_tail_lt (τ : ℕ) (c : ℝ) :
    (-X ^ τ + C (c : ℂ)).degree < (X ^ (τ + 1) : ℂ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self τ)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos τ))

private lemma charPoly_monic (τ : ℕ) (c : ℝ) : (charPoly τ c).Monic := by
  rw [charPoly_eq_add]
  exact (Polynomial.monic_X_pow (τ + 1)).add_of_left (degree_tail_lt τ c)

private lemma charPoly_ne_zero (τ : ℕ) (c : ℝ) : charPoly τ c ≠ 0 :=
  (charPoly_monic τ c).ne_zero

private lemma charPoly_natDegree (τ : ℕ) (c : ℝ) : (charPoly τ c).natDegree = τ + 1 := by
  have hdeg : (charPoly τ c).degree = ((τ + 1 : ℕ) : WithBot ℕ) := by
    rw [charPoly_eq_add, Polynomial.degree_add_eq_left_of_degree_lt (degree_tail_lt τ c),
      Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

private lemma charPoly_roots_card (τ : ℕ) (c : ℝ) : (charPoly τ c).roots.card = τ + 1 := by
  rw [← charPoly_natDegree τ c]
  exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (charPoly τ c))).symm

private lemma charPoly_eq_prod_roots (τ : ℕ) (c : ℝ) :
    charPoly τ c = ((charPoly τ c).roots.map (fun r => X - C r)).prod := by
  have hcard : (charPoly τ c).roots.card = (charPoly τ c).natDegree := by
    rw [charPoly_roots_card, charPoly_natDegree]
  exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (charPoly_monic τ c) hcard).symm

/-- Exact eigenvalue characterization: `λ ∈ spectrum ℂ (A τ c) ↔ (charPoly τ c).IsRoot λ`. -/
private lemma mem_spectrum_A_iff (τ : ℕ) (c : ℝ) (lam : ℂ) :
    lam ∈ spectrum ℂ ((A τ c).map (fun x : ℝ => (x : ℂ))) ↔ (charPoly τ c).IsRoot lam := by
  let M : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ := (A τ c).map (fun x : ℝ => (x : ℂ))
  have hspec : lam ∈ spectrum ℂ M ↔ ∃ v : Fin (τ + 1) → ℂ, v ≠ 0 ∧ (lam • (1 : Matrix _ _ ℂ) - M).mulVec v = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.exists_mulVec_eq_zero_iff.symm]
  rw [hspec, Polynomial.IsRoot.def, charPoly_eval]
  by_cases hτ0 : τ = 0
  · subst hτ0
    constructor
    · rintro ⟨v, hv_ne, hv0⟩
      have hv0_ne : v 0 ≠ 0 := by
        intro h0
        apply hv_ne
        funext i
        fin_cases i
        exact h0
      have hrow := congrFun hv0 0
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, M, Matrix.map_apply, A, ↓reduceIte,
        Pi.zero_apply, Complex.ofReal_sub, Complex.ofReal_one] at hrow
      rw [Fin.sum_univ_one] at hrow
      simp only [Matrix.one_apply_eq, mul_one] at hrow
      have hfac : (lam - (1 - (c : ℂ))) * v 0 = 0 := hrow
      have hlam : lam - (1 - (c : ℂ)) = 0 := (mul_eq_zero.mp hfac).resolve_right hv0_ne
      linear_combination hlam
    · intro hroot
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        norm_num at this
      · funext i
        fin_cases i
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, M, Matrix.map_apply, A, ↓reduceIte,
          Pi.zero_apply, Complex.ofReal_sub, Complex.ofReal_one]
        rw [Fin.sum_univ_one]
        simp [Matrix.one_apply]
        linear_combination hroot
  · have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
    have hrow0 : ∀ v : Fin (τ + 1) → ℂ,
        ((lam • (1 : Matrix _ _ ℂ) - M).mulVec v) 0 =
          (lam - 1) * v 0 + (c : ℂ) * v ⟨τ, Nat.lt_succ_self τ⟩ := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, M,
        Matrix.map_apply]
      have hsum : ∑ j : Fin (τ + 1), (lam • (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) 0 j -
          ((A τ c 0 j : ℝ) : ℂ)) * v j =
          (lam - 1) * v 0 + (c : ℂ) * v ⟨τ, Nat.lt_succ_self τ⟩ := by
        have h0ne : (0 : Fin (τ + 1)) ≠ ⟨τ, Nat.lt_succ_self τ⟩ := by
          intro h
          have hv : (0 : ℕ) = τ := congrArg Fin.val h
          omega
        rw [sum_univ_two_terms (0 : Fin (τ + 1)) ⟨τ, Nat.lt_succ_self τ⟩ h0ne]
        · simp [A, hτ0, h0ne]
        · intro j hj0 hjτ
          have hval0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hvalτ : j.val ≠ τ := fun h => hjτ (Fin.ext h)
          have h1 : (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) 0 j = 0 :=
            Matrix.one_apply_ne (Ne.symm hj0)
          have hA : A τ c 0 j = 0 := by
            unfold A
            simp [hτ0, hval0, hvalτ]
          simp [h1, hA]
      exact hsum
    have hrow_succ : ∀ (v : Fin (τ + 1) → ℂ) (i : Fin (τ + 1)) (hi : 1 ≤ i.val),
        ((lam • (1 : Matrix _ _ ℂ) - M).mulVec v) i =
          lam * v i - v ⟨i.val - 1, by omega⟩ := by
      intro v i hi
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, M,
        Matrix.map_apply]
      let prev : Fin (τ + 1) := ⟨i.val - 1, by omega⟩
      have hne : i ≠ prev := by
        intro h
        have hv := congrArg Fin.val h
        simp only [prev] at hv
        omega
      rw [sum_univ_two_terms i prev hne]
      · have hAi : A τ c i i = 0 := by
          unfold A
          have hi0 : i.val ≠ 0 := by omega
          simp [hτ0, hi0]
        have hAp : A τ c i prev = 1 := by
          unfold A
          have hip : i.val = prev.val + 1 := by simp [prev]; omega
          simp [hτ0, hip]
        have h1p : (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) i prev = 0 :=
          Matrix.one_apply_ne hne
        simp [hAi, hAp, h1p, Matrix.one_apply_eq]
        ring
      · intro j hji hjp
        have h1 : (1 : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ) i j = 0 :=
          Matrix.one_apply_ne (Ne.symm hji)
        have hA : A τ c i j = 0 := by
          unfold A
          have hi0 : i.val ≠ 0 := by omega
          have hij : i.val ≠ j.val + 1 := by
            intro h
            apply hjp
            exact Fin.ext (by simp [prev]; omega)
          simp [hτ0, hi0, hij]
        simp [h1, hA]
    constructor
    · rintro ⟨v, hv_ne, hv0⟩
      have hchain : ∀ d : ℕ, (hd : d ≤ τ) →
          v ⟨τ - d, by omega⟩ = lam ^ d * v ⟨τ, Nat.lt_succ_self τ⟩ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hstep := congrFun hv0 ⟨τ - d, by omega⟩
          rw [hrow_succ v ⟨τ - d, by omega⟩ (by dsimp; omega)] at hstep
          simp only [Pi.zero_apply] at hstep
          have hidx : τ - d - 1 = τ - (d + 1) := by omega
          have heq : v ⟨τ - (d + 1), by omega⟩ = lam * v ⟨τ - d, by omega⟩ := by
            have h1 : v ⟨τ - d - 1, by omega⟩ = lam * v ⟨τ - d, by omega⟩ := by
              linear_combination -hstep
            simpa [hidx] using h1
          rw [heq, ih (by omega), pow_succ']
          ring
      have hvτ_ne : v ⟨τ, Nat.lt_succ_self τ⟩ ≠ 0 := by
        intro h0
        apply hv_ne
        funext i
        have hi : τ - (τ - i.val) = i.val := by omega
        have h1 := hchain (τ - i.val) (by omega)
        rw [h0, mul_zero] at h1
        have hfin : (⟨τ - (τ - i.val), by omega⟩ : Fin (τ + 1)) = i := Fin.ext hi
        rw [hfin] at h1
        exact h1
      have h0 := congrFun hv0 0
      rw [hrow0] at h0
      simp only [Pi.zero_apply] at h0
      have hv_zero : v 0 = lam ^ τ * v ⟨τ, Nat.lt_succ_self τ⟩ := by
        simpa using hchain τ le_rfl
      rw [hv_zero] at h0
      have hfac : (lam ^ (τ + 1) - lam ^ τ + (c : ℂ)) * v ⟨τ, Nat.lt_succ_self τ⟩ = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_right hvτ_ne
    · intro hroot
      let v : Fin (τ + 1) → ℂ := fun i => lam ^ (τ - i.val)
      refine ⟨v, ?_, ?_⟩
      · intro h0
        have := congrFun h0 ⟨τ, Nat.lt_succ_self τ⟩
        simp [v] at this
      · funext i
        by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0
          rw [hi, hrow0]
          simp only [v, Fin.val_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Pi.zero_apply]
          linear_combination hroot
        · rw [hrow_succ v i (by omega)]
          simp only [v, Pi.zero_apply]
          have hexp : τ - (i.val - 1) = (τ - i.val) + 1 := by omega
          rw [hexp, pow_succ']
          ring

/-! No.No.No. Section 2: Matrix Power Entries & Impulse Response Recurrence -/

private lemma w_zero_tau (c : ℝ) (k : ℕ) : w 0 c k = (1 - c) ^ k := by
  unfold w
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
    simp [A]

private lemma A_pow_col0_step {τ : ℕ} (hτ : 1 ≤ τ) (c : ℝ) (k : ℕ) :
    ((A τ c ^ (k + 1)) 0 0 = (A τ c ^ k) 0 0 - c * (A τ c ^ k) ⟨τ, Nat.lt_succ_self τ⟩ 0) ∧
    (∀ i : Fin (τ + 1), 1 ≤ i.val →
      (A τ c ^ (k + 1)) i 0 = (A τ c ^ k) ⟨i.val - 1, by omega⟩ 0) := by
  have hτ0 : τ ≠ 0 := by omega
  constructor
  · rw [pow_succ', Matrix.mul_apply]
    have h0ne : (0 : Fin (τ + 1)) ≠ ⟨τ, Nat.lt_succ_self τ⟩ := by
      intro h; have hv : (0 : ℕ) = τ := congrArg Fin.val h; omega
    rw [sum_univ_two_terms (0 : Fin (τ + 1)) ⟨τ, Nat.lt_succ_self τ⟩ h0ne]
    · simp [A, hτ0]; ring
    · intro j hj0 hjτ
      have hA : A τ c 0 j = 0 := by
        unfold A
        simp [hτ0, show j.val ≠ 0 from fun h => hj0 (Fin.ext h),
          show j.val ≠ τ from fun h => hjτ (Fin.ext h)]
      simp [hA]
  · intro i hi
    rw [pow_succ', Matrix.mul_apply]
    let prev : Fin (τ + 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single prev]
    · have hA : A τ c i prev = 1 := by
        unfold A
        simp [hτ0, show i.val = prev.val + 1 by simp [prev]; omega]
      rw [hA, one_mul]
    · intro j _ hjp
      have hA : A τ c i j = 0 := by
        unfold A
        have hij : i.val ≠ j.val + 1 := fun h => hjp (Fin.ext (by simp [prev]; omega))
        simp [hτ0, show i.val ≠ 0 by omega, hij]
      simp [hA]
    · intro h; exact absurd (Finset.mem_univ prev) h

private lemma A_pow_row_shift {τ : ℕ} (hτ : 1 ≤ τ) (c : ℝ) (k : ℕ)
    (i j : Fin (τ + 1)) (hi : 1 ≤ i.val) :
    (A τ c ^ (k + 1)) i j = (A τ c ^ k) ⟨i.val - 1, by omega⟩ j := by
  have hτ0 : τ ≠ 0 := by omega
  rw [pow_succ', Matrix.mul_apply]
  let prev : Fin (τ + 1) := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single prev]
  · have hA : A τ c i prev = 1 := by
      unfold A
      simp [hτ0, show i.val = prev.val + 1 by simp [prev]; omega]
    rw [hA, one_mul]
  · intro l _ hlp
    have hA : A τ c i l = 0 := by
      unfold A
      have hil : i.val ≠ l.val + 1 := fun h => hlp (Fin.ext (by simp [prev]; omega))
      simp [hτ0, show i.val ≠ 0 by omega, hil]
    simp [hA]
  · intro h; exact absurd (Finset.mem_univ prev) h

private lemma A_pow_row_eq_row0 {τ : ℕ} (hτ : 1 ≤ τ) (c : ℝ) :
    ∀ (d : ℕ) (k : ℕ) (i j : Fin (τ + 1)), i.val = d → d ≤ k →
      (A τ c ^ k) i j = (A τ c ^ (k - d)) 0 j := by
  intro d
  induction d with
  | zero =>
    intro k i j hi _
    have hi0 : i = 0 := Fin.ext hi
    simp [hi0]
  | succ d ih =>
    intro k i j hi hdk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [A_pow_row_shift hτ c m i j (by omega)]
    have h1 := ih m ⟨i.val - 1, by omega⟩ j (by simp; omega) (by omega)
    simpa [show m + 1 - (d + 1) = m - d by omega] using h1

private lemma A_pow_col_right_step {τ : ℕ} (hτ : 1 ≤ τ) (c : ℝ) (k : ℕ) :
    ((A τ c ^ (k + 1)) 0 ⟨τ, Nat.lt_succ_self τ⟩ = -c * w τ c k) ∧
    (∀ j : Fin (τ + 1), 1 ≤ j.val → (hjτ : j.val < τ) →
      (A τ c ^ (k + 1)) 0 j = (A τ c ^ k) 0 ⟨j.val + 1, Nat.succ_lt_succ hjτ⟩) := by
  have hτ0 : τ ≠ 0 := by omega
  constructor
  · rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (τ + 1))]
    · have hA : A τ c 0 ⟨τ, Nat.lt_succ_self τ⟩ = -c := by
        unfold A; simp [hτ0]
      simp [hA, w]; ring
    · intro l _ hl0
      have hA : A τ c l ⟨τ, Nat.lt_succ_self τ⟩ = 0 := by
        unfold A
        have hlval : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
        have hlt : l.val ≠ τ + 1 := by omega
        simp [hτ0, hlval, hlt]
      simp [hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j hj1 hjτ
    rw [pow_succ, Matrix.mul_apply]
    let nxt : Fin (τ + 1) := ⟨j.val + 1, by omega⟩
    rw [Finset.sum_eq_single nxt]
    · have hA : A τ c nxt j = 1 := by
        unfold A
        simp [hτ0, nxt]
      rw [hA, mul_one]
    · intro l _ hln
      have hA : A τ c l j = 0 := by
        unfold A
        have hl1 : l.val ≠ j.val + 1 := fun h => hln (Fin.ext h)
        have hj0 : j.val ≠ 0 := by omega
        have hjne : j.val ≠ τ := by omega
        simp [hτ0, hj0, hjne, hl1]
      simp [hA]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma A_pow_row0_col_pos {τ : ℕ} (hτ : 1 ≤ τ) (c : ℝ) :
    ∀ (d : ℕ) (k : ℕ) (j : Fin (τ + 1)),
      1 ≤ j.val → τ - j.val = d → d + 1 ≤ k →
      (A τ c ^ k) 0 j = -c * w τ c (k - (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro k j hj1 hdj hk
    have hjτ : j = ⟨τ, Nat.lt_succ_self τ⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hjτ, (A_pow_col_right_step hτ c m).1]
    simp
  | succ d ih =>
    intro k j hj1 hdj hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [(A_pow_col_right_step hτ c m).2 j hj1 (by omega)]
    have h1 := ih m ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by simp; omega) (by omega)
    simpa [show m + 1 - (d + 1 + 1) = m - (d + 1) by omega] using h1

private lemma w_recurrence (τ : ℕ) (c : ℝ) (n : ℕ) :
    w τ c (n + τ + 1) = w τ c (n + τ) - c * w τ c n := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp only [add_zero, w_zero_tau, pow_succ]
    ring
  · have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
    unfold w
    rw [(A_pow_col0_step hτ c (n + τ)).1]
    have hshift := A_pow_row_eq_row0 hτ c τ (n + τ) ⟨τ, Nat.lt_succ_self τ⟩ 0 rfl (by omega)
    rw [hshift]
    simp

private lemma w_one_init (c : ℝ) : w 1 c 0 = 1 ∧ w 1 c 1 = 1 := by
  constructor
  · simp [w]
  · unfold w
    simp [A]

private lemma arg_pos_of_im_pos' {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hne)
  by_contra hle
  push Not at hle
  have hsin_le : Real.sin z.arg ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
  linarith

private lemma arg_lt_pi_of_im_pos' {z : ℂ} (hz : 0 < z.im) : z.arg < Real.pi := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr hne)
  refine lt_of_le_of_ne (Complex.arg_le_pi z) fun heq => ?_
  rw [heq, Real.sin_pi] at hsin
  linarith

/-! No.No.No. Section 3: Exact Root-Modulus Threshold for `charPoly` (from Delayed GD) -/

private lemma c_ge_cmax_of_root_norm_ge_one (τ : ℕ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : (charPoly τ c).IsRoot z) (hnorm : 1 ≤ ‖z‖) :
    cmax τ ≤ c := by
  unfold cmax
  have heq : z ^ τ * (z - 1) = -(c : ℂ) := by
    have h0 : z ^ (τ + 1) - z ^ τ + (c : ℂ) = 0 := by
      simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
    linear_combination h0
  have hc_norm : c = ‖z‖ ^ τ * ‖z - 1‖ := by
    have h1 := congrArg norm heq
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hc.le] at h1
    exact h1.symm
  by_cases him0 : z.im = 0
  · have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hre_ne_pos : ¬ (0 ≤ z.re) := by
      intro hpos
      have hge1 : 1 ≤ z.re := by
        rw [hz_real, Complex.norm_real, Real.norm_of_nonneg hpos] at hnorm
        exact hnorm
      have h0 : z.re ^ τ * (z.re - 1) = -c := by
        have h1 := congrArg Complex.re heq
        rw [hz_real] at h1
        norm_cast at h1
      have hnn : 0 ≤ z.re ^ τ * (z.re - 1) := by nlinarith [pow_nonneg hpos τ]
      linarith
    push Not at hre_ne_pos
    have hle_neg1 : z.re ≤ -1 := by
      rw [hz_real, Complex.norm_real, Real.norm_of_nonpos hre_ne_pos.le] at hnorm
      linarith
    have hsub2 : 2 ≤ ‖z - 1‖ := by
      rw [hz_real]
      have hneg : z.re - 1 ≤ 0 := by linarith
      have : ((z.re : ℂ) - 1) = ((z.re - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonpos hneg]
      linarith
    have hsin1 : Real.sin (Real.pi / (4 * τ + 2)) ≤ 1 := Real.sin_le_one _
    have hpow1 : 1 ≤ ‖z‖ ^ τ := one_le_pow₀ hnorm
    nlinarith
  · wlog him_pos : 0 < z.im generalizing z
    · have him_neg : z.im < 0 := lt_of_le_of_ne (not_lt.mp him_pos) him0
      let z' : ℂ := starRingEnd ℂ z
      have hz' : (charPoly τ c).IsRoot z' := by
        rw [Polynomial.IsRoot.def, charPoly_eval]
        have h0 : z ^ (τ + 1) - z ^ τ + (c : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz
        have hconj := congrArg (starRingEnd ℂ) h0
        simp only [map_add, map_sub, map_pow, Complex.conj_ofReal, map_zero] at hconj
        exact hconj
      have hnorm' : 1 ≤ ‖z'‖ := by simpa [z'] using hnorm
      have heq' : z' ^ τ * (z' - 1) = -(c : ℂ) := by
        have h0 : z' ^ (τ + 1) - z' ^ τ + (c : ℂ) = 0 := by
          simpa [Polynomial.IsRoot.def, charPoly_eval] using hz'
        linear_combination h0
      have hc_norm' : c = ‖z'‖ ^ τ * ‖z' - 1‖ := by
        have h1 := congrArg norm heq'
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hc.le] at h1
        exact h1.symm
      exact this hz' hnorm' heq' hc_norm' (by simp [z', him_neg.ne]) (by simp [z', him_neg])
    let r : ℝ := ‖z‖
    let θ : ℝ := z.arg
    have hθ_pos : 0 < θ := arg_pos_of_im_pos' him_pos
    have hθ_lt : θ < Real.pi := arg_lt_pi_of_im_pos' him_pos
    have hz_polar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    let wv : ℂ := (r : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)
    have hz_sub : z - 1 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * wv := by
      simp only [wv, mul_sub, ← Complex.exp_add]
      have h1 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I := by push_cast; ring
      have h2 : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [mul_left_comm, ← Complex.exp_add, h1, h2, Complex.exp_zero, hz_polar]
    have hw_re : wv.re = (r - 1) * Real.cos (θ / 2) := by
      simp only [wv, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have hw_im : wv.im = (r + 1) * Real.sin (θ / 2) := by
      simp only [wv, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hw_re_nn : 0 ≤ wv.re := by rw [hw_re]; exact mul_nonneg (by linarith) hcos_pos.le
    have hw_im_pos : 0 < wv.im := by rw [hw_im]; exact mul_pos (by linarith) hsin_pos
    have hw_norm_ge : 2 * Real.sin (θ / 2) ≤ ‖wv‖ := by
      have h1 : wv.im ≤ ‖wv‖ := Complex.im_le_norm wv
      rw [hw_im] at h1
      nlinarith
    have hw_norm_eq : ‖z - 1‖ = ‖wv‖ := by
      rw [hz_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    let φ : ℝ := wv.arg
    have hφ_pos : 0 < φ := arg_pos_of_im_pos' hw_im_pos
    have hφ_le : φ ≤ Real.pi / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hw_re_nn)
    have hw_polar : wv = (‖wv‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I wv).symm
    have hprod_polar : z ^ τ * (z - 1) =
        ((r ^ τ * ‖wv‖ : ℝ) : ℂ) *
          Complex.exp (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_sub, hz_polar, mul_pow, ← Complex.exp_nat_mul, hw_polar, ← Complex.ofReal_pow]
      have h1 : (((r ^ τ : ℝ) : ℂ) * Complex.exp ((τ : ℂ) * ((θ : ℂ) * Complex.I))) *
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            ((‖wv‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          (((r ^ τ : ℝ) : ℂ) * (‖wv‖ : ℂ)) *
            (Complex.exp ((τ : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((φ : ℂ) * Complex.I)) := by ring
      rw [h1, ← Complex.ofReal_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply congrArg Complex.exp
      push_cast
      ring
    have hmod_eq : r ^ τ * ‖wv‖ = c := by rw [← hw_norm_eq]; exact hc_norm.symm
    have hexp_eq : Complex.exp (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      have hneg_c : -(c : ℂ) = (c : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        rw [Complex.exp_pi_mul_I]; ring
      rw [hprod_polar, hmod_eq, hneg_c] at heq
      have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      exact mul_left_cancel₀ hc_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk_real : ((τ : ℝ) + 1 / 2) * θ + φ = Real.pi + (k : ℝ) * (2 * Real.pi) := by
      have h1 : (((((τ : ℝ) + 1 / 2) * θ + φ : ℝ) : ℂ)) * Complex.I =
          (((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
        have hk' := hk; push_cast at hk' ⊢; linear_combination hk'
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
    have hangle_pos : 0 < ((τ : ℝ) + 1 / 2) * θ + φ := by positivity
    have hk_nn : (0 : ℤ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos]
    have hangle_ge : Real.pi ≤ ((τ : ℝ) + 1 / 2) * θ + φ := by
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_nn
      nlinarith [Real.pi_pos]
    have hθ_ge : Real.pi / (4 * (τ : ℝ) + 2) ≤ θ / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (τ : ℝ) + 2)]
      linarith
    have hsin_le : Real.sin (Real.pi / (4 * (τ : ℝ) + 2)) ≤ Real.sin (θ / 2) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ (by linarith) hθ_ge
      have hpos : 0 < Real.pi / (4 * (τ : ℝ) + 2) := by positivity
      linarith
    have hpow1 : 1 ≤ r ^ τ := one_le_pow₀ hnorm
    rw [← hmod_eq]
    nlinarith

private noncomputable def rBranch (τ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((τ : ℝ) * θ) / Real.sin (((τ : ℝ) + 1) * θ)

private noncomputable def gammaBranch (τ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ / Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)

private lemma sin_succ_pos_and_le {τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ}
    (hlo : Real.pi / (2 * (τ : ℝ) + 1) ≤ θ) (hhi : θ < Real.pi / ((τ : ℝ) + 1)) :
    0 < Real.sin (((τ : ℝ) + 1) * θ) ∧ Real.sin (((τ : ℝ) + 1) * θ) ≤ Real.sin ((τ : ℝ) * θ) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hlo
  have h1 : ((τ : ℝ) + 1) * θ < Real.pi :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < (τ : ℝ) + 1)).mp hhi
  have hpos : 0 < Real.sin (((τ : ℝ) + 1) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) h1
  refine ⟨hpos, ?_⟩
  have hdiff : Real.sin ((τ : ℝ) * θ) - Real.sin (((τ : ℝ) + 1) * θ) =
      -2 * Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) * Real.sin (θ / 2) := by
    have hsub := Real.sin_sub_sin ((τ : ℝ) * θ) (((τ : ℝ) + 1) * θ)
    have h1' : ((τ : ℝ) * θ - ((τ : ℝ) + 1) * θ) / 2 = -(θ / 2) := by ring
    have h2' : ((τ : ℝ) * θ + ((τ : ℝ) + 1) * θ) / 2 = ((2 * (τ : ℝ) + 1) * θ) / 2 := by ring
    rw [h1', h2', Real.sin_neg] at hsub
    linarith
  have hsin_half : 0 < Real.sin (θ / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
    have : θ < Real.pi := lt_of_lt_of_le hhi (div_le_self Real.pi_pos.le (by linarith))
    linarith
  have hcos_le : Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) ≤ 0 := by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (τ : ℝ) + 1)).mp hlo
      linarith
    · have hlt2 : (2 * (τ : ℝ) + 1) * θ < 2 * (((τ : ℝ) + 1) * θ) := by nlinarith
      linarith [Real.pi_pos]
  nlinarith

private lemma sin_succ_lt_of_gt {τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ}
    (hlo : Real.pi / (2 * (τ : ℝ) + 1) < θ) (hhi : θ < Real.pi / ((τ : ℝ) + 1)) :
    Real.sin (((τ : ℝ) + 1) * θ) < Real.sin ((τ : ℝ) * θ) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hθ_pos : 0 < θ := lt_trans (by positivity) hlo
  have h1 : ((τ : ℝ) + 1) * θ < Real.pi :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < (τ : ℝ) + 1)).mp hhi
  have hdiff : Real.sin ((τ : ℝ) * θ) - Real.sin (((τ : ℝ) + 1) * θ) =
      -2 * Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) * Real.sin (θ / 2) := by
    have hsub := Real.sin_sub_sin ((τ : ℝ) * θ) (((τ : ℝ) + 1) * θ)
    have h1' : ((τ : ℝ) * θ - ((τ : ℝ) + 1) * θ) / 2 = -(θ / 2) := by ring
    have h2' : ((τ : ℝ) * θ + ((τ : ℝ) + 1) * θ) / 2 = ((2 * (τ : ℝ) + 1) * θ) / 2 := by ring
    rw [h1', h2', Real.sin_neg] at hsub
    linarith
  have hsin_half : 0 < Real.sin (θ / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
    have : θ < Real.pi := lt_of_lt_of_le hhi (div_le_self Real.pi_pos.le (by linarith))
    linarith
  have hcos_neg : Real.cos (((2 * (τ : ℝ) + 1) * θ) / 2) < 0 := by
    refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
    · have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (τ : ℝ) + 1)).mp hlo
      linarith
    · have hlt2 : (2 * (τ : ℝ) + 1) * θ < 2 * (((τ : ℝ) + 1) * θ) := by nlinarith
      linarith [Real.pi_pos]
  nlinarith

private lemma branch_is_root {τ : ℕ} (hτ : 1 ≤ τ) {θ : ℝ}
    (hlo : Real.pi / (2 * (τ : ℝ) + 1) ≤ θ) (hhi : θ < Real.pi / ((τ : ℝ) + 1)) :
    (charPoly τ (gammaBranch τ θ)).IsRoot ((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hsin_ne : Real.sin (((τ : ℝ) + 1) * θ) ≠ 0 := (sin_succ_pos_and_le hτ hlo hhi).1.ne'
  rw [Polynomial.IsRoot.def, charPoly_eval]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
    have hpow_re : ∀ k : ℕ, (((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).re =
        (rBranch τ θ) ^ k * Real.cos ((k : ℝ) * θ) := by
      intro k
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hpow_re (τ + 1), hpow_re τ]
    have hcast : ((τ + 1 : ℕ) : ℝ) = (τ : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have htrig : Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
        Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) = -Real.sin θ := by
      have h1 := Real.sin_sub ((τ : ℝ) * θ) (((τ : ℝ) + 1) * θ)
      have h2 : (τ : ℝ) * θ - ((τ : ℝ) + 1) * θ = -θ := by ring
      rw [h2, Real.sin_neg] at h1
      linarith
    have hsum0 : Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
        Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) + Real.sin θ = 0 := by linarith
    have hfactor :
        rBranch τ θ ^ (τ + 1) * Real.cos (((τ : ℝ) + 1) * θ) -
          rBranch τ θ ^ τ * Real.cos ((τ : ℝ) * θ) + gammaBranch τ θ =
        (Real.sin ((τ : ℝ) * θ) ^ τ / Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) *
          (Real.sin ((τ : ℝ) * θ) * Real.cos (((τ : ℝ) + 1) * θ) -
            Real.sin (((τ : ℝ) + 1) * θ) * Real.cos ((τ : ℝ) * θ) + Real.sin θ) := by
      unfold rBranch gammaBranch
      rw [div_pow, div_pow, pow_succ (Real.sin ((τ : ℝ) * θ)) τ,
        pow_succ (Real.sin (((τ : ℝ) + 1) * θ)) τ]
      have h1 : Real.sin ((τ : ℝ) * θ) ^ τ / Real.sin (((τ : ℝ) + 1) * θ) ^ τ =
          Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin (((τ : ℝ) + 1) * θ) /
            (Real.sin (((τ : ℝ) + 1) * θ) ^ τ * Real.sin (((τ : ℝ) + 1) * θ)) :=
        (mul_div_mul_right _ _ hsin_ne).symm
      rw [h1]
      ring
    rw [hfactor, hsum0, mul_zero]
  · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, Complex.zero_im]
    have hpow_im : ∀ k : ℕ, (((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k).im =
        (rBranch τ θ) ^ k * Real.sin ((k : ℝ) * θ) := by
      intro k
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, ← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    rw [hpow_im (τ + 1), hpow_im τ]
    have hcast : ((τ + 1 : ℕ) : ℝ) = (τ : ℝ) + 1 := by push_cast; rfl
    rw [hcast, pow_succ, mul_assoc]
    have hcancel : rBranch τ θ * Real.sin (((τ : ℝ) + 1) * θ) = Real.sin ((τ : ℝ) * θ) := by
      unfold rBranch
      exact div_mul_cancel₀ _ hsin_ne
    rw [hcancel, sub_self]

private lemma gammaBranch_at_theta0 {τ : ℕ} (hτ : 1 ≤ τ) :
    gammaBranch τ (Real.pi / (2 * (τ : ℝ) + 1)) = cmax τ := by
  unfold cmax
  let θ0 : ℝ := Real.pi / (2 * (τ : ℝ) + 1)
  have hden : 2 * (τ : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ((τ : ℝ) + 1) * θ0 = Real.pi - (τ : ℝ) * θ0 := by
    simp only [θ0]; field_simp [hden]; ring
  have hsin_eq : Real.sin (((τ : ℝ) + 1) * θ0) = Real.sin ((τ : ℝ) * θ0) := by
    rw [hsum, Real.sin_pi_sub]
  have hsin_cos : Real.sin ((τ : ℝ) * θ0) = Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    have harg : (τ : ℝ) * θ0 = Real.pi / 2 - Real.pi / (4 * (τ : ℝ) + 2) := by
      simp only [θ0]; field_simp [hden]; ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hcos_pos : 0 < Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / (4 * (τ : ℝ) + 2) := by positivity
      linarith [Real.pi_pos]
    · have h1 : (2 : ℝ) < 4 * (τ : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
        linarith
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h1
  have hdouble : Real.sin θ0 =
      2 * Real.sin (Real.pi / (4 * (τ : ℝ) + 2)) * Real.cos (Real.pi / (4 * (τ : ℝ) + 2)) := by
    have harg : θ0 = 2 * (Real.pi / (4 * (τ : ℝ) + 2)) := by
      simp only [θ0]; field_simp [hden]; ring
    rw [harg, Real.sin_two_mul]
  unfold gammaBranch
  change Real.sin ((τ : ℝ) * θ0) ^ τ * Real.sin θ0 / Real.sin (((τ : ℝ) + 1) * θ0) ^ (τ + 1) = _
  rw [hsin_eq, pow_succ, hdouble, hsin_cos]
  field_simp [hcos_pos.ne']

private lemma exists_root_branch_of_c_ge {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : cmax τ ≤ c) :
    ∃ θ : ℝ, Real.pi / (2 * (τ : ℝ) + 1) ≤ θ ∧ θ < Real.pi / ((τ : ℝ) + 1) ∧
      gammaBranch τ θ = c ∧
      (charPoly τ c).IsRoot ((rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let θ0 : ℝ := Real.pi / (2 * (τ : ℝ) + 1)
  let θmax : ℝ := Real.pi / ((τ : ℝ) + 1)
  have hθ0_lt : θ0 < θmax := by
    refine div_lt_div_of_pos_left Real.pi_pos (by positivity) ?_
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  have hlim_num : Tendsto (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ)
      (𝓝[<] θmax) (𝓝 (Real.sin ((τ : ℝ) * θmax) ^ τ * Real.sin θmax)) := by
    have hc' : Continuous (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ) := by fun_prop
    exact hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum_pos : 0 < Real.sin ((τ : ℝ) * θmax) ^ τ * Real.sin θmax := by
    have h1 : 0 < Real.sin θmax := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hlt : (1 : ℝ) < (τ : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
        linarith
      exact div_lt_self Real.pi_pos hlt
    have h2 : Real.sin ((τ : ℝ) * θmax) = Real.sin θmax := by
      have harg : (τ : ℝ) * θmax = Real.pi - θmax := by
        simp only [θmax]; field_simp [(by positivity : (0 : ℝ) < (τ : ℝ) + 1).ne']; ring
      rw [harg, Real.sin_pi_sub]
    rw [h2]
    exact mul_pos (pow_pos h1 τ) h1
  have hlim_den : Tendsto (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1))
      (𝓝[<] θmax) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc' : Continuous (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) := by fun_prop
      have hval : Real.sin (((τ : ℝ) + 1) * θmax) ^ (τ + 1) = 0 := by
        have harg : ((τ : ℝ) + 1) * θmax = Real.pi := by
          simp only [θmax]; field_simp [(by positivity : (0 : ℝ) < (τ : ℝ) + 1).ne']
        rw [harg, Real.sin_pi, zero_pow (Nat.succ_ne_zero τ)]
      have ht : Tendsto (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) (𝓝[<] θmax)
          (𝓝 (Real.sin (((τ : ℝ) + 1) * θmax) ^ (τ + 1))) :=
        (hc'.continuousAt (x := θmax)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at ht
    · filter_upwards [Ioo_mem_nhdsLT hθ0_lt] with θ hθ
      exact pow_pos (sin_succ_pos_and_le hτ hθ.1.le hθ.2).1 (τ + 1)
  have hlim_top : Tendsto (gammaBranch τ) (𝓝[<] θmax) atTop := by
    have hinv : Tendsto (fun θ => (Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1))⁻¹)
        (𝓝[<] θmax) atTop := tendsto_inv_nhdsGT_zero.comp hlim_den
    have hm := hlim_num.pos_mul_atTop hnum_pos hinv
    refine hm.congr fun θ => ?_
    simp [gammaBranch, div_eq_mul_inv]
  have hev : ∀ᶠ θ in 𝓝[<] θmax, θ ∈ Set.Ioo θ0 θmax ∧ c ≤ gammaBranch τ θ :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hθ0_lt) (hlim_top.eventually (eventually_ge_atTop c))
  obtain ⟨θ1, hθ1_mem, hθ1_ge⟩ := hev.exists
  have hcont : ContinuousOn (gammaBranch τ) (Set.Icc θ0 θ1) := by
    unfold gammaBranch
    have hc1 : Continuous (fun θ => Real.sin ((τ : ℝ) * θ) ^ τ * Real.sin θ) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow τ).mul Real.continuous_sin
    have hc2 : Continuous (fun θ => Real.sin (((τ : ℝ) + 1) * θ) ^ (τ + 1)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow (τ + 1)
    refine ContinuousOn.div hc1.continuousOn hc2.continuousOn ?_
    intro θ hθ
    exact (pow_pos (sin_succ_pos_and_le hτ hθ.1 (lt_of_le_of_lt hθ.2 hθ1_mem.2)).1 (τ + 1)).ne'
  have hc_mem : c ∈ Set.Icc (gammaBranch τ θ0) (gammaBranch τ θ1) := by
    rw [gammaBranch_at_theta0 hτ]
    exact ⟨hc, hθ1_ge⟩
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc hθ1_mem.1.le hcont hc_mem
  have hθ_lt : θ < θmax := lt_of_le_of_lt hθ_Icc.2 hθ1_mem.2
  refine ⟨θ, hθ_Icc.1, hθ_lt, hθ_eq, ?_⟩
  rw [← hθ_eq]
  exact branch_is_root hτ hθ_Icc.1 hθ_lt

private lemma exists_root_norm_ge_one_of_c_ge (τ : ℕ) {c : ℝ} (hc : cmax τ ≤ c) :
    ∃ z : ℂ, (charPoly τ c).IsRoot z ∧ 1 ≤ ‖z‖ := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hcm : cmax 0 = 2 := by unfold cmax; norm_num [Real.sin_pi_div_two]
    rw [hcm] at hc
    refine ⟨((1 - c : ℝ) : ℂ), ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, charPoly_eval]; push_cast; ring
    · rw [Complex.norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  · have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
    obtain ⟨θ, hlo, hhi, _, hroot⟩ := exists_root_branch_of_c_ge hτ hc
    have ⟨hpos, hle⟩ := sin_succ_pos_and_le hτ hlo hhi
    have hr_ge : 1 ≤ rBranch τ θ := (one_le_div hpos).mpr hle
    refine ⟨(rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), hroot, ?_⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact hr_ge

private lemma exists_root_norm_gt_one_of_c_gt {τ : ℕ} (hτ : 1 ≤ τ) {c : ℝ} (hc : cmax τ < c) :
    ∃ z : ℂ, (charPoly τ c).IsRoot z ∧ 1 < ‖z‖ := by
  obtain ⟨θ, hlo, hhi, hθ_eq, hroot⟩ := exists_root_branch_of_c_ge hτ hc.le
  have hθ_gt : Real.pi / (2 * (τ : ℝ) + 1) < θ := by
    refine lt_of_le_of_ne hlo ?_
    intro heq
    rw [← heq, gammaBranch_at_theta0 hτ] at hθ_eq
    linarith
  have hpos : 0 < Real.sin (((τ : ℝ) + 1) * θ) := (sin_succ_pos_and_le hτ hlo hhi).1
  have hlt : Real.sin (((τ : ℝ) + 1) * θ) < Real.sin ((τ : ℝ) * θ) := sin_succ_lt_of_gt hτ hθ_gt hhi
  have hr_gt : 1 < rBranch τ θ := (one_lt_div hpos).mpr hlt
  refine ⟨(rBranch τ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), hroot, ?_⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  exact hr_gt

/-! No.No.No. Section 4: Geometric Decay via Factored Shift Operator & Proof of `Goal` -/

private def applyFactors : List ℂ → (ℕ → ℂ) → (ℕ → ℂ)
  | [], u => u
  | r :: rs, u => fun n => applyFactors rs u (n + 1) - r * applyFactors rs u n

private noncomputable def evalShift (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ p.support, p.coeff k * u (n + k)

private lemma evalShift_eq_sum_of_subset {p : ℂ[X]} {s : Finset ℕ} (hs : p.support ⊆ s)
    (u : ℕ → ℂ) (n : ℕ) :
    evalShift p u n = ∑ k ∈ s, p.coeff k * u (n + k) := by
  unfold evalShift
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, zero_mul]

private lemma evalShift_one (u : ℕ → ℂ) (n : ℕ) : evalShift 1 u n = u n := by
  rw [evalShift_eq_sum_of_subset (s := {0})]
  · simp
  · intro k hk
    rw [Finset.mem_singleton]
    by_contra h0
    exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_one, h0]) hk

private lemma evalShift_add (q1 q2 : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (q1 + q2) u n = evalShift q1 u n + evalShift q2 u n := by
  let s := q1.support ∪ q2.support
  rw [evalShift_eq_sum_of_subset (s := s) (Polynomial.support_add),
      evalShift_eq_sum_of_subset (s := s) Finset.subset_union_left,
      evalShift_eq_sum_of_subset (s := s) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, add_mul]

private lemma evalShift_neg (q : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (-q) u n = -evalShift q u n := by
  have h0 : evalShift (q + (-q)) u n = 0 := by simp [evalShift]
  rw [evalShift_add] at h0
  linear_combination h0

private lemma evalShift_X_sub_C_mul (r : ℂ) (p : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    evalShift ((X - C r) * p) u n = evalShift p u (n + 1) - r * evalShift p u n := by
  rw [sub_mul, sub_eq_add_neg, evalShift_add, evalShift_neg, ← sub_eq_add_neg]
  have hXp : evalShift (X * p) u n = evalShift p u (n + 1) := by
    have hsub : (X * p).support ⊆ p.support.image (· + 1) := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk
      cases k with
      | zero => simp at hk
      | succ m =>
        rw [Polynomial.coeff_X_mul] at hk
        exact Finset.mem_image.mpr ⟨m, Polynomial.mem_support_iff.mpr hk, rfl⟩
    rw [evalShift_eq_sum_of_subset hsub, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    unfold evalShift
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_X_mul]
    have hidx : n + (k + 1) = n + 1 + k := by omega
    rw [hidx]
  have hCrp : evalShift (C r * p) u n = r * evalShift p u n := by
    have hsub : (C r * p).support ⊆ p.support := by
      intro k hk
      rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk
      exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hk)
    rw [evalShift_eq_sum_of_subset hsub]
    unfold evalShift
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, mul_assoc]
  rw [hXp, hCrp]

private lemma applyFactors_eq_evalShift (L : List ℂ) (u : ℕ → ℂ) (n : ℕ) :
    applyFactors L u n = evalShift (L.map (fun r => X - C r)).prod u n := by
  induction L generalizing n with
  | nil => simp [applyFactors, evalShift_one]
  | cons r rs ih =>
    simp only [applyFactors, List.map_cons, List.prod_cons]
    rw [evalShift_X_sub_C_mul, ih (n + 1), ih n]

private lemma evalShift_charPoly (τ : ℕ) (c : ℝ) (u : ℕ → ℂ) (n : ℕ) :
    evalShift (charPoly τ c) u n = u (n + τ + 1) - u (n + τ) + (c : ℂ) * u n := by
  unfold charPoly
  rw [sub_eq_add_neg, evalShift_add, evalShift_add, evalShift_neg]
  have hpow : ∀ k : ℕ, evalShift (X ^ k : ℂ[X]) u n = u (n + k) := by
    intro k
    rw [evalShift_eq_sum_of_subset (s := {k})]
    · simp
    · intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_X_pow, hne]) hj
  have hC : evalShift (C (c : ℂ)) u n = (c : ℂ) * u n := by
    rw [evalShift_eq_sum_of_subset (s := {0})]
    · simp
    · intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact Polynomial.notMem_support_iff.mpr (by simp [Polynomial.coeff_C, hne]) hj
  rw [hpow (τ + 1), hpow τ, hC]
  have hidx : n + (τ + 1) = n + τ + 1 := by omega
  rw [hidx]; ring

/-- 1-step polynomial-times-geometric bound: if `‖r‖ ≤ ρ` and `‖v(k+1) - r v(k)‖ ≤ C (k+1)^d ρ^k`,
then `‖v(k)‖ ≤ (‖v 0‖ + C / ρ) (k+1)^(d+1) ρ^k`. -/
private lemma geom_poly_step {r : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hr : ‖r‖ ≤ ρ) (hC : 0 ≤ C)
    {d : ℕ} {v : ℕ → ℂ} (hd : ∀ k, ‖v (k + 1) - r * v k‖ ≤ C * ((k : ℝ) + 1) ^ d * ρ ^ k) :
    ∀ k : ℕ, ‖v k‖ ≤ (‖v 0‖ + C / ρ) * ((k : ℝ) + 1) ^ (d + 1) * ρ ^ k := by
  have hdiv : ∀ k : ℕ, ‖v k‖ / ρ ^ k ≤ ‖v 0‖ + (C / ρ) * (k : ℝ) * ((k : ℝ) + 1) ^ d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : ‖v (k + 1)‖ ≤ ‖r‖ * ‖v k‖ + ‖v (k + 1) - r * v k‖ := by
        have hsp : v (k + 1) = r * v k + (v (k + 1) - r * v k) := by ring
        calc ‖v (k + 1)‖ = ‖r * v k + (v (k + 1) - r * v k)‖ := congrArg norm hsp
          _ ≤ ‖r * v k‖ + ‖v (k + 1) - r * v k‖ := norm_add_le _ _
          _ = ‖r‖ * ‖v k‖ + ‖v (k + 1) - r * v k‖ := by rw [norm_mul]
      have hρk : 0 < ρ ^ k := pow_pos hρ k
      have hρk1 : 0 < ρ ^ (k + 1) := pow_pos hρ (k + 1)
      have hstep1 : ‖v (k + 1)‖ / ρ ^ (k + 1) ≤ ‖v k‖ / ρ ^ k + (C / ρ) * ((k : ℝ) + 1) ^ d := by
        rw [div_le_iff₀ hρk1]
        have h1 : ‖r‖ * ‖v k‖ ≤ ρ * ‖v k‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
        have h2 : (‖v k‖ / ρ ^ k + C / ρ * ((k : ℝ) + 1) ^ d) * ρ ^ (k + 1) =
            ρ * ‖v k‖ + C * ((k : ℝ) + 1) ^ d * ρ ^ k := by
          rw [pow_succ']
          field_simp [hρ.ne', hρk.ne']
        linarith [hd k]
      have hpow_le : ((k : ℝ) + 1) ^ d ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ d := by
        gcongr
        linarith
      have hmono : (C / ρ) * (k : ℝ) * ((k : ℝ) + 1) ^ d + (C / ρ) * ((k : ℝ) + 1) ^ d ≤
          (C / ρ) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ d := by
        have hnn : 0 ≤ C / ρ := div_nonneg hC hρ.le
        have hfac : (C / ρ) * (k : ℝ) * ((k : ℝ) + 1) ^ d + (C / ρ) * ((k : ℝ) + 1) ^ d =
            (C / ρ) * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ d := by
          push_cast; ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
  intro k
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  have h1 := (div_le_iff₀ hρk).mp (hdiv k)
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (d + 1) := one_le_pow₀ (by linarith)
  have h2 : ‖v 0‖ ≤ ‖v 0‖ * ((k : ℝ) + 1) ^ (d + 1) := by nlinarith [norm_nonneg (v 0)]
  have h3 : (C / ρ) * (k : ℝ) * ((k : ℝ) + 1) ^ d ≤ (C / ρ) * ((k : ℝ) + 1) ^ (d + 1) := by
    rw [pow_succ']
    have hnn : 0 ≤ (C / ρ) * ((k : ℝ) + 1) ^ d := by positivity
    nlinarith
  have h4 : ‖v 0‖ + (C / ρ) * (k : ℝ) * ((k : ℝ) + 1) ^ d ≤
      (‖v 0‖ + C / ρ) * ((k : ℝ) + 1) ^ (d + 1) := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h4 hρk.le)


/-- Stronger induction: if `‖applyFactors L u k‖ ≤ C0 (k+1)^d0 ρ^k` and `∀ r ∈ L, ‖r‖ ≤ ρ`,
then `∃ C ≥ 0, ∀ k, ‖u k‖ ≤ C (k+1)^(d0 + L.length) ρ^k`. -/
private lemma geom_poly_of_applyFactors_bound (L : List ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : ∀ r ∈ L, ‖r‖ ≤ ρ) :
    ∀ (d0 : ℕ) (C0 : ℝ), 0 ≤ C0 → ∀ (u : ℕ → ℂ),
      (∀ k, ‖applyFactors L u k‖ ≤ C0 * ((k : ℝ) + 1) ^ d0 * ρ ^ k) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖u k‖ ≤ C * ((k : ℝ) + 1) ^ (d0 + L.length) * ρ ^ k := by
  induction L with
  | nil =>
    intro d0 C0 hC0 u hu
    exact ⟨C0, hC0, fun k => by simpa [applyFactors] using hu k⟩
  | cons r rs ih =>
    intro d0 C0 hC0 u hu
    have hr : ‖r‖ ≤ ρ := hL r (by simp)
    have hrs : ∀ s ∈ rs, ‖s‖ ≤ ρ := fun s hs => hL s (by simp [hs])
    have hstep := geom_poly_step hρ hr hC0 hu
    have hC1 : 0 ≤ ‖applyFactors rs u 0‖ + C0 / ρ := by positivity
    obtain ⟨C, hC, hbound⟩ := ih hrs (d0 + 1) (‖applyFactors rs u 0‖ + C0 / ρ) hC1 u hstep
    refine ⟨C, hC, fun k => ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rs.length] using hbound k

private lemma summable_w_sq_of_roots_lt_one (τ : ℕ) (c : ℝ)
    (hroots : ∀ z : ℂ, (charPoly τ c).IsRoot z → ‖z‖ < 1) :
    Summable (fun k => w τ c k ^ 2) := by
  let L : List ℂ := (charPoly τ c).roots.toList
  have hL_lt : ∀ r ∈ L, ‖r‖ < 1 := fun r hr =>
    hroots r ((Polynomial.mem_roots (charPoly_ne_zero τ c)).mp (Multiset.mem_toList.mp hr))
  -- Choose ρ ∈ (0, 1) bounding every root in L
  have hρ_exists : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r ∈ L, ‖r‖ ≤ ρ := by
    have hfin : ∀ (M : List ℂ), (∀ r ∈ M, ‖r‖ < 1) → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r ∈ M, ‖r‖ ≤ ρ := by
      intro M
      induction M with
      | nil => intro _; exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
      | cons r rs ih =>
        intro hM
        obtain ⟨ρ1, hρ1_pos, hρ1_lt, hρ1_le⟩ := ih (fun s hs => hM s (by simp [hs]))
        refine ⟨max ρ1 ‖r‖, lt_of_lt_of_le hρ1_pos (le_max_left _ _),
          max_lt hρ1_lt (hM r (by simp)), fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact le_max_right _ _
        · exact (hρ1_le s hs').trans (le_max_left _ _)
    exact hfin L hL_lt
  obtain ⟨ρ, hρ_pos, hρ_lt, hρ_le⟩ := hρ_exists
  let u : ℕ → ℂ := fun k => (w τ c k : ℂ)
  have hprod : charPoly τ c = (L.map (fun r => X - C r)).prod := by
    rw [charPoly_eq_prod_roots]
    have h1 : (L.map (fun r => X - C r)).prod =
        (((L : Multiset ℂ).map (fun r => X - C r))).prod := by simp [Multiset.prod_coe]
    rw [h1, Multiset.coe_toList]
  have happly : ∀ k, ‖applyFactors L u k‖ ≤ 0 * ((k : ℝ) + 1) ^ 0 * ρ ^ k := by
    intro k
    rw [applyFactors_eq_evalShift, ← hprod, evalShift_charPoly]
    have hrec : (w τ c (k + τ + 1) : ℂ) = (w τ c (k + τ) : ℂ) - (c : ℂ) * (w τ c k : ℂ) := by
      exact_mod_cast w_recurrence τ c k
    have h0 : u (k + τ + 1) - u (k + τ) + (c : ℂ) * u k = 0 := by
      simp only [u]; linear_combination hrec
    rw [h0, norm_zero]
    simp
  obtain ⟨C, hC, hbound⟩ := geom_poly_of_applyFactors_bound L hρ_pos hρ_le 0 0 le_rfl u happly
  -- Pick q = (1 + ρ) / 2 ∈ (ρ, 1); then ((k+1)^L.length * (ρ/q)^k) → 0 so is bounded by M
  let q : ℝ := (1 + ρ) / 2
  have hq_pos : 0 < q := by simp only [q]; linarith
  have hq_lt : q < 1 := by simp only [q]; linarith
  have hρ_lt_q : ρ < q := by simp only [q]; linarith
  have hratio_pos : 0 < ρ / q := div_pos hρ_pos hq_pos
  have hratio_lt : ρ / q < 1 := (div_lt_one hq_pos).mpr hρ_lt_q
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (0 + L.length) * (ρ / q) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (0 + L.length) hratio_pos.le hratio_lt
    -- Rewrite (k + 1)^d * r^k = r⁻¹ * (k + 1)^d * r^(k+1)
    have hshift : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (0 + L.length) * (ρ / q) ^ (k + 1))
        atTop (𝓝 0) := h1.comp (tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul (ρ / q)⁻¹
    simp only [mul_zero] at hmul
    refine hmul.congr fun k => ?_
    push_cast
    rw [pow_succ']
    field_simp [hratio_pos.ne']
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have htail : ∀ k ≥ N, w τ c k ^ 2 ≤ C ^ 2 * (q ^ 2) ^ k := by
    intro k hk
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hwk : |w τ c k| ≤ C * q ^ k := by
      have h2 := hbound k
      simp only [u, Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : ((k : ℝ) + 1) ^ (0 + L.length) * ρ ^ k =
          (((k : ℝ) + 1) ^ (0 + L.length) * (ρ / q) ^ k) * q ^ k := by
        rw [div_pow]; field_simp [hq_pos.ne']
      rw [mul_assoc, h3] at h2
      have h4 : (((k : ℝ) + 1) ^ (0 + L.length) * (ρ / q) ^ k) * q ^ k ≤ 1 * q ^ k :=
        mul_le_mul_of_nonneg_right h1.le (pow_nonneg hq_pos.le k)
      nlinarith
    have hsq : w τ c k ^ 2 = |w τ c k| ^ 2 := (sq_abs _).symm
    rw [hsq]
    have hle : |w τ c k| ^ 2 ≤ (C * q ^ k) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hwk 2
    calc |w τ c k| ^ 2 ≤ (C * q ^ k) ^ 2 := hle
      _ = C ^ 2 * (q ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hgeom : Summable (fun k : ℕ => C ^ 2 * (q ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_left (C ^ 2)
  rw [← summable_nat_add_iff N] at hgeom ⊢
  exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => htail (k + N) (Nat.le_add_left N k)) hgeom

private lemma roots_lt_one_of_summable_w_sq (τ : ℕ) (c : ℝ)
    (hsum : Summable (fun k => w τ c k ^ 2)) :
    ∀ z : ℂ, (charPoly τ c).IsRoot z → ‖z‖ < 1 := by
  have hw_sq_lim : Tendsto (fun k => w τ c k ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hw_lim : Tendsto (fun k => w τ c k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hw_sq_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hw_sq_lim (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (w τ c k), abs_nonneg (w τ c k)]
  -- Every entry of (A τ c ^ k) tends to 0
  have hA_lim : ∀ i j : Fin (τ + 1), Tendsto (fun k => (A τ c ^ k) i j) atTop (𝓝 0) := by
    intro i j
    by_cases hτ0 : τ = 0
    · subst hτ0
      fin_cases i; fin_cases j
      exact hw_lim
    · have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hτ0
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        rw [hj]
        have hev : ∀ᶠ k in atTop, (A τ c ^ k) i 0 = w τ c (k - i.val) := by
          filter_upwards [eventually_ge_atTop i.val] with k hk
          exact A_pow_row_eq_row0 hτ c i.val k i 0 rfl hk
        have hshift : Tendsto (fun k => w τ c (k - i.val)) atTop (𝓝 0) :=
          hw_lim.comp (tendsto_sub_atTop_nat i.val)
        exact hshift.congr' (hev.mono fun _ h => h.symm)
      · let s : ℕ := i.val + (τ - j.val + 1)
        have hev : ∀ᶠ k in atTop, (A τ c ^ k) i j = -c * w τ c (k - s) := by
          filter_upwards [eventually_ge_atTop s] with k hk
          rw [A_pow_row_eq_row0 hτ c i.val k i j rfl (by omega)]
          rw [A_pow_row0_col_pos hτ c (τ - j.val) (k - i.val) j (by omega) rfl (by omega)]
          congr 2; omega
        have hshift : Tendsto (fun k => -c * w τ c (k - s)) atTop (𝓝 0) := by
          simpa using (hw_lim.comp (tendsto_sub_atTop_nat s)).const_mul (-c)
        exact hshift.congr' (hev.mono fun _ h => h.symm)
  intro z hz
  have hspec : z ∈ spectrum ℂ ((A τ c).map (fun x : ℝ => (x : ℂ))) :=
    (mem_spectrum_A_iff τ c z).mpr hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.exists_mulVec_eq_zero_iff.symm] at hspec
  obtain ⟨v, hv_ne, hv0⟩ := hspec
  let M : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ := (A τ c).map (fun x : ℝ => (x : ℂ))
  have hMv : M.mulVec v = z • v := by
    have h1 : (z • (1 : Matrix _ _ ℂ)).mulVec v - M.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv0
    have h2 : (z • (1 : Matrix _ _ ℂ)).mulVec v = z • v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1).symm
  have hMpow : ∀ k : ℕ, (M ^ k).mulVec v = (z ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ', mul_comm]
  have hMpow_map : ∀ k : ℕ, M ^ k = (A τ c ^ k).map (fun x : ℝ => (x : ℂ)) := by
    intro k
    induction k with
    | zero =>
      ext i j; simp [M, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [M, Matrix.mul_apply]
  -- Pick a nonzero coordinate i0 of v
  have ⟨i0, hi0⟩ : ∃ i0 : Fin (τ + 1), v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  have hlim_coord : Tendsto (fun k => (z ^ k) * v i0) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k => ∑ j : Fin (τ + 1), ((A τ c ^ k) i0 j : ℂ) * v j)
        atTop (𝓝 0) := by
      have hterm : ∀ j : Fin (τ + 1),
          Tendsto (fun k => ((A τ c ^ k) i0 j : ℂ) * v j) atTop (𝓝 0) := by
        intro j
        have hc_lim : Tendsto (fun k => ((A τ c ^ k) i0 j : ℂ)) atTop (𝓝 0) := by
          have h0 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hA_lim i0 j)
          simpa [Function.comp_def] using h0
        simpa using hc_lim.mul_const (v j)
      have hfs : ∀ s : Finset (Fin (τ + 1)), Tendsto (fun k => ∑ j ∈ s, ((A τ c ^ k) i0 j : ℂ) * v j) atTop (𝓝 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          simpa using (hterm a).add ih
      exact hfs Finset.univ
    refine hsum_lim.congr fun k => ?_
    have h1 := congrFun (hMpow k) i0
    rw [hMpow_map k] at h1
    simpa [Matrix.mulVec, dotProduct] using h1
  have hzk_lim : Tendsto (fun k => z ^ k) atTop (𝓝 0) := by
    have h1 := hlim_coord.mul_const (v i0)⁻¹
    simp only [zero_mul] at h1
    refine h1.congr fun k => ?_
    field_simp [hi0]
  have hnorm_lim : Tendsto (fun k => ‖z‖ ^ k) atTop (𝓝 0) := by
    have h0 := (continuous_norm.tendsto (0 : ℂ)).comp hzk_lim
    simpa [Function.comp_def, norm_pow] using h0
  by_contra hge
  push Not at hge
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall (fun k => one_le_pow₀ hge))
  linarith

theorem goal_true : Goal := by
  intro τ c hc
  constructor
  · intro hsum
    have hroots := roots_lt_one_of_summable_w_sq τ c hsum
    by_contra hge
    push Not at hge
    obtain ⟨z, hz, hnorm⟩ := exists_root_norm_ge_one_of_c_ge τ hge
    exact not_le.mpr (hroots z hz) hnorm
  · intro hlt
    refine summable_w_sq_of_roots_lt_one τ c ?_
    intro z hz
    by_contra hge
    push Not at hge
    have hcontra := c_ge_cmax_of_root_norm_ge_one τ hc hz hge
    linarith

end Boundless.Problems.FL.NoiseFloorParticipation

theorem BR.solution : Boundless.Problems.FL.NoiseFloorParticipation.Goal :=
  Boundless.Problems.FL.NoiseFloorParticipation.goal_true
