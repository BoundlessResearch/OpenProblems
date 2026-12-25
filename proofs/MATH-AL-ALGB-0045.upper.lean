import Boundless.Problems.Curated.ProductFreeElevenFourteenths
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace ProductFreeElevenFourteenthsUpper

open Matrix Finset Complex
open scoped BigOperators InnerProductSpace Matrix.SpecialLinearGroup

private abbrev SL2 (p : ℕ) : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

private def upper (p : ℕ) (b : ZMod p) : SL2 p :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lower (p : ℕ) (c : ZMod p) : SL2 p :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

private def diag (p : ℕ) (a : (ZMod p)ˣ) : SL2 p :=
  ⟨!![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)], by simp [Matrix.det_fin_two]⟩

private def weyl (p : ℕ) : SL2 p :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma sl2_det_eq {p : ℕ} (x : SL2 p) :
    (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 -
      (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 * (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 1 :=
  (Matrix.det_fin_two (x : Matrix (Fin 2) (Fin 2) (ZMod p))).symm.trans x.2

private lemma upper_zero (p : ℕ) : upper p 0 = 1 := by
  apply Subtype.ext
  change !![(1 : ZMod p), 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  rw [Matrix.one_fin_two]

private lemma upper_add (p : ℕ) (b₁ b₂ : ZMod p) :
    upper p (b₁ + b₂) = upper p b₁ * upper p b₂ := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul]
  change !![1, b₁ + b₂; 0, 1] = !![1, b₁; 0, 1] * !![1, b₂; 0, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

private lemma upper_injective (p : ℕ) : Function.Injective (upper p) := by
  intro b₁ b₂ h
  have h01 := congrArg (fun x : SL2 p => (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
  simpa [upper] using h01

private lemma card_SL2_ge (p : ℕ) [NeZero p] : p ≤ Fintype.card (SL2 p) := by
  calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
    _ ≤ Fintype.card (SL2 p) := Fintype.card_le_of_injective (upper p) (upper_injective p)

private lemma card_SL2_le_cube (p : ℕ) [Fact (Nat.Prime p)] :
    Fintype.card (SL2 p) ≤ p ^ 3 := by
  let φ : SL2 p → ZMod p × ZMod p × ZMod p := fun x =>
    let M := (x : Matrix (Fin 2) (Fin 2) (ZMod p))
    if M 0 0 ≠ 0 then (M 0 0, M 0 1, M 1 0) else (0, M 0 1, M 1 1)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hx_det := sl2_det_eq x
    have hy_det := sl2_det_eq y
    have h00_eq : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
        (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 := by
      have h1 := congrArg Prod.fst hxy
      dsimp only [φ] at h1
      split_ifs at h1 with hx0 hy0 hy0 <;> simp_all
    by_cases hx0 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0
    · have hy0 : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0 := h00_eq ▸ hx0
      dsimp only [φ] at hxy
      simp only [hx0, hy0, ne_eq, not_false_eq_true, ↓reduceIte] at hxy
      have h01 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 := congrArg (fun t => t.2.1) hxy
      have h10 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 := congrArg (fun t => t.2.2) hxy
      have h11 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
        apply mul_left_cancel₀ hx0
        rw [h00_eq] at hx_det ⊢
        rw [h01, h10] at hx_det
        linear_combination hx_det - hy_det
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    · push Not at hx0
      have hy0 : (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h00_eq ▸ hx0
      dsimp only [φ] at hxy
      simp only [hx0, hy0, ne_eq, not_true_eq_false, ↓reduceIte] at hxy
      have h01 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 := congrArg (fun t => t.2.1) hxy
      have h11 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := congrArg (fun t => t.2.2) hxy
      rw [hx0, zero_mul, zero_sub] at hx_det
      rw [hy0, zero_mul, zero_sub] at hy_det
      have h01_ne : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 ≠ 0 := by
        intro hz
        rw [hz, zero_mul, neg_zero] at hx_det
        exact zero_ne_one hx_det
      have h10 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
          (y : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 := by
        apply mul_left_cancel₀ h01_ne
        rw [h01] at hx_det ⊢
        linear_combination hy_det - hx_det
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
  calc Fintype.card (SL2 p)
      ≤ Fintype.card (ZMod p × ZMod p × ZMod p) := Fintype.card_le_of_injective φ hinj
    _ = p ^ 3 := by simp [Fintype.card_prod, ZMod.card, pow_three]

private lemma diag_inv (p : ℕ) (a : (ZMod p)ˣ) : (diag p a)⁻¹ = diag p a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  change !![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)] *
    !![((a⁻¹ : (ZMod p)ˣ) : ZMod p), 0; 0, (a : ZMod p)] = !![1, 0; 0, 1]
  rw [Matrix.mul_fin_two]
  simp

private def weylInv (p : ℕ) : SL2 p :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private lemma weyl_inv (p : ℕ) : (weyl p)⁻¹ = weylInv p := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  change !![(0 : ZMod p), 1; -1, 0] * !![0, -1; 1, 0] = !![1, 0; 0, 1]
  rw [Matrix.mul_fin_two]
  simp

private lemma upper_conj_diag (p : ℕ) (a : (ZMod p)ˣ) (b : ZMod p) :
    diag p a * upper p b * (diag p a)⁻¹ = upper p ((a : ZMod p) ^ 2 * b) := by
  rw [diag_inv]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  change !![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)] * !![1, b; 0, 1] *
    !![((a⁻¹ : (ZMod p)ˣ) : ZMod p), 0; 0, (a : ZMod p)] =
    !![1, (a : ZMod p) ^ 2 * b; 0, 1]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, mul_comm, mul_left_comm]

private lemma lower_eq_conj_upper (p : ℕ) (c : ZMod p) :
    lower p c = weyl p * upper p (-c) * (weyl p)⁻¹ := by
  rw [weyl_inv]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  change !![(1 : ZMod p), 0; c, 1] =
    !![0, 1; -1, 0] * !![1, -c; 0, 1] * !![0, -1; 1, 0]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private lemma weyl_eq (p : ℕ) : weyl p = upper p 1 * lower p (-1) * upper p 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  change !![(0 : ZMod p), 1; -1, 0] = !![1, 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private lemma diag_eq (p : ℕ) (a : (ZMod p)ˣ) :
    diag p a =
      upper p (a : ZMod p) * lower p (-((a⁻¹ : (ZMod p)ˣ) : ZMod p)) *
      upper p (a : ZMod p) * (weyl p)⁻¹ := by
  rw [weyl_inv]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  change !![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)] =
    !![1, (a : ZMod p); 0, 1] * !![1, 0; -((a⁻¹ : (ZMod p)ˣ) : ZMod p), 1] *
      !![1, (a : ZMod p); 0, 1] * !![0, -1; 1, 0]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private lemma mem_subgroup_of_upper_conj (p : ℕ) [Fact (Nat.Prime p)] (K : Subgroup (SL2 p))
    (hK : ∀ g : SL2 p, ∀ b : ZMod p, g * upper p b * g⁻¹ ∈ K) :
    ∀ x : SL2 p, x ∈ K := by
  have hu : ∀ b : ZMod p, upper p b ∈ K := fun b => by simpa using hK 1 b
  have hl : ∀ c : ZMod p, lower p c ∈ K := fun c => by
    rw [lower_eq_conj_upper]
    exact hK (weyl p) (-c)
  have hw : weyl p ∈ K := by
    rw [weyl_eq]
    exact K.mul_mem (K.mul_mem (hu 1) (hl (-1))) (hu 1)
  have hd : ∀ a : (ZMod p)ˣ, diag p a ∈ K := fun a => by
    rw [diag_eq]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hu _) (hl _)) (hu _)) (K.inv_mem hw)
  have h_top_left : ∀ x : SL2 p, (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0 → x ∈ K := by
    intro x ha
    let a := (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    let b := (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
    let c := (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
    let d := (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
    have hdet : a * d - b * c = 1 := sl2_det_eq x
    let au : (ZMod p)ˣ := Units.mk0 a ha
    have hx_eq : x = lower p (c * a⁻¹) * diag p au * upper p (b * a⁻¹) := by
      apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      change (x : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        !![1, 0; c * a⁻¹, 1] * !![(au : ZMod p), 0; 0, ((au⁻¹ : (ZMod p)ˣ) : ZMod p)] *
          !![1, b * a⁻¹; 0, 1]
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [au, a]
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
          add_zero, zero_add, one_mul, au, Units.val_mk0]
        change b = a * (b * a⁻¹)
        rw [mul_comm b a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      · simp [au, a, c, ha]
      · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, one_mul,
          mul_one, au, Units.val_mk0, Units.val_inv_eq_inv_val]
        change d = c * a⁻¹ * a * (b * a⁻¹) + a⁻¹
        apply mul_left_cancel₀ ha
        rw [mul_add, mul_inv_cancel₀ ha, mul_assoc c a⁻¹ a, inv_mul_cancel₀ ha, mul_one]
        rw [show a * (c * (b * a⁻¹)) = b * c * (a * a⁻¹) by ring, mul_inv_cancel₀ ha, mul_one]
        linear_combination hdet
    rw [hx_eq]
    exact K.mul_mem (K.mul_mem (hl _) (hd au)) (hu _)
  intro x
  by_cases ha : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0
  · exact h_top_left x ha
  · push Not at ha
    have hc : (weyl p * x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0 := by
      have hdet := sl2_det_eq x
      rw [ha, zero_mul, zero_sub] at hdet
      have h10_ne : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 ≠ 0 := by
        intro hz
        rw [hz, mul_zero, neg_zero] at hdet
        exact zero_ne_one hdet
      simpa [weyl, Matrix.mul_apply, Fin.sum_univ_two] using h10_ne
    have hwx : weyl p * x ∈ K := h_top_left (weyl p * x) hc
    have : x = (weyl p)⁻¹ * (weyl p * x) := by simp
    rw [this]
    exact K.mul_mem (K.inv_mem hw) hwx

private noncomputable def omega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma omega_pow_p (p : ℕ) (hp : p ≠ 0) : omega p ^ p = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_pow_zmod_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    omega p ^ (x + y).val = omega p ^ x.val * omega p ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv : x.val + y.val = (x.val + y.val) % p + p * ((x.val + y.val) / p) :=
    (Nat.mod_add_div (x.val + y.val) p).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_p p (NeZero.ne p), one_pow, mul_one]

private lemma omega_pow_zmod_injective (p : ℕ) [NeZero p] :
    Function.Injective (fun x : ZMod p => omega p ^ x.val) := by
  intro x y hxy
  dsimp only at hxy
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [omega, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at hxy
  obtain ⟨k, hk⟩ := hxy
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : ((x.val : ℂ) - (y.val : ℂ)) / (p : ℂ) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hk
  have hdiv : ((x.val : ℂ) - (y.val : ℂ)) / (p : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi hk'
  have hsub : (x.val : ℂ) - (y.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hdiv
  have hsubZ : (x.val : ℤ) - (y.val : ℤ) = k * (p : ℤ) := by exact_mod_cast hsub
  have hxlt : x.val < p := x.val_lt
  have hylt : y.val < p := y.val_lt
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hsubZ
  have hval : x.val = y.val := by omega
  exact ZMod.val_injective p hval

private lemma sum_omega_zmod (p : ℕ) [NeZero p] (k : ZMod p) :
    ∑ t : ZMod p, omega p ^ (k * t).val = if k = 0 then (p : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [ZMod.card]
  · simp only [hk, ↓reduceIte]
    have hshift :
        omega p ^ k.val * ∑ t : ZMod p, omega p ^ (k * t).val =
          ∑ t : ZMod p, omega p ^ (k * t).val := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ZMod p,
          omega p ^ k.val * omega p ^ (k * t).val = omega p ^ (k * (t + 1)).val := by
        intro t
        rw [← omega_pow_zmod_add]
        exact congrArg (fun z : ZMod p => omega p ^ z.val) (by ring)
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hne : omega p ^ k.val ≠ 1 := by
      intro h1
      have h0 : omega p ^ (0 : ZMod p).val = 1 := by simp
      exact hk (omega_pow_zmod_injective p (h1.trans h0.symm))
    have hmul : (omega p ^ k.val - 1) * ∑ t : ZMod p, omega p ^ (k * t).val = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma card_quad_coset_ge (p : ℕ) [Fact (Nat.Prime p)] {k₀ : ZMod p} (hk₀ : k₀ ≠ 0) :
    (p - 1) / 2 ≤
      (Finset.univ.image (fun a : (ZMod p)ˣ => k₀ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2)).card := by
  let f : (ZMod p)ˣ → ZMod p := fun a => k₀ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2
  let S : Finset (ZMod p) := Finset.univ.image f
  have hfib : ∀ y ∈ S, (Finset.univ.filter (fun a : (ZMod p)ˣ => f a = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hy
    have hsub : Finset.univ.filter (fun a : (ZMod p)ˣ => f a = f a₀) ⊆ {a₀, -a₀} := by
      intro a ha
      have heq : f a = f a₀ := (Finset.mem_filter.mp ha).2
      have hsq : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 = ((a₀⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 :=
        mul_left_cancel₀ hk₀ heq
      have hfac : (((a⁻¹ : (ZMod p)ˣ) : ZMod p) - ((a₀⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          (((a⁻¹ : (ZMod p)ˣ) : ZMod p) + ((a₀⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
        linear_combination hsq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left
        have hinv_eq : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = ((a₀⁻¹ : (ZMod p)ˣ) : ZMod p) :=
          sub_eq_zero.mp h1
        exact inv_injective (Units.ext hinv_eq)
      · right
        have hinv_eq : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = -((a₀⁻¹ : (ZMod p)ˣ) : ZMod p) :=
          eq_neg_of_add_eq_zero_left h2
        have hneg_inv : (((-a₀)⁻¹ : (ZMod p)ˣ) : ZMod p) = -((a₀⁻¹ : (ZMod p)ˣ) : ZMod p) := by
          rw [inv_neg, Units.val_neg]
        have hu : a⁻¹ = (-a₀)⁻¹ := Units.ext (hinv_eq.trans hneg_inv.symm)
        exact inv_injective hu
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htot : Fintype.card (ZMod p)ˣ ≤ 2 * S.card := by
    calc Fintype.card (ZMod p)ˣ
        = (Finset.univ : Finset (ZMod p)ˣ).card := rfl
      _ = ∑ y ∈ S, (Finset.univ.filter (fun a : (ZMod p)ˣ => f a = y)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext a
            simp [S]
          · intro y₁ _ y₂ _ hne
            exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
      _ ≤ ∑ _y ∈ S, 2 := Finset.sum_le_sum hfib
      _ = 2 * S.card := by simp [Nat.mul_comm]
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [hcard_units] at htot
  change (p - 1) / 2 ≤ S.card
  omega

private noncomputable def rightTrans (p : ℕ) (g : SL2 p) :
    EuclideanSpace ℂ (SL2 p) →ₗ[ℂ] EuclideanSpace ℂ (SL2 p) where
  toFun f := WithLp.toLp 2 (fun x => f (x * g))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private lemma rightTrans_apply (p : ℕ) (g : SL2 p) (f : EuclideanSpace ℂ (SL2 p)) (x : SL2 p) :
    rightTrans p g f x = f (x * g) := rfl

private lemma rightTrans_one (p : ℕ) (f : EuclideanSpace ℂ (SL2 p)) :
    rightTrans p 1 f = f := by
  ext x
  simp [rightTrans_apply]

private lemma rightTrans_mul (p : ℕ) (g h : SL2 p) (f : EuclideanSpace ℂ (SL2 p)) :
    rightTrans p (g * h) f = rightTrans p g (rightTrans p h f) := by
  ext x
  simp [rightTrans_apply, mul_assoc]

private def zeroSumSubspace (p : ℕ) [NeZero p] : Submodule ℂ (EuclideanSpace ℂ (SL2 p)) where
  carrier := {f | ∑ x : SL2 p, f x = 0}
  add_mem' {f g} hf hg := by
    change ∑ x : SL2 p, (f x + g x) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ x : SL2 p, (c * f x) = 0
    rw [← Finset.mul_sum, hf, mul_zero]

private lemma rightTrans_mem_zeroSum (p : ℕ) [NeZero p] (g : SL2 p)
    {f : EuclideanSpace ℂ (SL2 p)} (hf : f ∈ zeroSumSubspace p) :
    rightTrans p g f ∈ zeroSumSubspace p := by
  change ∑ x : SL2 p, f (x * g) = 0
  exact (Fintype.sum_equiv (Equiv.mulRight g) (fun x => f (x * g)) (fun y => f y)
    (fun _ => rfl)).trans hf

private lemma eq_zero_of_rightTrans_fixed (p : ℕ) [NeZero p] {f : EuclideanSpace ℂ (SL2 p)}
    (hf : f ∈ zeroSumSubspace p) (hfix : ∀ g : SL2 p, rightTrans p g f = f) : f = 0 := by
  have hconst : ∀ x : SL2 p, f x = f 1 := by
    intro x
    have hx := congrArg (fun h : EuclideanSpace ℂ (SL2 p) => h 1) (hfix x)
    simpa [rightTrans_apply] using hx
  have hsum : (Fintype.card (SL2 p) : ℂ) * f 1 = 0 := by
    have h0 : ∑ x : SL2 p, f x = 0 := hf
    simp_rw [hconst] at h0
    simpa using h0
  have hcard_ne : (Fintype.card (SL2 p) : ℂ) ≠ 0 := by
    have hge := card_SL2_ge p
    have hpos : 0 < Fintype.card (SL2 p) :=
      Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne p)) hge
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hf1 : f 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hcard_ne
  ext x
  rw [hconst x, hf1]
  rfl

private lemma frobenius_finrank_ge (p : ℕ) [Fact (Nat.Prime p)]
    (W : Submodule ℂ (EuclideanSpace ℂ (SL2 p))) (hWV : W ≤ zeroSumSubspace p)
    (hW_inv : ∀ g : SL2 p, ∀ f ∈ W, rightTrans p g f ∈ W)
    (hW_ne : ∃ f ∈ W, f ≠ 0) :
    (p - 1) / 2 ≤ Module.finrank ℂ W := by
  have hex_not_fix : ∃ f ∈ W, ∃ b₀ : ZMod p, rightTrans p (upper p b₀) f ≠ f := by
    by_contra hall
    push Not at hall
    let K : Subgroup (SL2 p) :=
      { carrier := {g | ∀ f ∈ W, rightTrans p g f = f}
        mul_mem' := fun {g₁ g₂} h₁ h₂ f hf => by
          rw [rightTrans_mul, h₂ f hf, h₁ f hf]
        one_mem' := fun f _ => rightTrans_one p f
        inv_mem' := fun {g} hg f hf => by
          have h1 : rightTrans p g (rightTrans p g⁻¹ f) = rightTrans p g⁻¹ f :=
            hg _ (hW_inv g⁻¹ f hf)
          rw [← rightTrans_mul, mul_inv_cancel, rightTrans_one] at h1
          exact h1.symm }
    have hK_conj : ∀ g : SL2 p, ∀ b : ZMod p, g * upper p b * g⁻¹ ∈ K := by
      intro g b f hf
      rw [rightTrans_mul, rightTrans_mul]
      have h1 : rightTrans p (upper p b) (rightTrans p g⁻¹ f) = rightTrans p g⁻¹ f :=
        hall (rightTrans p g⁻¹ f) (hW_inv g⁻¹ f hf) b
      rw [h1, ← rightTrans_mul, mul_inv_cancel, rightTrans_one]
    have hK_all := mem_subgroup_of_upper_conj p K hK_conj
    obtain ⟨f₀, hf₀W, hf₀ne⟩ := hW_ne
    exact hf₀ne (eq_zero_of_rightTrans_fixed p (hWV hf₀W) (fun g => hK_all g f₀ hf₀W))
  obtain ⟨f, hfW, b₀, hfb₀⟩ := hex_not_fix
  let P : ZMod p → EuclideanSpace ℂ (SL2 p) := fun k =>
    ∑ t : ZMod p, (omega p ^ (-(k * t)).val) • rightTrans p (upper p t) f
  have hP_mem : ∀ k : ZMod p, P k ∈ W := fun k =>
    W.sum_mem (fun t _ => W.smul_mem _ (hW_inv (upper p t) f hfW))
  have hP_eig : ∀ k s : ZMod p,
      rightTrans p (upper p s) (P k) = (omega p ^ (k * s).val) • P k := by
    intro k s
    simp only [P, map_sum, map_smul, Finset.smul_sum, smul_smul]
    have hterm : ∀ t : ZMod p,
        (omega p ^ (-(k * t)).val) • rightTrans p (upper p s) (rightTrans p (upper p t) f) =
          (omega p ^ (-(k * ((Equiv.addLeft s t) - s))).val) •
            rightTrans p (upper p (Equiv.addLeft s t)) f := by
      intro t
      rw [← rightTrans_mul, ← upper_add]
      change (omega p ^ (-(k * t)).val) • rightTrans p (upper p (s + t)) f =
        (omega p ^ (-(k * (s + t - s))).val) • rightTrans p (upper p (s + t)) f
      rw [show -(k * t) = -(k * (s + t - s)) by ring]
    simp_rw [hterm]
    rw [Fintype.sum_equiv (Equiv.addLeft s) _
      (fun u => (omega p ^ (-(k * (u - s))).val) • rightTrans p (upper p u) f) (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
    rw [← omega_pow_zmod_add]
    congr 2
    ring
  have hP_sum : ∑ k : ZMod p, P k = (p : ℂ) • f := by
    simp only [P]
    rw [Finset.sum_comm]
    have hinner : ∀ t : ZMod p,
        ∑ k : ZMod p, (omega p ^ (-(k * t)).val) • rightTrans p (upper p t) f =
          (if t = 0 then (p : ℂ) else 0) • rightTrans p (upper p t) f := by
      intro t
      rw [← Finset.sum_smul]
      congr 1
      have heq : ∀ k : ZMod p, -(k * t) = (-t) * k := fun k => by ring
      simp_rw [heq]
      rw [sum_omega_zmod p (-t)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp [upper_zero, rightTrans_one]
    · intro t _ ht
      simp [ht]
    · intro h0
      exact (h0 (Finset.mem_univ _)).elim
  have hex_k₀ : ∃ k₀ : ZMod p, k₀ ≠ 0 ∧ P k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpf : (p : ℂ) • f = P 0 := by
      rw [← hP_sum, Finset.sum_eq_single (0 : ZMod p)]
      · intro k _ hk
        exact hall k hk
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    have hfix_pf : rightTrans p (upper p b₀) ((p : ℂ) • f) = (p : ℂ) • f := by
      rw [hpf, hP_eig 0 b₀]
      simp
    rw [map_smul] at hfix_pf
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    exact hfb₀ (smul_right_injective _ hpC hfix_pf)
  obtain ⟨k₀, hk₀_ne, hw_ne⟩ := hex_k₀
  let w : EuclideanSpace ℂ (SL2 p) := P k₀
  have hwW : w ∈ W := hP_mem k₀
  let R1W : Module.End ℂ W :=
    (rightTrans p (upper p 1)).restrict (fun x hx => hW_inv (upper p 1) x hx)
  let fquad : (ZMod p)ˣ → ZMod p := fun a => k₀ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2
  let S : Finset (ZMod p) := Finset.univ.image fquad
  have hS_ex : ∀ y : S, ∃ a : (ZMod p)ˣ, fquad a = y.1 := fun y => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp y.2
    exact ⟨a, ha⟩
  let u : S → W := fun y =>
    ⟨rightTrans p (diag p (hS_ex y).choose) w, hW_inv _ w hwW⟩
  let μ : S → ℂ := fun y => omega p ^ y.1.val
  have hμ_inj : Function.Injective μ := by
    intro y₁ y₂ h
    exact Subtype.ext (omega_pow_zmod_injective p h)
  have heig : ∀ y : S, R1W.HasEigenvector (μ y) (u y) := by
    intro y
    set a := (hS_ex y).choose
    have ha_eq : k₀ * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 = y.1 := (hS_ex y).choose_spec
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change rightTrans p (upper p 1) (rightTrans p (diag p a) w) =
        (omega p ^ y.1.val) • rightTrans p (diag p a) w
      have hcomm : upper p 1 * diag p a =
          diag p a * upper p (((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) := by
        have hconj := upper_conj_diag p a⁻¹ 1
        simp only [mul_one] at hconj
        rw [← diag_inv p a, inv_inv] at hconj
        rw [← hconj]
        group
      rw [← rightTrans_mul, hcomm, rightTrans_mul, hP_eig k₀ _, map_smul, ha_eq]
    · intro hu0
      have h0 : rightTrans p (diag p a) w = 0 := congrArg Subtype.val hu0
      have hw0 : w = 0 := by
        calc w = rightTrans p 1 w := (rightTrans_one p w).symm
          _ = rightTrans p ((diag p a)⁻¹ * diag p a) w := by simp
          _ = rightTrans p (diag p a)⁻¹ (rightTrans p (diag p a) w) := rightTrans_mul _ _ _ _
          _ = 0 := by rw [h0, map_zero]
      exact hw_ne hw0
  have hli : LinearIndependent ℂ u :=
    Module.End.eigenvectors_linearIndependent' R1W μ hμ_inj u heig
  have hcard_le : Fintype.card S ≤ Module.finrank ℂ W := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard_le
  exact (card_quad_coset_ge p hk₀_ne).trans hcard_le

private noncomputable def convOp (p : ℕ) (A : Finset (SL2 p)) :
    EuclideanSpace ℂ (SL2 p) →ₗ[ℂ] EuclideanSpace ℂ (SL2 p) where
  toFun f := WithLp.toLp 2 (fun x => ∑ a ∈ A, f (a⁻¹ * x))
  map_add' _ _ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; simp [Finset.mul_sum]

private noncomputable def convAdj (p : ℕ) (A : Finset (SL2 p)) :
    EuclideanSpace ℂ (SL2 p) →ₗ[ℂ] EuclideanSpace ℂ (SL2 p) where
  toFun f := WithLp.toLp 2 (fun x => ∑ a ∈ A, f (a * x))
  map_add' _ _ := by ext x; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; simp [Finset.mul_sum]

private lemma convOp_apply (p : ℕ) (A : Finset (SL2 p))
    (f : EuclideanSpace ℂ (SL2 p)) (x : SL2 p) :
    convOp p A f x = ∑ a ∈ A, f (a⁻¹ * x) := rfl

private lemma convAdj_apply (p : ℕ) (A : Finset (SL2 p))
    (f : EuclideanSpace ℂ (SL2 p)) (x : SL2 p) :
    convAdj p A f x = ∑ a ∈ A, f (a * x) := rfl

private lemma inner_convOp (p : ℕ) [NeZero p] (A : Finset (SL2 p))
    (f h : EuclideanSpace ℂ (SL2 p)) :
    ⟪convOp p A f, h⟫_ℂ = ⟪f, convAdj p A h⟫_ℂ := by
  simp only [PiLp.inner_apply, convOp_apply, convAdj_apply, RCLike.inner_apply, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹)
    (fun x => h x * starRingEnd ℂ (f (a⁻¹ * x)))
    (fun y => h (a * y) * starRingEnd ℂ (f y)) (fun x => ?_)
  change h x * starRingEnd ℂ (f (a⁻¹ * x)) = h (a * (a⁻¹ * x)) * starRingEnd ℂ (f (a⁻¹ * x))
  simp

private lemma inner_convAdj (p : ℕ) [NeZero p] (A : Finset (SL2 p))
    (f h : EuclideanSpace ℂ (SL2 p)) :
    ⟪convAdj p A f, h⟫_ℂ = ⟪f, convOp p A h⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_convOp, inner_conj_symm]

private lemma convOp_comm_rightTrans (p : ℕ) (A : Finset (SL2 p)) (g : SL2 p)
    (f : EuclideanSpace ℂ (SL2 p)) :
    convOp p A (rightTrans p g f) = rightTrans p g (convOp p A f) := by
  ext x
  simp [convOp_apply, rightTrans_apply, mul_assoc]

private lemma convAdj_comm_rightTrans (p : ℕ) (A : Finset (SL2 p)) (g : SL2 p)
    (f : EuclideanSpace ℂ (SL2 p)) :
    convAdj p A (rightTrans p g f) = rightTrans p g (convAdj p A f) := by
  ext x
  simp [convAdj_apply, rightTrans_apply, mul_assoc]

private lemma convOp_mem_zeroSum (p : ℕ) [NeZero p] (A : Finset (SL2 p))
    {f : EuclideanSpace ℂ (SL2 p)} (hf : f ∈ zeroSumSubspace p) :
    convOp p A f ∈ zeroSumSubspace p := by
  change ∑ x : SL2 p, ∑ a ∈ A, f (a⁻¹ * x) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  exact (Fintype.sum_equiv (Equiv.mulLeft a⁻¹) (fun x => f (a⁻¹ * x)) (fun y => f y)
    (fun _ => rfl)).trans hf

private lemma convAdj_mem_zeroSum (p : ℕ) [NeZero p] (A : Finset (SL2 p))
    {f : EuclideanSpace ℂ (SL2 p)} (hf : f ∈ zeroSumSubspace p) :
    convAdj p A f ∈ zeroSumSubspace p := by
  change ∑ x : SL2 p, ∑ a ∈ A, f (a * x) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  exact (Fintype.sum_equiv (Equiv.mulLeft a) (fun x => f (a * x)) (fun y => f y)
    (fun _ => rfl)).trans hf

private noncomputable def basisVec (p : ℕ) (y : SL2 p) : EuclideanSpace ℂ (SL2 p) :=
  WithLp.toLp 2 (fun x => if x = y then (1 : ℂ) else 0)

private lemma basisVec_apply (p : ℕ) (y x : SL2 p) :
    basisVec p y x = if x = y then (1 : ℂ) else 0 := rfl

private lemma norm_sq_convAdj_basisVec (p : ℕ) [NeZero p] (A : Finset (SL2 p)) (y : SL2 p) :
    ‖convAdj p A (basisVec p y)‖ ^ 2 = (A.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : SL2 p,
      ‖convAdj p A (basisVec p y) x‖ ^ 2 =
        if y * x⁻¹ ∈ A then (1 : ℝ) else 0 := by
    intro x
    rw [convAdj_apply]
    have hsum : ∑ a ∈ A, basisVec p y (a * x) =
        if y * x⁻¹ ∈ A then (1 : ℂ) else 0 := by
      have hsingle : ∀ a : SL2 p,
          basisVec p y (a * x) = if a = y * x⁻¹ then (1 : ℂ) else 0 := by
        intro a
        rw [basisVec_apply]
        by_cases h : a * x = y
        · have ha : a = y * x⁻¹ := by rw [← h]; group
          simp [ha]
        · have ha : a ≠ y * x⁻¹ := fun heq => h (by rw [heq]; group)
          simp only [h, ha, ↓reduceIte]
      simp_rw [hsingle]
      simp
    rw [hsum]
    split_ifs <;> simp
  simp_rw [hterm]
  have h1 : (∑ x : SL2 p, if y * x⁻¹ ∈ A then (1 : ℝ) else 0) =
      ∑ z : SL2 p, if y * z ∈ A then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.inv (SL2 p)) _ _ (fun _ => rfl)
  have h2 : (∑ z : SL2 p, if y * z ∈ A then (1 : ℝ) else 0) =
      ∑ u : SL2 p, if u ∈ A then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun _ => rfl)
  rw [h1, h2]
  simp

private lemma exists_spectral_bound (p : ℕ) [Fact (Nat.Prime p)] (A : Finset (SL2 p)) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      (((p - 1) / 2 : ℕ) : ℝ) * lam ≤ (Fintype.card (SL2 p) : ℝ) * (A.card : ℝ) ∧
      ∀ f : zeroSumSubspace p, ‖convOp p A f.1‖ ^ 2 ≤ lam * ‖f.1‖ ^ 2 := by
  let H_full : EuclideanSpace ℂ (SL2 p) →ₗ[ℂ] EuclideanSpace ℂ (SL2 p) :=
    (convAdj p A).comp (convOp p A)
  have hH_mem : ∀ f ∈ zeroSumSubspace p, H_full f ∈ zeroSumSubspace p := fun f hf =>
    convAdj_mem_zeroSum p A (convOp_mem_zeroSum p A hf)
  let H : zeroSumSubspace p →ₗ[ℂ] zeroSumSubspace p := H_full.restrict hH_mem
  have hH_sym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(zeroSumSubspace p)) H := by
    intro f h
    change ⟪H_full f.1, h.1⟫_ℂ = ⟪f.1, H_full h.1⟫_ℂ
    simp only [H_full, LinearMap.comp_apply]
    rw [inner_convAdj, inner_convOp]
  have hH_nonneg : ∀ f : zeroSumSubspace p, ⟪H f, f⟫_ℂ = ((‖convOp p A f.1‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    change ⟪H_full f.1, f.1⟫_ℂ = _
    simp only [H_full, LinearMap.comp_apply]
    rw [inner_convAdj, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  let d : ℕ := Module.finrank ℂ (zeroSumSubspace p)
  have hd_pos : 0 < d := by
    have hv_ne : ∃ v : zeroSumSubspace p, v ≠ 0 := by
      let u1 := upper p 1
      have hu1_ne : u1 ≠ 1 := by
        intro h
        have h01 := congrArg (fun x : SL2 p => (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
        simp [u1, upper] at h01
      let v0 : EuclideanSpace ℂ (SL2 p) := basisVec p u1 - basisVec p 1
      have hv0_mem : v0 ∈ zeroSumSubspace p := by
        change ∑ x : SL2 p, (basisVec p u1 x - basisVec p 1 x) = 0
        rw [Finset.sum_sub_distrib]
        simp [basisVec_apply]
      refine ⟨⟨v0, hv0_mem⟩, ?_⟩
      intro hv0
      have h1 := congrArg (fun z : zeroSumSubspace p => z.1 u1) hv0
      simp [v0, basisVec_apply, hu1_ne] at h1
    obtain ⟨v, hv⟩ := hv_ne
    have : Nontrivial (zeroSumSubspace p) := ⟨⟨v, 0, hv⟩⟩
    exact Module.finrank_pos
  let b := hH_sym.eigenvectorBasis (rfl : Module.finrank ℂ (zeroSumSubspace p) = d)
  let ev := hH_sym.eigenvalues (rfl : Module.finrank ℂ (zeroSumSubspace p) = d)
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let lam : ℝ := ev i₀
  have hev_le : ∀ i : Fin d, ev i ≤ lam := fun i =>
    hH_sym.eigenvalues_antitone rfl (Nat.zero_le i.val)
  have hev_eq_norm : ∀ i : Fin d, ev i = ‖convOp p A (b i).1‖ ^ 2 := by
    intro i
    have heig : H (b i) = (ev i : ℂ) • b i := hH_sym.apply_eigenvectorBasis rfl i
    have h1 : ⟪H (b i), b i⟫_ℂ = (ev i : ℂ) := by
      rw [heig]
      change ⟪(ev i : ℂ) • (b i).1, (b i).1⟫_ℂ = (ev i : ℂ)
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      have hbi : ‖(b i).1‖ = 1 := b.orthonormal.1 i
      rw [hbi]
      simp [Complex.conj_ofReal]
    rw [hH_nonneg (b i)] at h1
    exact_mod_cast h1.symm
  have hev_nonneg : ∀ i : Fin d, 0 ≤ ev i := fun i => by
    rw [hev_eq_norm i]
    positivity
  have hlam_nonneg : 0 ≤ lam := hev_nonneg i₀
  let E_eig : Submodule ℂ (zeroSumSubspace p) := Module.End.eigenspace H (lam : ℂ)
  let W : Submodule ℂ (EuclideanSpace ℂ (SL2 p)) := E_eig.map (zeroSumSubspace p).subtype
  have hWV : W ≤ zeroSumSubspace p := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.2
  have hW_inv : ∀ g : SL2 p, ∀ f ∈ W, rightTrans p g f ∈ W := by
    intro g f hf
    obtain ⟨y, hyE, rfl⟩ := Submodule.mem_map.mp hf
    refine Submodule.mem_map.mpr ⟨⟨rightTrans p g y.1, rightTrans_mem_zeroSum p g y.2⟩, ?_, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hyE ⊢
    apply Subtype.ext
    have hy' : H_full y.1 = (lam : ℂ) • y.1 := congrArg Subtype.val hyE
    change H_full (rightTrans p g y.1) = (lam : ℂ) • rightTrans p g y.1
    simp only [H_full, LinearMap.comp_apply] at hy' ⊢
    rw [convOp_comm_rightTrans, convAdj_comm_rightTrans, hy', map_smul]
  have hW_ne : ∃ f ∈ W, f ≠ 0 := by
    have hb0_eig : b i₀ ∈ E_eig := (hH_sym.hasEigenvector_eigenvectorBasis rfl i₀).1
    have hb0_ne : b i₀ ≠ 0 := (hH_sym.hasEigenvector_eigenvectorBasis rfl i₀).2
    exact ⟨(b i₀).1, Submodule.mem_map.mpr ⟨b i₀, hb0_eig, rfl⟩,
      fun h0 => hb0_ne (Subtype.ext h0)⟩
  have hW_rank : (p - 1) / 2 ≤ Module.finrank ℂ W :=
    frobenius_finrank_ge p W hWV hW_inv hW_ne
  have hE_rank_eq : Module.finrank ℂ W = Module.finrank ℂ E_eig :=
    (Submodule.equivMapOfInjective (zeroSumSubspace p).subtype
      (zeroSumSubspace p).injective_subtype E_eig).finrank_eq.symm
  have hmult : (p - 1) / 2 ≤ (Finset.univ.filter (fun i : Fin d => ev i = lam)).card := by
    have hcf := hH_sym.card_filter_eigenvalues_eq
      (rfl : Module.finrank ℂ (zeroSumSubspace p) = d) (lam : ℂ)
    have hfilt : Finset.univ.filter (fun i : Fin d => (ev i : ℂ) = (lam : ℂ)) =
        Finset.univ.filter (fun i : Fin d => ev i = lam) := by
      ext i
      simp [Complex.ofReal_inj]
    have hcard_eq : (Finset.univ.filter (fun i : Fin d => ev i = lam)).card =
        Module.finrank ℂ E_eig := by
      rw [← hfilt]
      exact hcf
    omega
  have hsum_ev_le : ∑ i : Fin d, ev i ≤ (Fintype.card (SL2 p) : ℝ) * (A.card : ℝ) := by
    have hb_orth : Orthonormal ℂ (fun i : Fin d => (b i).1) := by
      refine ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
    have hcoord : ∀ i : Fin d,
        ev i = ∑ y : SL2 p, ‖⟪(b i).1, convAdj p A (basisVec p y)⟫_ℂ‖ ^ 2 := by
      intro i
      rw [hev_eq_norm i, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hy_inner : ⟪basisVec p y, convOp p A (b i).1⟫_ℂ = convOp p A (b i).1 y := by
        simp [PiLp.inner_apply, basisVec_apply]
      rw [← hy_inner, ← norm_inner_symm, inner_convOp]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    calc ∑ y : SL2 p, ∑ i : Fin d, ‖⟪(b i).1, convAdj p A (basisVec p y)⟫_ℂ‖ ^ 2
        ≤ ∑ y : SL2 p, ‖convAdj p A (basisVec p y)‖ ^ 2 :=
          Finset.sum_le_sum (fun y _ => hb_orth.sum_inner_products_le _)
      _ = ∑ _y : SL2 p, (A.card : ℝ) :=
          Finset.sum_congr rfl (fun y _ => norm_sq_convAdj_basisVec p A y)
      _ = (Fintype.card (SL2 p) : ℝ) * (A.card : ℝ) := by simp
  have hlam_bound : (((p - 1) / 2 : ℕ) : ℝ) * lam ≤ (Fintype.card (SL2 p) : ℝ) * (A.card : ℝ) := by
    have h1 : (((p - 1) / 2 : ℕ) : ℝ) * lam ≤
        ((Finset.univ.filter (fun i : Fin d => ev i = lam)).card : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmult) hlam_nonneg
    have h2 : ((Finset.univ.filter (fun i : Fin d => ev i = lam)).card : ℝ) * lam =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => ev i = lam), ev i := by
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ev i = lam), ev i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin d => ev i = lam), lam :=
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ev i = lam), ev i ≤
        ∑ i : Fin d, ev i :=
      Finset.sum_le_univ_sum_of_nonneg hev_nonneg
    exact h1.trans (h2.le.trans (h3.trans hsum_ev_le))
  refine ⟨lam, hlam_nonneg, hlam_bound, fun f => ?_⟩
  have hf_exp : f = ∑ i : Fin d, (b.repr f i) • b i := (b.sum_repr f).symm
  have hHf : H f = ∑ i : Fin d, ((ev i : ℂ) * b.repr f i) • b i := by
    conv_lhs => rw [hf_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hH_sym.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
    rfl
  have hinner : ⟪H f, f⟫_ℂ = ∑ i : Fin d, ((ev i * ‖b.repr f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hHf, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change ⟪((ev i : ℂ) * b.repr f i) • (b i).1, f.1⟫_ℂ = _
    rw [inner_smul_left]
    have hrepr : b.repr f i = ⟪(b i).1, f.1⟫_ℂ := b.repr_apply_apply f i
    rw [hrepr, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
    push_cast
    rfl
  have hnorm_f : ‖f.1‖ ^ 2 = ∑ i : Fin d, ‖b.repr f i‖ ^ 2 := by
    have h1 : ‖f‖ = ‖b.repr f‖ := (b.repr.norm_map f).symm
    rw [show ‖f.1‖ = ‖f‖ from rfl, h1, EuclideanSpace.norm_sq_eq]
  have hre : ‖convOp p A f.1‖ ^ 2 = ∑ i : Fin d, ev i * ‖b.repr f i‖ ^ 2 := by
    have h := congrArg Complex.re ((hH_nonneg f).symm.trans hinner)
    simpa only [Complex.ofReal_re, Complex.re_sum] using h
  rw [hre, hnorm_f, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hev_le i) (sq_nonneg _))

private lemma sl2_productFree_bound (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (A : Finset (SL2 p))
    (hpf : Boundless.Problems.Curated.ProductFreeElevenFourteenths.ProductFree A) :
    (A.card : ℝ) ≤ 2 * (Fintype.card (SL2 p) : ℝ) ^ ((8 : ℝ) / 9) := by
  by_cases hA0 : A.card = 0
  · rw [hA0]
    positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
  let G := SL2 p
  obtain ⟨lam, hlam_nonneg, hlam_bound, hrayleigh⟩ := exists_spectral_bound p A
  let indA : EuclideanSpace ℂ G := WithLp.toLp 2 (fun x => if x ∈ A then (1 : ℂ) else 0)
  let onesG : EuclideanSpace ℂ G := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have hge : p ≤ Fintype.card G := card_SL2_ge p
    have : 0 < Fintype.card G := Nat.lt_of_lt_of_le (by omega : 0 < p) hge
    exact Nat.cast_pos.mpr this
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hG_pos.ne'
  let mu : ℂ := (A.card : ℂ) / (Fintype.card G : ℂ)
  let f₀_raw : EuclideanSpace ℂ G := indA - mu • onesG
  have hf₀_mem : f₀_raw ∈ zeroSumSubspace p := by
    change ∑ x : G, ((if x ∈ A then (1 : ℂ) else 0) - mu * 1) = 0
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, mu]
    field_simp [hG_ne]
    ring
  let f₀ : zeroSumSubspace p := ⟨f₀_raw, hf₀_mem⟩
  have hnorm_indA : ‖indA‖ ^ 2 = (A.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : G, ‖indA x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x => by
      change ‖if x ∈ A then (1 : ℂ) else 0‖ ^ 2 = _
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hnorm_f₀ : ‖f₀.1‖ ^ 2 ≤ (A.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    let μR : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)
    have hterm : ∀ x : G,
        ‖f₀.1 x‖ ^ 2 = ((if x ∈ A then (1 : ℝ) else 0) - μR) ^ 2 := fun x => by
      change ‖(if x ∈ A then (1 : ℂ) else 0) - mu * 1‖ ^ 2 = _
      have hcast : (if x ∈ A then (1 : ℂ) else 0) - mu * 1 =
          (((if x ∈ A then (1 : ℝ) else 0) - μR : ℝ) : ℂ) := by
        simp only [mu, μR, mul_one]
        split_ifs <;> push_cast <;> rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    have hexpand : ∑ x : G, ((if x ∈ A then (1 : ℝ) else 0) - μR) ^ 2 =
        (A.card : ℝ) - (A.card : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
      have hsq : ∀ x : G,
          ((if x ∈ A then (1 : ℝ) else 0) - μR) ^ 2 =
            (if x ∈ A then (1 : ℝ) else 0) - 2 * μR * (if x ∈ A then (1 : ℝ) else 0) + μR ^ 2 := by
        intro x
        split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, μR]
      field_simp [hG_pos.ne']
      ring
    rw [hexpand]
    have hnonneg : 0 ≤ (A.card : ℝ) ^ 2 / (Fintype.card G : ℝ) := by positivity
    linarith
  have hinner_indA : ⟪convOp p A indA, indA⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply, convOp_apply, RCLike.inner_apply]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx : x ∈ A
    · have hzero : ∑ a ∈ A, indA (a⁻¹ * x) = 0 := by
        refine Finset.sum_eq_zero (fun a ha => ?_)
        have hnot : a⁻¹ * x ∉ A := by
          intro hmem
          have hprod : a * (a⁻¹ * x) ∈ A := by simpa using hx
          exact hpf a ha (a⁻¹ * x) hmem hprod
        change (if a⁻¹ * x ∈ A then (1 : ℂ) else 0) = 0
        simp [hnot]
      rw [hzero, map_zero, mul_zero]
    · change (if x ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ _ = 0
      simp [hx]
  have hinner_ones : ⟪convOp p A onesG, indA⟫_ℂ = ((A.card : ℂ) ^ 2) := by
    simp only [PiLp.inner_apply, convOp_apply, RCLike.inner_apply]
    have hterm : ∀ x : G,
        indA x * starRingEnd ℂ (∑ a ∈ A, onesG (a⁻¹ * x)) =
          if x ∈ A then (A.card : ℂ) else 0 := fun x => by
      have h1 : ∑ a ∈ A, onesG (a⁻¹ * x) = (A.card : ℂ) := by
        change ∑ _a ∈ A, (1 : ℂ) = (A.card : ℂ)
        simp
      rw [h1, map_natCast]
      change (if x ∈ A then (1 : ℂ) else 0) * (A.card : ℂ) = _
      split_ifs <;> simp
    simp_rw [hterm]
    simp [sq]
  have hinner_f₀ : ⟪convOp p A f₀.1, indA⟫_ℂ = -((A.card : ℂ) ^ 3 / (Fintype.card G : ℂ)) := by
    change ⟪convOp p A (indA - mu • onesG), indA⟫_ℂ = _
    rw [map_sub, map_smul, inner_sub_left, inner_smul_left, hinner_indA, hinner_ones]
    have hmu_conj : starRingEnd ℂ mu = mu := by simp [mu]
    rw [hmu_conj]
    simp only [mu]
    ring
  have hcs : ((A.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤ lam * (A.card : ℝ) ^ 2 := by
    have hnorm_in : ‖⟪convOp p A f₀.1, indA⟫_ℂ‖ = (A.card : ℝ) ^ 3 / (Fintype.card G : ℝ) := by
      rw [hinner_f₀, norm_neg, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (convOp p A f₀.1) indA
    rw [hnorm_in] at h1
    have hsq : ((A.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤
        ‖convOp p A f₀.1‖ ^ 2 * ‖indA‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 2
    calc ((A.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2
        ≤ ‖convOp p A f₀.1‖ ^ 2 * ‖indA‖ ^ 2 := hsq
      _ ≤ (lam * ‖f₀.1‖ ^ 2) * (A.card : ℝ) := by
          rw [hnorm_indA]
          exact mul_le_mul_of_nonneg_right (hrayleigh f₀) hA_pos.le
      _ ≤ (lam * (A.card : ℝ)) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_f₀ hlam_nonneg) hA_pos.le
      _ = lam * (A.card : ℝ) ^ 2 := by ring
  have hp_third : (p : ℝ) / 3 ≤ (((p - 1) / 2 : ℕ) : ℝ) := by
    have hnat : p ≤ 3 * ((p - 1) / 2) := by omega
    have hreal : (p : ℝ) ≤ 3 * (((p - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hA_cube : (A.card : ℝ) ^ 3 * (p : ℝ) ≤ 3 * (Fintype.card G : ℝ) ^ 3 := by
    have hm1 : (((p - 1) / 2 : ℕ) : ℝ) * ((A.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤
        (((p - 1) / 2 : ℕ) : ℝ) * (lam * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
    have hm2 : (((p - 1) / 2 : ℕ) : ℝ) * (lam * (A.card : ℝ) ^ 2) ≤
        ((Fintype.card G : ℝ) * (A.card : ℝ)) * (A.card : ℝ) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlam_bound (sq_nonneg _)
    have hcomb := hm1.trans hm2
    have hcancel : (((p - 1) / 2 : ℕ) : ℝ) * (A.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
      have hpos3 : (0 : ℝ) < (A.card : ℝ) ^ 3 := by positivity
      have hposG2 : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by positivity
      have hmul : (((p - 1) / 2 : ℕ) : ℝ) * (A.card : ℝ) ^ 6 ≤
          (Fintype.card G : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := by
        have h' : (((p - 1) / 2 : ℕ) : ℝ) * (A.card : ℝ) ^ 6 / (Fintype.card G : ℝ) ^ 2 ≤
            (Fintype.card G : ℝ) * (A.card : ℝ) ^ 3 := by
          convert hcomb using 1 <;> ring
        exact (div_le_iff₀ hposG2).mp h' |>.trans_eq (by ring)
      nlinarith
    have hstep : ((p : ℝ) / 3) * (A.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right hp_third (by positivity)).trans hcancel
    linarith
  have hp_ge_cbrt : (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
    have hG_le : (Fintype.card G : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast card_SL2_le_cube p
    have h1 := Real.rpow_le_rpow hG_pos.le hG_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    calc (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := h1
      _ = (p : ℝ) ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos]
          norm_num
      _ = (p : ℝ) := by norm_num
  have hA3_le : (A.card : ℝ) ^ 3 ≤ (2 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 9)) ^ 3 := by
    have h1 : (A.card : ℝ) ^ 3 * (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3) ≤
        3 * (Fintype.card G : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_left hp_ge_cbrt (by positivity)).trans hA_cube
    have h2 : (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 3) =
        (Fintype.card G : ℝ) ^ 3 := by
      rw [← Real.rpow_add hG_pos]
      norm_num
    have h3 : (A.card : ℝ) ^ 3 ≤ 3 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 3) := by
      have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hG_pos _
      nlinarith
    have h4 : (2 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 9)) ^ 3 =
        8 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 3) := by
      rw [mul_pow]
      have hpow : ((Fintype.card G : ℝ) ^ ((8 : ℝ) / 9)) ^ (3 : ℕ) =
          (Fintype.card G : ℝ) ^ ((8 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le]
        norm_num
      rw [hpow]
      norm_num
    rw [h4]
    have hG83_nonneg : 0 ≤ (Fintype.card G : ℝ) ^ ((8 : ℝ) / 3) := by positivity
    linarith
  have h_rhs_nonneg : 0 ≤ 2 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 9) := by positivity
  by_contra hlt
  push Not at hlt
  have hpow_lt : (2 * (Fintype.card G : ℝ) ^ ((8 : ℝ) / 9)) ^ 3 < (A.card : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hlt h_rhs_nonneg (by norm_num)
  linarith

end ProductFreeElevenFourteenthsUpper

theorem BR.solution : Boundless.Problems.Curated.ProductFreeElevenFourteenths.Upper := by
  refine ⟨2, by norm_num, fun N => ?_⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 5 N)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp5 : 5 ≤ p := (le_max_left 5 N).trans hp_ge
  have hpN : N ≤ p := (le_max_right 5 N).trans hp_ge
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) (ZMod p), inferInstance, inferInstance,
    hpN.trans (ProductFreeElevenFourteenthsUpper.card_SL2_ge p),
    fun A hpf => ProductFreeElevenFourteenthsUpper.sl2_productFree_bound p hp5 A hpf⟩
