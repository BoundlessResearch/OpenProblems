import Boundless.Problems.Curated.SingleShuffleSpectralNorm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

open Boundless.Problems.Curated.SingleShuffleSpectralNorm
open Equiv Matrix

namespace SSRS

theorem sum_perm_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Perm (Fin (n+1)) → M) :
    ∑ σ, f σ = ∑ p : Fin (n+1), ∑ e : Perm (Fin n), f (Perm.decomposeFin.symm (p, e)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv Perm.decomposeFin.symm _ _ (fun _ => rfl)).symm

theorem sum_perm_four_aux {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ σ : Perm (Fin 4), f (σ 0) (σ (Fin.succ 0)) (σ (Fin.succ (Fin.succ 0)))
        (σ (Fin.succ (Fin.succ (Fin.succ 0)))) =
      f 0 1 2 3 + f 0 1 3 2 + f 0 2 1 3 + f 0 2 3 1 + f 0 3 1 2 + f 0 3 2 1 +
      f 1 0 2 3 + f 1 0 3 2 + f 1 2 0 3 + f 1 2 3 0 + f 1 3 0 2 + f 1 3 2 0 +
      f 2 0 1 3 + f 2 0 3 1 + f 2 1 0 3 + f 2 1 3 0 + f 2 3 0 1 + f 2 3 1 0 +
      f 3 0 1 2 + f 3 0 2 1 + f 3 1 0 2 + f 3 1 2 0 + f 3 2 0 1 + f 3 2 1 0 := by
  simp only [sum_perm_succ (n := 3), sum_perm_succ (n := 2), sum_perm_succ (n := 1),
    sum_perm_succ (n := 0), Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.sum_unique,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  simp [Equiv.swap_apply_def, Fin.ext_iff]
  abel

theorem sum_perm_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ σ : Perm (Fin 4), f (σ 0) (σ 1) (σ 2) (σ 3) =
      f 0 1 2 3 + f 0 1 3 2 + f 0 2 1 3 + f 0 2 3 1 + f 0 3 1 2 + f 0 3 2 1 +
      f 1 0 2 3 + f 1 0 3 2 + f 1 2 0 3 + f 1 2 3 0 + f 1 3 0 2 + f 1 3 2 0 +
      f 2 0 1 3 + f 2 0 3 1 + f 2 1 0 3 + f 2 1 3 0 + f 2 3 0 1 + f 2 3 1 0 +
      f 3 0 1 2 + f 3 0 2 1 + f 3 1 0 2 + f 3 1 2 0 + f 3 2 0 1 + f 3 2 1 0 :=
  sum_perm_four_aux f

theorem permProd_four {d : ℕ} (A : Fin 4 → Mat d) (σ : Perm (Fin 4)) :
    permProd A σ = A (σ 0) * (A (σ 1) * (A (σ 2) * A (σ 3))) := by
  simp [permProd, List.ofFn_succ]

/-- The four test matrices `B_i ⊗ B_i`, `B_i = q I + (1-q) u_i u_iᵀ`, `u_i` at angles `0, π/4, π/2, 3π/4`. -/
noncomputable def M0 (q : ℝ) : Mat 4 := !![1, 0, 0, 0; 0, q, 0, 0; 0, 0, q, 0; 0, 0, 0, q ^ 2]
noncomputable def M2 (q : ℝ) : Mat 4 := !![q ^ 2, 0, 0, 0; 0, q, 0, 0; 0, 0, q, 0; 0, 0, 0, 1]
noncomputable def M1 (q : ℝ) : Mat 4 :=
  let a := (1 + q) ^ 2 / 4; let b := (1 - q ^ 2) / 4; let c := (1 - q) ^ 2 / 4
  !![a, b, b, c; b, a, c, b; b, c, a, b; c, b, b, a]
noncomputable def M3 (q : ℝ) : Mat 4 :=
  let a := (1 + q) ^ 2 / 4; let b := (1 - q ^ 2) / 4; let c := (1 - q) ^ 2 / 4
  !![a, -b, -b, c; -b, a, c, -b; -b, c, a, -b; c, -b, -b, a]
noncomputable def Aq (q : ℝ) : Fin 4 → Mat 4 := ![M0 q, M1 q, M2 q, M3 q]

/-- Explicit `R` in terms of its eigenvalues `ρ` (on `(1,0,0,1)`), `m` (on `(1,0,0,-1)`, `(0,1,1,0)`)
and `a` (on `(0,1,-1,0)`). -/
noncomputable def Rgen (ρ m a : ℝ) : Mat 4 :=
  !![(ρ + m) / 2, 0, 0, (ρ - m) / 2; 0, (m + a) / 2, (m - a) / 2, 0;
     0, (m - a) / 2, (m + a) / 2, 0; (ρ - m) / 2, 0, 0, (ρ + m) / 2]

noncomputable def rho (q : ℝ) : ℝ :=
  q^8/48 - q^7/12 + q^6/12 + q^5/12 + 19*q^4/24 + q^3/12 + q^2/12 - q/12 + 1/48
noncomputable def mu (q : ℝ) : ℝ :=
  -q^7/24 + q^6/12 + q^5/24 + 5*q^4/6 + q^3/24 + q^2/12 - q/24

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem sum_permProd (q : ℝ) :
    ∑ σ : Perm (Fin 4), permProd (Aq q) σ = (24 : ℝ) • Rgen (rho q) (mu q) (q ^ 4) := by
  simp only [permProd_four]
  rw [sum_perm_four (fun a b c d => Aq q a * (Aq q b * (Aq q c * Aq q d)))]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, smul_eq_mul] <;>
    simp only [Aq, M0, M1, M2, M3, Rgen, rho, mu, Matrix.of_apply, Matrix.cons_val, mul_zero,
      zero_mul, add_zero, zero_add, Fin.isValue] <;> ring

noncomputable def lss (q : ℝ) : ℝ :=
  q^16/768 - q^15/64 + q^14/16 - 17*q^13/192 + q^12/64 + 5*q^11/192 + q^10/48 + 5*q^9/64
    + 307*q^8/384 + 5*q^7/64 + q^6/48 + 5*q^5/192 + q^4/64 - 17*q^3/192 + q^2/16 - q/64 + 1/768

theorem fact4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]

theorem wRS_eq (q : ℝ) : wRS 2 (Aq q) = Rgen (rho q) (mu q) (q ^ 4) ^ 2 := by
  unfold wRS
  rw [sum_permProd, fact4, smul_smul]
  norm_num

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem wSS_corner (q : ℝ) :
    wSS 2 (Aq q) 0 0 + wSS 2 (Aq q) 0 3 + wSS 2 (Aq q) 3 0 + wSS 2 (Aq q) 3 3 = 2 * lss q := by
  unfold wSS
  rw [fact4]
  simp only [permProd_four]
  rw [sum_perm_four (fun a b c d => (Aq q a * (Aq q b * (Aq q c * Aq q d))) ^ 2)]
  simp only [pow_two, Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_four, smul_eq_mul]
  simp only [Aq, M0, M1, M2, M3, lss, Matrix.of_apply, Matrix.cons_val, mul_zero,
    zero_mul, add_zero, zero_add, Fin.isValue]
  ring

theorem rs_bound (ρ m a : ℝ) (hm : m ^ 2 ≤ ρ ^ 2) (ha : a ^ 2 ≤ ρ ^ 2) (v : Fin 4 → ℝ) :
    sqNorm (Rgen ρ m a ^ 2 *ᵥ v) ≤ ρ ^ 4 * sqNorm v := by
  rw [pow_two, ← Matrix.mulVec_mulVec]
  have hm4 : m ^ 4 ≤ ρ ^ 4 := by nlinarith [sq_nonneg m, sq_nonneg ρ]
  have ha4 : a ^ 4 ≤ ρ ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg ρ]
  have key : ρ ^ 4 * sqNorm v - sqNorm (Rgen ρ m a *ᵥ (Rgen ρ m a *ᵥ v)) =
      2 * ((ρ ^ 4 - m ^ 4) * (((v 0 - v 3) / 2) ^ 2 + ((v 1 + v 2) / 2) ^ 2)
        + (ρ ^ 4 - a ^ 4) * ((v 1 - v 2) / 2) ^ 2) := by
    simp only [sqNorm, Rgen, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val, Fin.isValue]
    ring
  have : 0 ≤ 2 * ((ρ ^ 4 - m ^ 4) * (((v 0 - v 3) / 2) ^ 2 + ((v 1 + v 2) / 2) ^ 2)
        + (ρ ^ 4 - a ^ 4) * ((v 1 - v 2) / 2) ^ 2) := by
    have h1 : 0 ≤ ρ ^ 4 - m ^ 4 := by linarith
    have h2 : 0 ≤ ρ ^ 4 - a ^ 4 := by linarith
    positivity
  linarith

theorem cauchy4 (u w : Fin 4 → ℝ) : (u ⬝ᵥ w) ^ 2 ≤ sqNorm u * sqNorm w := by
  have key : sqNorm u * sqNorm w - (u ⬝ᵥ w) ^ 2 =
      (u 0 * w 1 - u 1 * w 0) ^ 2 + (u 0 * w 2 - u 2 * w 0) ^ 2 + (u 0 * w 3 - u 3 * w 0) ^ 2 +
      (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 1 * w 3 - u 3 * w 1) ^ 2 + (u 2 * w 3 - u 3 * w 2) ^ 2 := by
    simp only [sqNorm, dotProduct, Fin.sum_univ_four]
    ring
  have : 0 ≤ (u 0 * w 1 - u 1 * w 0) ^ 2 + (u 0 * w 2 - u 2 * w 0) ^ 2 + (u 0 * w 3 - u 3 * w 0) ^ 2 +
      (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 1 * w 3 - u 3 * w 1) ^ 2 + (u 2 * w 3 - u 3 * w 2) ^ 2 := by
    positivity
  linarith

/-- Polynomial sign facts on `3/4 ≤ q < 1`, written with `t = 1 - q ∈ (0, 1/4]`. -/
theorem poly_facts (q : ℝ) (h1 : 3 / 4 ≤ q) (h2 : q < 1) :
    mu q ^ 2 ≤ rho q ^ 2 ∧ (q ^ 4) ^ 2 ≤ rho q ^ 2 ∧ 0 ≤ rho q ∧ rho q ^ 2 < lss q := by
  set t := 1 - q with ht
  have hq : q = 1 - t := by rw [ht]; ring
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1 / 4 := by linarith
  have ht4 : t ^ 4 ≤ 1 / 256 := by
    calc t ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ t0.le t1 4
      _ = 1 / 256 := by norm_num
  have ht6 : t ^ 6 ≤ 1 / 4096 := by
    calc t ^ 6 ≤ (1 / 4) ^ 6 := pow_le_pow_left₀ t0.le t1 6
      _ = 1 / 4096 := by norm_num
  have ht7 : t ^ 7 ≤ 1 / 16384 := by
    calc t ^ 7 ≤ (1 / 4) ^ 7 := pow_le_pow_left₀ t0.le t1 7
      _ = 1 / 16384 := by norm_num
  have hs4 : (81 / 256 : ℝ) ≤ (1 - t) ^ 4 := by
    calc (81 / 256 : ℝ) = (3 / 4) ^ 4 := by norm_num
      _ ≤ (1 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have p5 : 0 ≤ t ^ 5 := by positivity
  have p8 : 0 ≤ t ^ 8 := by positivity
  have p7 : 0 ≤ t ^ 7 := by positivity
  -- ρ - μ, ρ + μ
  have e1 : rho q - mu q = t ^ 4 * (2 - t) ^ 2 * ((1 - t) ^ 2 + 1) / 48 := by
    rw [hq]; unfold rho mu; ring
  have e2 : rho q + mu q = (96 * (1 - t) ^ 4 - 8 * t ^ 4 + 16 * t ^ 5 - 6 * t ^ 6 - 2 * t ^ 7
      + t ^ 8) / 48 := by
    rw [hq]; unfold rho mu; ring
  have e3 : rho q - q ^ 4 = t ^ 6 * (2 - t) ^ 2 / 48 := by
    rw [hq]; unfold rho; ring
  have e4 : rho q + q ^ 4 = (96 * (1 - t) ^ 4 + t ^ 6 * (t - 2) ^ 2) / 48 := by
    rw [hq]; unfold rho; ring
  have e5 : lss q - rho q ^ 2 = t ^ 6 * (2 - t) ^ 2 *
      (48 * (1 - t) ^ 4 - 24 * t ^ 4 + 48 * t ^ 5 - 26 * t ^ 6 + 2 * t ^ 7 + t ^ 8) / 1152 := by
    rw [hq]; unfold lss rho; ring
  have a1 : 0 ≤ rho q - mu q := by rw [e1]; positivity
  have a2 : 0 ≤ rho q + mu q := by rw [e2]; linarith
  have a3 : 0 ≤ rho q - q ^ 4 := by rw [e3]; positivity
  have a4 : 0 ≤ rho q + q ^ 4 := by rw [e4]; positivity
  have gpos : 0 < 48 * (1 - t) ^ 4 - 24 * t ^ 4 + 48 * t ^ 5 - 26 * t ^ 6 + 2 * t ^ 7 + t ^ 8 := by
    linarith
  have a5 : 0 < lss q - rho q ^ 2 := by
    rw [e5]
    have : 0 < t ^ 6 * (2 - t) ^ 2 := by
      have : 0 < 2 - t := by linarith
      positivity
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_nonneg a1 a2
    have e : rho q ^ 2 - mu q ^ 2 = (rho q - mu q) * (rho q + mu q) := by ring
    linarith
  · have := mul_nonneg a3 a4
    have e : rho q ^ 2 - (q ^ 4) ^ 2 = (rho q - q ^ 4) * (rho q + q ^ 4) := by ring
    linarith
  · linarith
  · linarith

theorem Aq_symm (q : ℝ) (i : Fin 4) (r c : Fin 4) : Aq q i r c = Aq q i c r := by
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [Aq, M0, M1, M2, M3]

theorem Aq_form_bounds (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : Fin 4) (v : Fin 4 → ℝ) :
    q ^ 2 * sqNorm v ≤ v ⬝ᵥ (Aq q i *ᵥ v) ∧ v ⬝ᵥ (Aq q i *ᵥ v) ≤ sqNorm v := by
  have a : 0 ≤ q * (1 - q) / 2 := by have : 0 ≤ 1 - q := by linarith
                                     positivity
  have b : 0 ≤ (1 - q) ^ 2 / 4 := by positivity
  have c : 0 ≤ (1 - q) / 2 := by linarith
  have d : 0 ≤ q - q ^ 2 := by nlinarith
  have e : 0 ≤ 1 - q ^ 2 := by nlinarith
  fin_cases i
  · have hf : v ⬝ᵥ (Aq q 0 *ᵥ v) = v 0 ^ 2 + q * v 1 ^ 2 + q * v 2 ^ 2 + q ^ 2 * v 3 ^ 2 := by
      simp only [Aq, M0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    simp only [Fin.zero_eta, Fin.isValue] at hf ⊢
    rw [hf]
    simp only [sqNorm, Fin.sum_univ_four]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · have lo : v ⬝ᵥ (Aq q 1 *ᵥ v) = q ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
        q * (1 - q) / 2 * ((v 0 + v 2) ^ 2 + (v 1 + v 3) ^ 2 + (v 0 + v 1) ^ 2 + (v 2 + v 3) ^ 2) +
        (1 - q) ^ 2 / 4 * (v 0 + v 1 + v 2 + v 3) ^ 2 := by
      simp only [Aq, M1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    have up : v ⬝ᵥ (Aq q 1 *ᵥ v) = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        ((1 - q) / 2 * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) +
          q * (1 - q) / 2 * ((v 0 - v 1) ^ 2 + (v 2 - v 3) ^ 2) +
          (1 - q) ^ 2 / 4 * (v 0 - v 1 + v 2 - v 3) ^ 2) := by
      simp only [Aq, M1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    simp only [Fin.mk_one, Fin.isValue] at lo up ⊢
    simp only [sqNorm, Fin.sum_univ_four]
    constructor
    · rw [lo]
      have : 0 ≤ q * (1 - q) / 2 * ((v 0 + v 2) ^ 2 + (v 1 + v 3) ^ 2 + (v 0 + v 1) ^ 2 +
          (v 2 + v 3) ^ 2) + (1 - q) ^ 2 / 4 * (v 0 + v 1 + v 2 + v 3) ^ 2 := by positivity
      linarith
    · rw [up]
      have : 0 ≤ (1 - q) / 2 * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) +
          q * (1 - q) / 2 * ((v 0 - v 1) ^ 2 + (v 2 - v 3) ^ 2) +
          (1 - q) ^ 2 / 4 * (v 0 - v 1 + v 2 - v 3) ^ 2 := by positivity
      linarith
  · have hf : v ⬝ᵥ (Aq q 2 *ᵥ v) = q ^ 2 * v 0 ^ 2 + q * v 1 ^ 2 + q * v 2 ^ 2 + v 3 ^ 2 := by
      simp only [Aq, M2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    simp only [Fin.reduceFinMk, Fin.isValue] at hf ⊢
    rw [hf]
    simp only [sqNorm, Fin.sum_univ_four]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · have lo : v ⬝ᵥ (Aq q 3 *ᵥ v) = q ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
        q * (1 - q) / 2 * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2 + (v 0 - v 1) ^ 2 + (v 2 - v 3) ^ 2) +
        (1 - q) ^ 2 / 4 * (v 0 - v 1 - v 2 + v 3) ^ 2 := by
      simp only [Aq, M3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    have up : v ⬝ᵥ (Aq q 3 *ᵥ v) = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        ((1 - q) / 2 * ((v 0 + v 2) ^ 2 + (v 1 + v 3) ^ 2) +
          q * (1 - q) / 2 * ((v 0 + v 1) ^ 2 + (v 2 + v 3) ^ 2) +
          (1 - q) ^ 2 / 4 * (v 0 + v 1 - v 2 - v 3) ^ 2) := by
      simp only [Aq, M3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val, Fin.isValue]
      ring
    simp only [Fin.reduceFinMk, Fin.isValue] at lo up ⊢
    simp only [sqNorm, Fin.sum_univ_four]
    constructor
    · rw [lo]
      have : 0 ≤ q * (1 - q) / 2 * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2 + (v 0 - v 1) ^ 2 +
          (v 2 - v 3) ^ 2) + (1 - q) ^ 2 / 4 * (v 0 - v 1 - v 2 + v 3) ^ 2 := by positivity
      linarith
    · rw [up]
      have : 0 ≤ (1 - q) / 2 * ((v 0 + v 2) ^ 2 + (v 1 + v 3) ^ 2) +
          q * (1 - q) / 2 * ((v 0 + v 1) ^ 2 + (v 2 + v 3) ^ 2) +
          (1 - q) ^ 2 / 4 * (v 0 + v 1 - v 2 - v 3) ^ 2 := by positivity
      linarith

end SSRS

open SSRS in
theorem BR.solution : ¬ Goal := by
  intro h
  obtain ⟨η, hη0, hη1, hη⟩ := h 4 2 (by norm_num) (by norm_num)
  set q : ℝ := 1 - η / 4 with hqdef
  have hq34 : 3 / 4 ≤ q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  have hcond : 1 - η ≤ q ^ 2 := by rw [hqdef]; nlinarith
  have hA := hη 4 (by norm_num) (Aq q) (fun i => ⟨fun r c => Aq_symm q i r c, fun v => by
    obtain ⟨l, u⟩ := Aq_form_bounds q (by linarith) hq1.le i v
    have : 0 ≤ sqNorm v := by
      simp only [sqNorm]; positivity
    exact ⟨by nlinarith, u⟩⟩)
  obtain ⟨hm, ha, hρ, hl⟩ := poly_facts q hq34 hq1
  set s : ℝ := Real.sqrt (1 / 2) with hs
  have hs2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  set v : Fin 4 → ℝ := ![s, 0, 0, s] with hv
  have hvn : sqNorm v = 1 := by
    simp only [hv, sqNorm, Fin.sum_univ_four, Matrix.cons_val, Fin.isValue]
    nlinarith
  have hb := hA.1 (rho q ^ 4) (fun u hu => by
    rw [wRS_eq]
    have := rs_bound (rho q) (mu q) (q ^ 4) hm ha u
    rw [hu] at this
    linarith) v hvn
  have hdot : v ⬝ᵥ (wSS 2 (Aq q) *ᵥ v) = lss q := by
    have hc := wSS_corner q
    have : v ⬝ᵥ (wSS 2 (Aq q) *ᵥ v) = s ^ 2 * (wSS 2 (Aq q) 0 0 + wSS 2 (Aq q) 0 3 +
        wSS 2 (Aq q) 3 0 + wSS 2 (Aq q) 3 3) := by
      simp only [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val, Fin.isValue]
      ring
    rw [this, hc, hs2]
    ring
  have hcs := cauchy4 v (wSS 2 (Aq q) *ᵥ v)
  rw [hdot, hvn, one_mul] at hcs
  have hpos : rho q ^ 4 < lss q ^ 2 := by
    have h0 : 0 ≤ rho q ^ 2 := by positivity
    have : (rho q ^ 2) ^ 2 < lss q ^ 2 := by
      have := mul_lt_mul'' hl hl h0 h0
      nlinarith
    nlinarith
  linarith
