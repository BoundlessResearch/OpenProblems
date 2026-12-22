import Boundless.Problems.Curated.TriangleSourceNIS
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset

namespace TriangleNISProof
open Boundless.Problems.Curated.TriangleSourceNIS

noncomputable section

def pb (b : Bool) : ℝ := if b then 1 / 3 else 2 / 3
def phi (b : Bool) : ℝ := if b then 2 else -1
def mu {n : ℕ} (x : Fin n → Bool) : ℝ := ∏ i, pb (x i)
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∏ i ∈ S, phi (x i)
def coef {n : ℕ} (F : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x, mu x * F x * chi S x

lemma mu_nonneg {n : ℕ} (x : Fin n → Bool) : 0 ≤ mu x := by
  unfold mu; apply prod_nonneg; intro i _; unfold pb; split_ifs <;> norm_num

/-- generic kernel identity -/
lemma kernel_sum {n : ℕ} (c : ℝ) (F G : (Fin n → Bool) → ℝ) :
    ∑ x, ∑ y, (mu x * mu y * ∏ i, (1 + c * (phi (x i) * phi (y i)))) * F x * G y
      = ∑ S ∈ (univ : Finset (Fin n)).powerset, c ^ S.card * coef F S * coef G S := by
  have h1 : ∀ x y : Fin n → Bool,
      (mu x * mu y * ∏ i, (1 + c * (phi (x i) * phi (y i)))) * F x * G y
        = ∑ S ∈ (univ : Finset (Fin n)).powerset,
            c ^ S.card * (mu x * F x * chi S x) * (mu y * G y * chi S y) := by
    intro x y
    rw [prod_one_add, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl ?_
    intro S _
    have : ∏ i ∈ S, c * (phi (x i) * phi (y i)) = c ^ S.card * (chi S x * chi S y) := by
      rw [prod_mul_distrib, prod_const, chi, chi, prod_mul_distrib]
    rw [this]; ring
  simp_rw [h1]
  calc ∑ x, ∑ y, ∑ S ∈ (univ : Finset (Fin n)).powerset,
          c ^ S.card * (mu x * F x * chi S x) * (mu y * G y * chi S y)
      = ∑ x, ∑ S ∈ (univ : Finset (Fin n)).powerset, ∑ y,
          c ^ S.card * (mu x * F x * chi S x) * (mu y * G y * chi S y) := by
        refine sum_congr rfl ?_; intro x _; rw [sum_comm]
    _ = ∑ S ∈ (univ : Finset (Fin n)).powerset, ∑ x, ∑ y,
          c ^ S.card * (mu x * F x * chi S x) * (mu y * G y * chi S y) := by rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl ?_; intro S _
        rw [coef, coef, mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl ?_; intro x _
        rw [mul_sum]; refine sum_congr rfl ?_; intro y _; ring

lemma tri_eq (a b : Bool) :
    triangle a b = pb a * pb b * (1 + (-(1/4 : ℝ)) * (phi a * phi b)) := by
  cases a <;> cases b <;> simp [triangle, pb, phi] <;> norm_num

lemma diag_eq (a b : Bool) :
    pb a * pb b * (1 + (1/2 : ℝ) * (phi a * phi b)) = if a = b then pb a else 0 := by
  cases a <;> cases b <;> simp [pb, phi] <;> norm_num

lemma P_eq {n : ℕ} (x y : Fin n → Bool) :
    ∏ i, triangle (x i) (y i)
      = mu x * mu y * ∏ i, (1 + (-(1/4 : ℝ)) * (phi (x i) * phi (y i))) := by
  simp_rw [tri_eq, prod_mul_distrib]; rfl

lemma corr_formula {n : ℕ} (F G : (Fin n → Bool) → ℝ) :
    ∑ x, ∑ y, (∏ i, triangle (x i) (y i)) * F x * G y
      = ∑ S ∈ (univ : Finset (Fin n)).powerset, (-(1/4 : ℝ)) ^ S.card * coef F S * coef G S := by
  simp_rw [P_eq]; exact kernel_sum _ F G

lemma parseval {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    ∑ x, mu x * F x ^ 2
      = ∑ S ∈ (univ : Finset (Fin n)).powerset, (1/2 : ℝ) ^ S.card * coef F S * coef F S := by
  rw [← kernel_sum]
  have h : ∀ x y : Fin n → Bool,
      mu x * mu y * ∏ i, (1 + (1/2 : ℝ) * (phi (x i) * phi (y i)))
        = if x = y then mu x else 0 := by
    intro x y
    have : mu x * mu y * ∏ i, (1 + (1/2 : ℝ) * (phi (x i) * phi (y i)))
        = ∏ i, (if x i = y i then pb (x i) else 0) := by
      rw [mu, mu, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl ?_; intro i _; exact diag_eq _ _
    rw [this]
    by_cases hxy : x = y
    · subst hxy; simp [mu]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      rw [prod_eq_zero (mem_univ i) (by simp [hi])]; simp [hxy]
  simp_rw [h]
  refine sum_congr rfl ?_; intro x _
  simp [ite_mul, sq]; ring

lemma marg_x {n : ℕ} (x : Fin n → Bool) : ∑ y : Fin n → Bool, ∏ i, triangle (x i) (y i) = mu x := by
  rw [← Fintype.prod_sum (fun i b => triangle (x i) b)]
  unfold mu; refine prod_congr rfl ?_; intro i _
  cases x i <;> norm_num [triangle, pb]

lemma marg_y {n : ℕ} (y : Fin n → Bool) : ∑ x : Fin n → Bool, ∏ i, triangle (x i) (y i) = mu y := by
  rw [← Fintype.prod_sum (fun i b => triangle b (y i))]
  unfold mu; refine prod_congr rfl ?_; intro i _
  cases y i <;> norm_num [triangle, pb]

lemma pb_lift (b : Bool) :
    pb b = (1/3 : ℝ) * ∑ w : Fin 3, (if decide (w = 0) = b then (1 : ℝ) else 0) := by
  cases b <;> norm_num [pb, Fin.sum_univ_three]

lemma prod_ite_eq_fun {n : ℕ} (a b : Fin n → Bool) :
    (∏ i, (if a i = b i then (1 : ℝ) else 0)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]; simp [h]

/-- lifting a `mu`-average to a uniform average over `Fin 3` strings -/
lemma lift {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    ∑ x, mu x * h x = (1/3 : ℝ) ^ n * ∑ W : Fin n → Fin 3, h (fun i => decide (W i = 0)) := by
  have hmu : ∀ x : Fin n → Bool, mu x = (1/3 : ℝ) ^ n *
      ∑ W : Fin n → Fin 3, ∏ i, (if decide (W i = 0) = x i then (1 : ℝ) else 0) := by
    intro x
    rw [← Fintype.prod_sum (fun i (w : Fin 3) => if decide (w = 0) = x i then (1 : ℝ) else 0)]
    rw [mu]
    simp_rw [pb_lift]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hmu, prod_ite_eq_fun]
  rw [mul_sum]
  simp_rw [mul_assoc, ← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl ?_; intro W _
  simp [ite_mul]

lemma ortho {n : ℕ} (i j : Fin n) :
    ∑ x : Fin n → Bool, mu x * phi (x i) * phi (x j) = if i = j then 2 else 0 := by
  have h1 : ∀ x : Fin n → Bool, mu x * phi (x i) * phi (x j)
      = ∏ k, (pb (x k) * (if k = i then phi (x k) else 1) * (if k = j then phi (x k) else 1)) := by
    intro x
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp [mu]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k b => pb b * (if k = i then phi b else 1) * (if k = j then phi b else 1))]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [prod_eq_single i]
    · simp [pb, phi]; norm_num
    · intro k _ hk; simp [hk, pb]; norm_num
    · simp
  · simp only [hij, ite_false]
    apply prod_eq_zero (mem_univ i)
    simp [hij, pb, phi]; norm_num

lemma lin_sq {n : ℕ} (c : Fin n → ℝ) :
    ∑ x : Fin n → Bool, mu x * (∑ i, c i * phi (x i)) ^ 2 = 2 * ∑ i, c i ^ 2 := by
  have h1 : ∀ x : Fin n → Bool, mu x * (∑ i, c i * phi (x i)) ^ 2
      = ∑ i, ∑ j, c i * c j * (mu x * phi (x i) * phi (x j)) := by
    intro x; rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl ?_; intro i _; rw [mul_sum]
    refine sum_congr rfl ?_; intro j _; ring
  simp_rw [h1]
  calc ∑ x : Fin n → Bool, ∑ i, ∑ j, c i * c j * (mu x * phi (x i) * phi (x j))
      = ∑ i, ∑ x : Fin n → Bool, ∑ j, c i * c j * (mu x * phi (x i) * phi (x j)) := sum_comm
    _ = ∑ i, ∑ j, ∑ x : Fin n → Bool, c i * c j * (mu x * phi (x i) * phi (x j)) := by
        refine sum_congr rfl ?_; intro i _; exact sum_comm
    _ = ∑ i, ∑ j, c i * c j * (if i = j then 2 else 0) := by
        refine sum_congr rfl ?_; intro i _; refine sum_congr rfl ?_; intro j _
        rw [← mul_sum, ortho]
    _ = 2 * ∑ i, c i ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl ?_; intro i _
        simp [mul_ite, sq]; ring

def psi (w : Fin 3) : ℝ := phi (decide (w = 0))

lemma psi_orbit (w : Fin 3) : psi w + psi (w + 1) + psi (w + 2) = 0 := by
  fin_cases w <;> simp [psi, phi] <;> norm_num

lemma three_abs (r0 r1 r2 : ℝ) (h : r0 + r1 + r2 = 0) :
    (|r0| + |r1| + |r2|) ^ 2 ≤ 8 / 3 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) := by
  have h2 : r2 = -r0 - r1 := by linarith
  subst h2
  rcases abs_cases r0 with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
  rcases abs_cases r1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (-r0 - r1) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rw [h0, h1, h3] <;> nlinarith [sq_nonneg (r0 - r1), sq_nonneg (r0 + r1), sq_nonneg (r0 + 2 * r1),
    sq_nonneg (2 * r0 + r1)]

lemma khintchine {n : ℕ} (c : Fin n → ℝ) :
    (∑ x : Fin n → Bool, mu x * |∑ i, c i * phi (x i)|) ^ 2 ≤ 16 / 9 * ∑ i, c i ^ 2 := by
  set R : Fin 3 → (Fin n → Fin 3) → ℝ := fun k W => ∑ i, c i * psi (W i + k) with hR
  have hshift : ∀ (k : Fin 3) (g : ℝ → ℝ), ∑ W : Fin n → Fin 3, g (R k W) = ∑ W, g (R 0 W) := by
    intro k g
    have := Equiv.sum_comp (Equiv.addRight (fun _ : Fin n => k)) (fun W => g (R 0 W))
    rw [← this]
    refine sum_congr rfl ?_; intro W _
    simp [hR]
  have hsum0 : ∀ W, R 0 W + R 1 W + R 2 W = 0 := by
    intro W; simp only [hR, ← sum_add_distrib]
    apply sum_eq_zero; intro i _
    have := psi_orbit (W i); simp at this ⊢; linear_combination c i * this
  have hlift1 := lift (n := n) (fun x => |∑ i, c i * phi (x i)|)
  have hlift2 := lift (n := n) (fun x => (∑ i, c i * phi (x i)) ^ 2)
  have hR0 : ∀ W : Fin n → Fin 3, R 0 W = ∑ i, c i * phi (decide (W i = 0)) := by
    intro W; simp [hR, psi]
  simp only at hlift1 hlift2
  simp_rw [← hR0] at hlift1 hlift2
  rw [lin_sq] at hlift2
  rw [hlift1]
  set A := ∑ W : Fin n → Fin 3, |R 0 W|
  set Q := ∑ W : Fin n → Fin 3, (R 0 W) ^ 2
  have hcard : ((univ : Finset (Fin n → Fin 3)).card : ℝ) = 3 ^ n := by simp
  have hA : 3 * A = ∑ W : Fin n → Fin 3, (|R 0 W| + |R 1 W| + |R 2 W|) := by
    rw [sum_add_distrib, sum_add_distrib, hshift 1 (fun t => |t|), hshift 2 (fun t => |t|)]; ring
  have hQ : 3 * Q = ∑ W : Fin n → Fin 3, ((R 0 W) ^ 2 + (R 1 W) ^ 2 + (R 2 W) ^ 2) := by
    rw [sum_add_distrib, sum_add_distrib, hshift 1 (fun t => t ^ 2), hshift 2 (fun t => t ^ 2)]; ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n → Fin 3)))
    (f := fun W => |R 0 W| + |R 1 W| + |R 2 W|)
  rw [hcard, ← hA] at hCS
  have hpt : ∑ W : Fin n → Fin 3, (|R 0 W| + |R 1 W| + |R 2 W|) ^ 2 ≤ 8 / 3 * (3 * Q) := by
    rw [hQ, mul_sum]; apply sum_le_sum; intro W _; exact three_abs _ _ _ (hsum0 W)
  have hQ2 : (1/3 : ℝ) ^ n * Q = 2 * ∑ i, c i ^ 2 := hlift2.symm
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have key : (3 * A) ^ 2 ≤ 3 ^ n * (8 * Q) := by nlinarith
  have hpow : ((1/3 : ℝ) ^ n) * 3 ^ n = 1 := by rw [← mul_pow]; norm_num
  calc ((1/3 : ℝ) ^ n * A) ^ 2 = ((1/3 : ℝ) ^ n) ^ 2 * A ^ 2 := by ring
    _ ≤ ((1/3 : ℝ) ^ n) ^ 2 * (3 ^ n * (8 * Q) / 9) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ = ((1/3 : ℝ) ^ n * 3 ^ n) * (8 / 9) * ((1/3 : ℝ) ^ n * Q) := by ring
    _ = 16 / 9 * ∑ i, c i ^ 2 := by rw [hpow, hQ2]; ring


lemma chi_empty {n : ℕ} (x : Fin n → Bool) : chi ∅ x = 1 := by simp [chi]
lemma chi_single {n : ℕ} (i : Fin n) (x : Fin n → Bool) : chi {i} x = phi (x i) := by simp [chi]

lemma mu_sum (n : ℕ) : ∑ x : Fin n → Bool, mu x = 1 := by
  unfold mu
  rw [← Fintype.prod_sum (fun _ b => pb b)]
  apply prod_eq_one; intro i _; simp [pb]; norm_num

lemma level1 {n : ℕ} (F : (Fin n → Bool) → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    ∑ i, coef F {i} ^ 2 ≤ 16 / 9 := by
  set c : Fin n → ℝ := fun i => coef F {i} with hc
  have hs : ∑ i, c i ^ 2 = ∑ x, mu x * F x * ∑ i, c i * phi (x i) := by
    have : ∀ i, c i ^ 2 = ∑ x, mu x * F x * (c i * phi (x i)) := by
      intro i
      calc c i ^ 2 = (∑ x, mu x * F x * phi (x i)) * c i := by
            rw [sq]; congr 1; simp [hc, coef, chi_single]
        _ = _ := by rw [sum_mul]; refine sum_congr rfl ?_; intro x _; ring
    simp_rw [this]; rw [sum_comm]; simp_rw [← mul_sum]
  have hle : ∑ x, mu x * F x * ∑ i, c i * phi (x i) ≤ ∑ x, mu x * |∑ i, c i * phi (x i)| := by
    apply sum_le_sum; intro x _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mu_nonneg x)
    calc F x * ∑ i, c i * phi (x i) ≤ |F x * ∑ i, c i * phi (x i)| := le_abs_self _
      _ = |F x| * |∑ i, c i * phi (x i)| := abs_mul _ _
      _ ≤ 1 * |∑ i, c i * phi (x i)| := by
          apply mul_le_mul_of_nonneg_right (hF x) (abs_nonneg _)
      _ = _ := one_mul _
  have hK := khintchine c
  have h0 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have h1 : (∑ i, c i ^ 2) ^ 2 ≤ 16 / 9 * ∑ i, c i ^ 2 := by
    have := pow_le_pow_left₀ h0 (hs ▸ hle) 2
    linarith
  show ∑ i, c i ^ 2 ≤ 16 / 9
  nlinarith

lemma term_bound (k : ℕ) (hS : Prop) [Decidable hS] (hk : hS ↔ k = 0) (A B : ℝ) :
    (-(1/4 : ℝ)) ^ k * A * B ≤ (if hS then A * B else 0)
      + 1 / 8 * ((1/2 : ℝ) ^ k * A * A + (1/2 : ℝ) ^ k * B * B)
      + 1 / 16 * (if k = 1 then A ^ 2 + B ^ 2 else 0) := by
  rcases Nat.lt_trichotomy k 1 with h | h | h
  · have : k = 0 := by omega
    subst this; simp [hk.mpr rfl]; nlinarith [sq_nonneg A, sq_nonneg B]
  · subst h; simp [show ¬ hS from fun h' => absurd (hk.mp h') (by norm_num)]
    nlinarith [sq_nonneg (A + B), sq_nonneg (A - B)]
  · have hne : ¬ hS := fun h' => by have := hk.mp h'; omega
    have hk1 : k ≠ 1 := by omega
    simp only [hne, hk1, ite_false, mul_zero, add_zero, zero_add]
    set t : ℝ := (1/2 : ℝ) ^ k with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 4 := by
      calc t = (1/2 : ℝ) ^ k := rfl
        _ ≤ (1/2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hq : (-(1/4 : ℝ)) ^ k = (-1) ^ k * t ^ 2 := by
      rw [ht, ← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    rw [hq]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1] <;>
      nlinarith [sq_nonneg (A + B), sq_nonneg (A - B), mul_nonneg ht0 (sq_nonneg (A + B)),
        mul_nonneg ht0 (sq_nonneg (A - B)), mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (A + B)),
        mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (A - B)), mul_nonneg ht0 ht0]

lemma sum_card_one {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, (if S.card = 1 then g S else 0) = ∑ i, g {i} := by
  rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
  rfl

theorem main_ineq {n : ℕ} (F G : (Fin n → Bool) → ℝ) (hF : ∀ x, |F x| ≤ 1) (hG : ∀ x, |G x| ≤ 1) :
    ∑ x, ∑ y, (∏ i, triangle (x i) (y i)) * F x * G y
      ≤ (∑ x, mu x * F x) * (∑ y, mu y * G y) + 17 / 36 := by
  rw [corr_formula]
  have hterm : ∀ S ∈ (univ : Finset (Fin n)).powerset,
      (-(1/4 : ℝ)) ^ S.card * coef F S * coef G S ≤
        (if S = ∅ then coef F S * coef G S else 0)
        + 1 / 8 * ((1/2 : ℝ) ^ S.card * coef F S * coef F S + (1/2 : ℝ) ^ S.card * coef G S * coef G S)
        + 1 / 16 * (if S.card = 1 then coef F S ^ 2 + coef G S ^ 2 else 0) := by
    intro S _
    exact term_bound S.card (S = ∅) card_eq_zero.symm _ _
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← parseval, ← parseval,
    sum_ite_eq' _ _ (fun S => coef F S * coef G S), sum_card_one]
  simp only [mem_powerset, empty_subset, ite_true]
  have hF2 : ∑ x, mu x * F x ^ 2 ≤ 1 := by
    calc ∑ x, mu x * F x ^ 2 ≤ ∑ x, mu x := by
          apply sum_le_sum; intro x _
          have : F x ^ 2 ≤ 1 := by
            have := abs_le.mp (hF x); nlinarith
          nlinarith [mu_nonneg x]
      _ = 1 := mu_sum n
  have hG2 : ∑ x, mu x * G x ^ 2 ≤ 1 := by
    calc ∑ x, mu x * G x ^ 2 ≤ ∑ x, mu x := by
          apply sum_le_sum; intro x _
          have : G x ^ 2 ≤ 1 := by
            have := abs_le.mp (hG x); nlinarith
          nlinarith [mu_nonneg x]
      _ = 1 := mu_sum n
  have hl := add_le_add (level1 F hF) (level1 G hG)
  rw [← sum_add_distrib] at hl
  have hE : coef F ∅ * coef G ∅ = (∑ x, mu x * F x) * (∑ y, mu y * G y) := by
    simp [coef, chi_empty]
  rw [hE]
  nlinarith


lemma corr_simProb {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ x, ∑ y, (∏ i, triangle (x i) (y i)) * (if f x then (1 : ℝ) else -1) * (if g y then (1 : ℝ) else -1)
      = simProb n f g true true - simProb n f g true false - simProb n f g false true
        + simProb n f g false false := by
  simp only [simProb, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_; intro x _; refine sum_congr rfl ?_; intro y _
  cases f x <;> cases g y <;> simp

lemma meanF_simProb {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ x, mu x * (if f x then (1 : ℝ) else -1)
      = simProb n f g true true + simProb n f g true false - simProb n f g false true
        - simProb n f g false false := by
  simp only [simProb, ← sum_sub_distrib, ← sum_add_distrib, ← marg_x, sum_mul]
  refine sum_congr rfl ?_; intro x _; refine sum_congr rfl ?_; intro y _
  cases f x <;> cases g y <;> simp

lemma meanG_simProb {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ y, mu y * (if g y then (1 : ℝ) else -1)
      = simProb n f g true true - simProb n f g true false + simProb n f g false true
        - simProb n f g false false := by
  simp only [simProb, ← sum_sub_distrib, ← sum_add_distrib, ← marg_y, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_; intro x _; refine sum_congr rfl ?_; intro y _
  cases f x <;> cases g y <;> simp

end

end TriangleNISProof

open TriangleNISProof in
theorem BR.solution : ¬ Boundless.Problems.Curated.TriangleSourceNIS.Goal := by
  intro h
  obtain ⟨n, f, g, hlt⟩ := h (1 / 1000) (by norm_num)
  have key := main_ineq (fun x => if f x then (1 : ℝ) else -1) (fun y => if g y then (1 : ℝ) else -1)
    (fun x => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  rw [corr_simProb, meanF_simProb f g, meanG_simProb f g] at key
  simp only [Boundless.Problems.Curated.TriangleSourceNIS.tvToDSBS,
    Boundless.Problems.Curated.TriangleSourceNIS.dsbs, Fintype.sum_bool] at hlt
  norm_num at hlt
  set a := Boundless.Problems.Curated.TriangleSourceNIS.simProb n f g true true
  set b := Boundless.Problems.Curated.TriangleSourceNIS.simProb n f g true false
  set c := Boundless.Problems.Curated.TriangleSourceNIS.simProb n f g false true
  set d := Boundless.Problems.Curated.TriangleSourceNIS.simProb n f g false false
  have h1 := le_abs_self (a - 149 / 400)
  have h2 := neg_abs_le (a - 149 / 400)
  have h3 := le_abs_self (b - 51 / 400)
  have h4 := neg_abs_le (b - 51 / 400)
  have h5 := le_abs_self (c - 51 / 400)
  have h6 := neg_abs_le (c - 51 / 400)
  have h7 := le_abs_self (d - 149 / 400)
  have h8 := neg_abs_le (d - 149 / 400)
  have hn1 := abs_nonneg (a - 149 / 400)
  have hn2 := abs_nonneg (b - 51 / 400)
  have hn3 := abs_nonneg (c - 51 / 400)
  have hn4 := abs_nonneg (d - 149 / 400)
  have e1u : a + b - c - d ≤ 1 / 250 := by linarith
  have e1l : -(1 / 250) ≤ a + b - c - d := by linarith
  have e2u : a - b + c - d ≤ 1 / 250 := by linarith
  have e2l : -(1 / 250) ≤ a - b + c - d := by linarith
  have hprod : (a + b - c - d) * (a - b + c - d) ≤ 1 / 62500 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr e1u) (sub_nonneg.mpr e2u),
      mul_nonneg (sub_nonneg.mpr e1l) (sub_nonneg.mpr e2l),
      mul_nonneg (sub_nonneg.mpr e1u) (sub_nonneg.mpr e2l),
      mul_nonneg (sub_nonneg.mpr e1l) (sub_nonneg.mpr e2u)]
  have hlow : 49 / 100 - 1 / 250 ≤ a - b - c + d := by linarith
  linarith
