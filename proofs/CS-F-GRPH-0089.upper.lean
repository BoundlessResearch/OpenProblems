/-
Proof of `Boundless.Problems.Zip.RandomCirculantLovaszTheta.Upper` (CS-F-GRPH-0089, track
`upper`): the expected Lovász number of a dense random circulant graph on `n` vertices is at most
`C √(n log log n)` for all large `n`.

This is the upper bound of Theorem 1 of A. S. Bandeira, J. Błasiok, D. Dmitriev, U. Faure,
A. Kireeva and D. Kunisky, "The Lovász number of random circulant graphs" (arXiv:2502.16227). The
file follows the proof in that paper.

* Section 1 passes from the semidefinite programme to a linear programme with a random objective
  `g` (Lemma 2 of the paper, which credits the linear programme to M. Magsino, D. G. Mixon and
  H. Parshall, "Linear programming bounds for cliques in Paley graphs", 2019).
* Section 4 bounds the largest entry of `g` (Lemma 3) and the number of its large entries
  (Lemma 4), and combines the bounds as in the paper's proof of Theorem 1.
* Section 3 bounds `∑ y_r²` for every feasible `y`, which is the role of Lemma 5 of the paper.
  The paper takes that lemma from the restricted isometry property of subsampled Fourier matrices
  (I. Haviv and O. Regev, "The restricted isometry property of subsampled Fourier matrices",
  arXiv:1507.01768). This file does not prove the restricted isometry property. It proves the
  bound it needs, `∑ y_r² ≤ 10⁶ (log n)³ / n` outside an event of probability `1/n`, directly:
  `y` is replaced by the average of a few sampled points (Maurey's empirical method, which Haviv
  and Regev also start from), and a union bound is taken over the samples at each dyadic level.

The constants are not optimised: the bound is proved with `C = 9037` for `n ≥ exp (exp 100)`.
The conjecture `Goal` (`E ϑ = (1 + o(1)) √n`, Conjecture 18 of A. S. Bandeira, D. Dmitriev,
K. Lucca, P. Nizić-Nikolac and A. Rödder, "Randomstrasse101: Open Problems of 2025",
arXiv:2603.29571) is not proved here.
-/
import Boundless.Problems.Zip.RandomCirculantLovaszTheta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RandomCirculantUpperProof

open Boundless.Problems.Zip.RandomCirculantLovaszTheta
open Finset BigOperators Classical

private lemma sum_union_le_nonneg {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s₁ ∪ s₂, f i ≤ ∑ i ∈ s₁, f i + ∑ i ∈ s₂, f i := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h0 : 0 ≤ ∑ i ∈ s₁ ∩ s₂, f i := Finset.sum_nonneg (fun i _ => hf i)
  linarith

/-! ## Section 1: Real Cosine DFT and Circulant Symmetrization -/

private lemma mod_add_cancel_right (n i d : ℕ) (hi : i < n) (hd : d < n) :
    ((i + d) % n + (n - d)) % n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  by_cases h1 : i + d < n
  · rw [Nat.mod_eq_of_lt h1]
    have heq : i + d + (n - d) = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (i + d) % n = i + d - n := by
      have hlt : i + d - n < n := by omega
      have hge : n ≤ i + d := le_of_not_gt h1
      rw [← Nat.mod_eq_of_lt hlt]
      have : i + d = (i + d - n) + n := by omega
      conv_lhs => rw [this, Nat.add_mod_right]
    rw [hmod]
    have heq : i + d - n + (n - d) = i := by omega
    rw [heq, Nat.mod_eq_of_lt hi]

private lemma mod_add_cancel_left (n i d : ℕ) (hi : i < n) (hd : d < n) :
    ((i + (n - d)) % n + d) % n = i := by
  by_cases h0 : d = 0
  · subst h0
    simp [Nat.mod_eq_of_lt hi]
  · have hlt : n - d < n := by omega
    have hsub : n - (n - d) = d := by omega
    have h := mod_add_cancel_right n i (n - d) hi hlt
    rwa [hsub] at h

private lemma mod_sub_eq_of_lt (n a b : ℕ) (ha : a < n) (hb : b < n) :
    ((a + b) % n + n - a) % n = b := by
  by_cases h1 : a + b < n
  · rw [Nat.mod_eq_of_lt h1]
    have : a + b + n - a = b + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hmod : (a + b) % n = a + b - n := by
      have hlt : a + b - n < n := by omega
      rw [← Nat.mod_eq_of_lt hlt]
      have : a + b = (a + b - n) + n := by omega
      conv_lhs => rw [this, Nat.add_mod_right]
    rw [hmod]
    have : a + b - n + n - a = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]

private lemma mod_rev_sub_eq_of_lt (n a b : ℕ) (ha : a < n) (hb : b < n) (hb0 : b ≠ 0) :
    (a + n - (a + b) % n) % n = n - b := by
  have hnb : n - b < n := by omega
  by_cases h1 : a + b < n
  · rw [Nat.mod_eq_of_lt h1]
    have : a + n - (a + b) = n - b := by omega
    rw [this, Nat.mod_eq_of_lt hnb]
  · have hmod : (a + b) % n = a + b - n := by
      have hlt : a + b - n < n := by omega
      rw [← Nat.mod_eq_of_lt hlt]
      have : a + b = (a + b - n) + n := by omega
      conv_lhs => rw [this, Nat.add_mod_right]
    rw [hmod]
    have : a + n - (a + b - n) = (n - b) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hnb]

private lemma cos_two_pi_int (k : ℤ) : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
  have h : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_int_mul_two_pi]

private lemma sin_add_two_pi_int (k : ℤ) (x : ℝ) :
    Real.sin (2 * Real.pi * (k : ℝ) + x) = Real.sin x := by
  have h : 2 * Real.pi * (k : ℝ) + x = x + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi]

private lemma two_sin_mul_cos (a b : ℝ) :
    2 * Real.sin a * Real.cos b = Real.sin (b + a) - Real.sin (b - a) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma two_cos_mul_cos (a b : ℝ) :
    2 * (Real.cos a * Real.cos b) = Real.cos (a + b) + Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma cos_sum_fin (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ∑ r : Fin n, Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (n : ℝ)) =
      if (n : ℤ) ∣ d then (n : ℝ) else 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  split_ifs with hd
  · rcases hd with ⟨k, rfl⟩
    have hterm : ∀ r : Fin n,
        Real.cos (2 * Real.pi * (r.val : ℝ) * (((n : ℤ) * k : ℤ) : ℝ) / (n : ℝ)) = 1 := by
      intro r
      have harg :
          2 * Real.pi * (r.val : ℝ) * (((n : ℤ) * k : ℤ) : ℝ) / (n : ℝ) =
            2 * Real.pi * (((r.val : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [hn0]
      rw [harg, cos_two_pi_int]
    calc ∑ r : Fin n, Real.cos (2 * Real.pi * (r.val : ℝ) * (((n : ℤ) * k : ℤ) : ℝ) / (n : ℝ))
        = ∑ _r : Fin n, (1 : ℝ) := Finset.sum_congr rfl (fun r _ => hterm r)
      _ = (n : ℝ) := by simp
  · set α : ℝ := Real.pi * (d : ℝ) / (n : ℝ)
    have hsin : Real.sin α ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have h1 : (k : ℝ) * Real.pi * (n : ℝ) = Real.pi * (d : ℝ) := by
        rw [hk, div_mul_cancel₀ _ hn0]
      have h2 : Real.pi * ((n : ℝ) * (k : ℝ)) = Real.pi * (d : ℝ) := by linarith
      have heq : (d : ℝ) = (n : ℝ) * (k : ℝ) := (mul_left_cancel₀ Real.pi_ne_zero h2).symm
      exact hd ⟨k, by exact_mod_cast heq⟩
    have h2sin : 2 * Real.sin α ≠ 0 := mul_ne_zero two_ne_zero hsin
    apply mul_left_cancel₀ h2sin
    rw [mul_zero, Finset.mul_sum]
    have hstep : ∀ r : ℕ,
        2 * Real.sin α * Real.cos (2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)) =
          Real.sin ((2 * ((r + 1 : ℕ) : ℝ) - 1) * α) -
            Real.sin ((2 * (r : ℝ) - 1) * α) := by
      intro r
      have harg : 2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ) = 2 * (r : ℝ) * α := by
        simp only [α]; ring
      rw [harg, two_sin_mul_cos]
      have ha1 : 2 * (r : ℝ) * α + α = (2 * ((r + 1 : ℕ) : ℝ) - 1) * α := by
        push_cast; ring
      have ha2 : 2 * (r : ℝ) * α - α = (2 * (r : ℝ) - 1) * α := by ring
      rw [ha1, ha2]
    rw [Fin.sum_univ_eq_sum_range (fun r =>
      2 * Real.sin α * Real.cos (2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)))]
    rw [Finset.sum_congr rfl (fun r _ => hstep r)]
    rw [Finset.sum_range_sub (fun r : ℕ => Real.sin ((2 * (r : ℝ) - 1) * α)) n]
    have hlast : (2 * (n : ℝ) - 1) * α = 2 * Real.pi * (d : ℝ) + (-α) := by
      simp only [α]; field_simp [hn0]; ring
    have hzero : (2 * ((0 : ℕ) : ℝ) - 1) * α = -α := by simp
    rw [hlast, hzero, sin_add_two_pi_int, sub_self]

private lemma cos_mul_cos_sum_fin (n : ℕ) (hn : 0 < n) (a b : ℤ) :
    ∑ r : Fin n,
        Real.cos (2 * Real.pi * (r.val : ℝ) * (a : ℝ) / (n : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (b : ℝ) / (n : ℝ)) =
      ((if (n : ℤ) ∣ a + b then (n : ℝ) else 0) +
        (if (n : ℤ) ∣ a - b then (n : ℝ) else 0)) * (2 : ℝ)⁻¹ := by
  have hterm : ∀ r : Fin n,
      Real.cos (2 * Real.pi * (r.val : ℝ) * (a : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (b : ℝ) / (n : ℝ)) =
      (Real.cos (2 * Real.pi * (r.val : ℝ) * ((a + b : ℤ) : ℝ) / (n : ℝ)) +
        Real.cos (2 * Real.pi * (r.val : ℝ) * ((a - b : ℤ) : ℝ) / (n : ℝ))) * (2 : ℝ)⁻¹ := by
    intro r
    have h := two_cos_mul_cos
      (2 * Real.pi * (r.val : ℝ) * (a : ℝ) / (n : ℝ))
      (2 * Real.pi * (r.val : ℝ) * (b : ℝ) / (n : ℝ))
    have h1 :
        2 * Real.pi * (r.val : ℝ) * (a : ℝ) / (n : ℝ) +
          2 * Real.pi * (r.val : ℝ) * (b : ℝ) / (n : ℝ) =
        2 * Real.pi * (r.val : ℝ) * ((a + b : ℤ) : ℝ) / (n : ℝ) := by push_cast; ring
    have h2 :
        2 * Real.pi * (r.val : ℝ) * (a : ℝ) / (n : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (b : ℝ) / (n : ℝ) =
        2 * Real.pi * (r.val : ℝ) * ((a - b : ℤ) : ℝ) / (n : ℝ) := by push_cast; ring
    rw [h1, h2] at h
    linarith
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, cos_sum_fin n hn]

/-- Symmetric sign vector `b` on `Fin n` associated to `x`. -/
private def bSign (n : ℕ) (x : Fin (n / 2) → Bool) (d : Fin n) : ℝ :=
  if d.val = 0 then 1
  else
    let m := min d.val (n - d.val)
    if hm : m - 1 < n / 2 then
      if x ⟨m - 1, hm⟩ then -1 else 1
    else 1

/-- Cosine transform `g_r = ∑_d b_d cos(2π r d / n)`. -/
private noncomputable def gVec (n : ℕ) (x : Fin (n / 2) → Bool) (r : Fin n) : ℝ :=
  ∑ d : Fin n, bSign n x d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))

private lemma bSign_eq_one_of_not_adj (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool) (d : Fin n)
    (h0 : d.val ≠ 0) (hna : ¬ Adj n x ⟨0, hn⟩ d) :
    bSign n x d = 1 := by
  unfold bSign
  simp only [h0, ↓reduceIte]
  split_ifs with hm hx
  · exfalso
    apply hna
    refine ⟨?_, ⟨min d.val (n - d.val) - 1, hm⟩, hx, ?_⟩
    · intro heq; exact h0 (congrArg Fin.val heq).symm
    · have hdlt : d.val < n := d.isLt
      by_cases hle : d.val ≤ n - d.val
      · left
        have hmin : min d.val (n - d.val) = d.val := min_eq_left hle
        have h1 : (d.val + n - 0) % n = d.val := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt]
        change (d.val + n - 0) % n = min d.val (n - d.val) - 1 + 1
        rw [h1, hmin]; omega
      · right
        have hmin : min d.val (n - d.val) = n - d.val := min_eq_right (le_of_not_ge hle)
        have h1 : (0 + n - d.val) % n = n - d.val := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        change (0 + n - d.val) % n = min d.val (n - d.val) - 1 + 1
        rw [h1, hmin]; omega
  · rfl
  · rfl

private lemma adj_shift (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool) (i d : Fin n)
    (h : Adj n x ⟨0, hn⟩ d) :
    Adj n x i ⟨(i.val + d.val) % n, Nat.mod_lt _ hn⟩ := by
  rcases h with ⟨hne, k, hxk, hmod⟩
  have hd0 : d.val ≠ 0 := fun h0 => hne (Fin.ext h0.symm)
  have hdlt : d.val < n := d.isLt
  have hilt : i.val < n := i.isLt
  refine ⟨?_, k, hxk, ?_⟩
  · intro heq
    have hval : i.val = (i.val + d.val) % n := congrArg Fin.val heq
    have hsub := mod_sub_eq_of_lt n i.val d.val hilt hdlt
    rw [← hval] at hsub
    have : (i.val + n - i.val) % n = 0 := by
      have : i.val + n - i.val = n := by omega
      rw [this, Nat.mod_self]
    omega
  · rcases hmod with h1 | h2
    · left
      have h0d : (d.val + n - 0) % n = d.val := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt]
      change ((i.val + d.val) % n + n - i.val) % n = k.val + 1
      rw [mod_sub_eq_of_lt n i.val d.val hilt hdlt]
      have h1' : (d.val + n - 0) % n = k.val + 1 := h1
      rw [h0d] at h1'
      exact h1'
    · right
      have h0d : (0 + n - d.val) % n = n - d.val := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      change (i.val + n - (i.val + d.val) % n) % n = k.val + 1
      rw [mod_rev_sub_eq_of_lt n i.val d.val hilt hdlt hd0]
      have h2' : (0 + n - d.val) % n = k.val + 1 := h2
      rw [h0d] at h2'
      exact h2'

private def shiftEquiv (n : ℕ) (hn : 0 < n) (d : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + d.val) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - d.val)) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext (mod_add_cancel_right n i.val d.val i.isLt d.isLt)
  right_inv j := Fin.ext (mod_add_cancel_left n j.val d.val j.isLt d.isLt)

private lemma dvd_add_fin_iff (n : ℕ) (hn : 0 < n) (a b : Fin n) :
    ((n : ℤ) ∣ (a.val : ℤ) + (b.val : ℤ)) ↔ a = ⟨(n - b.val) % n, Nat.mod_lt _ hn⟩ := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨k, hk⟩
    ext; dsimp
    by_cases h0 : b.val = 0
    · simp only [h0, Nat.sub_zero, Nat.mod_self]
      have : (n : ℤ) ∣ (a.val : ℤ) := ⟨k, by omega⟩
      exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp this) ha
    · have hmod : (n - b.val) % n = n - b.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have haZ : (0 : ℤ) ≤ a.val := Nat.cast_nonneg _
      have hbZ1 : (1 : ℤ) ≤ b.val := by omega
      have haZn : (a.val : ℤ) < n := by exact_mod_cast ha
      have hbZn : (b.val : ℤ) < n := by exact_mod_cast hb
      have hk1 : k = 1 := by nlinarith
      subst hk1
      omega
  · rintro rfl
    by_cases h0 : b.val = 0
    · simp [h0]
    · have hmod : (n - b.val) % n = n - b.val := Nat.mod_eq_of_lt (by omega)
      refine ⟨1, ?_⟩
      simp only [hmod]; omega

private lemma dvd_sub_fin_iff (n : ℕ) (a b : Fin n) :
    ((n : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ)) ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro ⟨k, hk⟩
    have haZ : (0 : ℤ) ≤ a.val := Nat.cast_nonneg _
    have hbZ : (0 : ℤ) ≤ b.val := Nat.cast_nonneg _
    have haZn : (a.val : ℤ) < n := by exact_mod_cast ha
    have hbZn : (b.val : ℤ) < n := by exact_mod_cast hb
    have hk0 : k = 0 := by nlinarith
    subst hk0
    ext; omega
  · rintro rfl; simp

private lemma cos_neg_fin (n : ℕ) (hn : 0 < n) (a b : Fin n) :
    Real.cos (2 * Real.pi * (a.val : ℝ) * (((n - b.val) % n : ℕ) : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (a.val : ℝ) * (b.val : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  by_cases h0 : b.val = 0
  · simp [h0]
  · have hmod : (n - b.val) % n = n - b.val := Nat.mod_eq_of_lt (by have := b.isLt; omega)
    rw [hmod]
    have hcast : ((n - b.val : ℕ) : ℝ) = (n : ℝ) - (b.val : ℝ) := Nat.cast_sub (le_of_lt b.isLt)
    have harg :
        2 * Real.pi * (a.val : ℝ) * ((n - b.val : ℕ) : ℝ) / (n : ℝ) =
          -(2 * Real.pi * (a.val : ℝ) * (b.val : ℝ) / (n : ℝ)) +
            ((a.val : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hcast]; push_cast; field_simp [hn0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma cos_mod_sub_fin (n : ℕ) (hn : 0 < n) (r i d : Fin n) :
    Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (r.val : ℝ) * (((i.val + d.val) % n : ℕ) : ℝ) / (n : ℝ) -
        2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  by_cases hlt : i.val + d.val < n
  · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; ring
  · have hmod : (i.val + d.val) % n = i.val + d.val - n := by
      have hi := i.isLt; have hd := d.isLt
      have hlt' : i.val + d.val - n < n := by omega
      rw [← Nat.mod_eq_of_lt hlt']
      have : i.val + d.val = (i.val + d.val - n) + n := by omega
      conv_lhs => rw [this, Nat.add_mod_right]
    rw [hmod]
    have hsub : ((i.val + d.val - n : ℕ) : ℝ) = (i.val : ℝ) + (d.val : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (le_of_not_gt hlt)]; push_cast; ring
    have harg :
        2 * Real.pi * (r.val : ℝ) * ((i.val + d.val - n : ℕ) : ℝ) / (n : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ) +
          ((-(r.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hsub]; push_cast; field_simp [hn0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]

private lemma inv_dft_symm (n : ℕ) (hn : 0 < n) (c : Fin n → ℝ)
    (hc_symm : ∀ d : Fin n, c ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ = c d) (d : Fin n) :
    ∑ r : Fin n,
        (∑ d' : Fin n, c d' * Real.cos (2 * Real.pi * (r.val : ℝ) * (d'.val : ℝ) / (n : ℝ))) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
      (n : ℝ) * c d := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ d' : Fin n,
      ∑ r : Fin n,
          c d' * Real.cos (2 * Real.pi * (r.val : ℝ) * (d'.val : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
        c d' * (((if d' = ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ then (n : ℝ) else 0) +
          (if d' = d then (n : ℝ) else 0)) * (2 : ℝ)⁻¹) := by
    intro d'
    have hmul : ∀ r : Fin n,
        c d' * Real.cos (2 * Real.pi * (r.val : ℝ) * (d'.val : ℝ) / (n : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
        c d' * (Real.cos (2 * Real.pi * (r.val : ℝ) * (d'.val : ℝ) / (n : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) := fun r => mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum]
    have hcos := cos_mul_cos_sum_fin n hn (d'.val : ℤ) (d.val : ℤ)
    simp only [Int.cast_natCast] at hcos
    rw [hcos]
    simp only [dvd_add_fin_iff n hn d' d, dvd_sub_fin_iff n d' d]
  simp_rw [h1]
  have hsplit :
      ∑ d' : Fin n, c d' *
          (((if d' = ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ then (n : ℝ) else 0) +
            (if d' = d then (n : ℝ) else 0)) * (2 : ℝ)⁻¹) =
        (∑ d' : Fin n, c d' *
            (if d' = ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ then (n : ℝ) else 0)) * (2 : ℝ)⁻¹ +
          (∑ d' : Fin n, c d' * (if d' = d then (n : ℝ) else 0)) * (2 : ℝ)⁻¹ := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d' _ => by ring)
  rw [hsplit]
  have hs1 :
      ∑ d' : Fin n, c d' *
          (if d' = ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ then (n : ℝ) else 0) =
        c ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ * (n : ℝ) := by
    rw [Finset.sum_eq_single ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩]
    · simp
    · intro d' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ d' : Fin n, c d' * (if d' = d then (n : ℝ) else 0) = c d * (n : ℝ) := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs1, hs2, hc_symm d]; ring

private lemma parseval_symm (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ)
    (hy_symm : ∀ r : Fin n, y ⟨(n - r.val) % n, Nat.mod_lt _ hn⟩ = y r) :
    ∑ d : Fin n,
        (∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) ^ 2 =
      (n : ℝ) * ∑ r : Fin n, (y r) ^ 2 := by
  have hsq : ∀ d : Fin n,
      (∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) ^ 2 =
        ∑ r : Fin n, y r *
          ((∑ r' : Fin n, y r' * Real.cos (2 * Real.pi * (d.val : ℝ) * (r'.val : ℝ) / (n : ℝ))) *
            Real.cos (2 * Real.pi * (d.val : ℝ) * (r.val : ℝ) / (n : ℝ))) := by
    intro d
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have harg : ∀ a : Fin n,
        2 * Real.pi * (a.val : ℝ) * (d.val : ℝ) / (n : ℝ) =
          2 * Real.pi * (d.val : ℝ) * (a.val : ℝ) / (n : ℝ) := fun a => by ring
    simp_rw [harg]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.mul_sum, inv_dft_symm n hn y hy_symm r]
  ring

private lemma symm_sum_le_double (n : ℕ) (hn : 0 < n) (f : Fin n → ℝ)
    (hf0 : f ⟨0, hn⟩ = 1) (hf_nonneg : ∀ d : Fin n, 0 ≤ f d)
    (hf_symm : ∀ d : Fin n, f ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ = f d) :
    ∑ d : Fin n, f d ≤
      1 + 2 * ∑ k : Fin (n / 2), f ⟨k.val + 1, by have := k.isLt; omega⟩ := by
  have hpw : ∀ d : Fin n,
      f d ≤ (if d = ⟨0, hn⟩ then f d else 0) +
        ∑ k : Fin (n / 2),
          ((if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
           (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0)) := by
    intro d
    have hnon : ∀ k : Fin (n / 2),
        0 ≤ (if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
          (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0) := by
      intro k
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact hf_nonneg d
        · exact le_rfl
      · split_ifs
        · exact hf_nonneg d
        · exact le_rfl
    have hsum0 : 0 ≤ ∑ k : Fin (n / 2),
        ((if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
         (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0)) :=
      Finset.sum_nonneg (fun k _ => hnon k)
    by_cases h0 : d = ⟨0, hn⟩
    · have hif0 : (if d = ⟨0, hn⟩ then f d else 0) = f d := by simp [h0]
      linarith
    · have hd0 : d.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hdlt : d.val < n := d.isLt
      simp only [h0, ↓reduceIte, zero_add]
      by_cases hle : d.val ≤ n / 2
      · let k0 : Fin (n / 2) := ⟨d.val - 1, by omega⟩
        have h1 := Finset.single_le_sum
          (f := fun k : Fin (n / 2) =>
            (if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
            (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0))
          (fun k _ => hnon k) (Finset.mem_univ k0)
        have heq : d = ⟨k0.val + 1, by have := k0.isLt; omega⟩ := by
          ext; simp [k0]; omega
        have h2 : 0 ≤ if d = ⟨(n - (k0.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0 := by
          split_ifs
          · exact hf_nonneg d
          · exact le_rfl
        have hif : (if d = ⟨k0.val + 1, by have := k0.isLt; omega⟩ then f d else 0) = f d := by
          simp [heq]
        linarith
      · let k0 : Fin (n / 2) := ⟨n - d.val - 1, by omega⟩
        have h1 := Finset.single_le_sum
          (f := fun k : Fin (n / 2) =>
            (if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
            (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0))
          (fun k _ => hnon k) (Finset.mem_univ k0)
        have heq : d = ⟨(n - (k0.val + 1)) % n, Nat.mod_lt _ hn⟩ := by
          ext; dsimp [k0]
          have hsub : n - (n - d.val - 1 + 1) = d.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hdlt]
        have h2 : 0 ≤ if d = ⟨k0.val + 1, by have := k0.isLt; omega⟩ then f d else 0 := by
          split_ifs
          · exact hf_nonneg d
          · exact le_rfl
        have hif :
            (if d = ⟨(n - (k0.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0) = f d := by
          simp [heq]
        linarith
  have hsum := Finset.sum_le_sum (fun d (_ : d ∈ Finset.univ) => hpw d)
  rw [Finset.sum_add_distrib] at hsum
  have hs0 : ∑ d : Fin n, (if d = ⟨0, hn⟩ then f d else 0) = 1 := by
    rw [Finset.sum_ite_eq' Finset.univ ⟨0, hn⟩ f]
    simp [hf0]
  have hs1 :
      ∑ d : Fin n, ∑ k : Fin (n / 2),
          ((if d = ⟨k.val + 1, by have := k.isLt; omega⟩ then f d else 0) +
           (if d = ⟨(n - (k.val + 1)) % n, Nat.mod_lt _ hn⟩ then f d else 0)) =
        2 * ∑ k : Fin (n / 2), f ⟨k.val + 1, by have := k.isLt; omega⟩ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsym := hf_symm ⟨k.val + 1, by have := k.isLt; omega⟩
    dsimp only at hsym
    linarith
  linarith

private lemma parseval_half_bound (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ)
    (hy_sum : ∑ r : Fin n, y r = 1)
    (hy_symm : ∀ r : Fin n, y ⟨(n - r.val) % n, Nat.mod_lt _ hn⟩ = y r) :
    (n : ℝ) * ∑ r : Fin n, (y r) ^ 2 ≤
      1 + 2 * ∑ k : Fin (n / 2),
        (∑ r : Fin n,
          y r * Real.cos (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 := by
  rw [← parseval_symm n hn y hy_symm]
  let f : Fin n → ℝ := fun d =>
    (∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) ^ 2
  have hf0 : f ⟨0, hn⟩ = 1 := by
    simp only [f, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, hy_sum, one_pow]
  have hf_symm : ∀ d : Fin n, f ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ = f d := by
    intro d
    simp only [f]
    have hinner :
        ∑ r : Fin n,
            y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (((n - d.val) % n : ℕ) : ℝ) / (n : ℝ)) =
          ∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [cos_neg_fin n hn r d]
    rw [hinner]
  exact symm_sum_le_double n hn f hf0 (fun d => sq_nonneg _) hf_symm

private lemma circulant_reduction (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (hpsd : X.PosSemidef) (htr : X.trace = 1)
    (hzero : ∀ i j, Adj n x i j → X i j = 0) :
    ∃ y : Fin n → ℝ,
      (∀ r, 0 ≤ y r) ∧
      (∑ r, y r = 1) ∧
      (∀ k : Fin (n / 2), x k = true →
        ∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) =
          0) ∧
      (∑ i, ∑ j, X i j = ∑ r, y r * gVec n x r) ∧
      ((n : ℝ) * ∑ r, (y r) ^ 2 ≤
        1 + 2 * ∑ k : Fin (n / 2),
          (∑ r : Fin n,
            y r * Real.cos (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  let c : Fin n → ℝ := fun d =>
    (∑ i : Fin n, X i (shiftEquiv n hn d i)) / (n : ℝ)
  let y : Fin n → ℝ := fun r =>
    ∑ d : Fin n, c d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))
  have hc0 : c ⟨0, hn⟩ = 1 / (n : ℝ) := by
    simp only [c]
    have hsum : ∑ i : Fin n, X i (shiftEquiv n hn ⟨0, hn⟩ i) = X.trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1; ext; simp [shiftEquiv, Nat.mod_eq_of_lt i.isLt]
    rw [hsum, htr]
  have hsymm_X : ∀ i j : Fin n, X i j = X j i := by
    intro i j
    have := congrFun (congrFun hpsd.isHermitian j) i
    simpa [Matrix.conjTranspose] using this
  have hc_symm : ∀ d : Fin n, c ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ = c d := by
    intro d
    simp only [c]
    congr 1
    rw [← Equiv.sum_comp (shiftEquiv n hn d)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hfin : shiftEquiv n hn ⟨(n - d.val) % n, Nat.mod_lt _ hn⟩ (shiftEquiv n hn d i) = i := by
      ext
      simp only [shiftEquiv, Equiv.coe_fn_mk]
      by_cases h0 : d.val = 0
      · simp [h0, Nat.mod_eq_of_lt i.isLt]
      · have hmod : (n - d.val) % n = n - d.val := Nat.mod_eq_of_lt (by have := d.isLt; omega)
        rw [hmod]
        exact mod_add_cancel_right n i.val d.val i.isLt d.isLt
    rw [hfin, hsymm_X]
  have hc_zero : ∀ d : Fin n, Adj n x ⟨0, hn⟩ d → c d = 0 := by
    intro d hadj
    simp only [c]
    have hsum : ∑ i : Fin n, X i (shiftEquiv n hn d i) = 0 :=
      Finset.sum_eq_zero (fun i _ => hzero i _ (adj_shift n hn x i d hadj))
    rw [hsum, zero_div]
  have hy_nonneg : ∀ r : Fin n, 0 ≤ y r := by
    intro r
    have hrew : (n : ℝ) * y r =
        ∑ i : Fin n, ∑ j : Fin n,
          X i j * Real.cos (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (n : ℝ) -
            2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ)) := by
      simp only [y, c, Finset.mul_sum]
      have h1 : ∀ d : Fin n,
          (n : ℝ) *
            ((∑ i : Fin n, X i (shiftEquiv n hn d i)) / (n : ℝ) *
              Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) =
          ∑ i : Fin n,
            X i (shiftEquiv n hn d i) *
              Real.cos (2 * Real.pi * (r.val : ℝ) * ((shiftEquiv n hn d i).val : ℝ) / (n : ℝ) -
                2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ)) := by
        intro d
        rw [← mul_assoc, mul_div_cancel₀ _ hn0, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [cos_mod_sub_fin n hn r i d]
        rfl
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hcomm : ∀ d : Fin n, shiftEquiv n hn d i = shiftEquiv n hn i d := by
        intro d; ext; simp [shiftEquiv, Nat.add_comm]
      simp_rw [hcomm]
      exact Equiv.sum_comp (shiftEquiv n hn i) (fun j =>
        X i j * Real.cos (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (n : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ)))
    let u : Fin n → ℝ := fun i => Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ))
    let v : Fin n → ℝ := fun i => Real.sin (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (n : ℝ))
    have quad_nonneg : ∀ w : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * X i j * w j := by
      intro w
      have hq := hpsd.dotProduct_mulVec_nonneg w
      have heq : dotProduct (star w) (Matrix.mulVec X w) =
          ∑ i : Fin n, ∑ j : Fin n, w i * X i j * w j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      linarith
    have hu : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * X i j * u j := quad_nonneg u
    have hv : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * X i j * v j := quad_nonneg v
    have hsplit : (n : ℝ) * y r =
        (∑ i : Fin n, ∑ j : Fin n, u i * X i j * u j) +
          (∑ i : Fin n, ∑ j : Fin n, v i * X i j * v j) := by
      rw [hrew, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [u, v, Real.cos_sub]; ring
    exact nonneg_of_mul_nonneg_right (by linarith) (Nat.cast_pos.mpr hn)
  have hy_sum : ∑ r : Fin n, y r = 1 := by
    simp only [y]
    rw [Finset.sum_comm]
    have h1 : ∀ d : Fin n,
        ∑ r : Fin n, c d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
          c d * if (n : ℤ) ∣ (d.val : ℤ) then (n : ℝ) else 0 := by
      intro d
      have hcos := cos_sum_fin n hn (d.val : ℤ)
      simp only [Int.cast_natCast] at hcos
      rw [← Finset.mul_sum, hcos]
    simp_rw [h1]
    have hdiv : ∀ d : Fin n, ((n : ℤ) ∣ (d.val : ℤ)) ↔ d = ⟨0, hn⟩ := by
      intro d
      constructor
      · intro h
        exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp h) d.isLt)
      · rintro rfl; exact dvd_zero _
    simp only [hdiv]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [↓reduceIte, hc0, one_div, inv_mul_cancel₀ hn0]
    · intro d _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinv : ∀ d : Fin n,
      ∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) =
        (n : ℝ) * c d := fun d => inv_dft_symm n hn c hc_symm d
  have hobj : ∑ i : Fin n, ∑ j : Fin n, X i j = ∑ r : Fin n, y r * gVec n x r := by
    have hlhs : ∑ i : Fin n, ∑ j : Fin n, X i j = (n : ℝ) * ∑ d : Fin n, c d := by
      simp only [c, Finset.mul_sum]
      simp_rw [mul_div_cancel₀ _ hn0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hcomm : ∀ d : Fin n, shiftEquiv n hn d i = shiftEquiv n hn i d := by
        intro d; ext; simp [shiftEquiv, Nat.add_comm]
      simp_rw [hcomm]
      exact (Equiv.sum_comp (shiftEquiv n hn i) (fun j => X i j)).symm
    have hrhs : ∑ r : Fin n, y r * gVec n x r = (n : ℝ) * ∑ d : Fin n, bSign n x d * c d := by
      simp only [gVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have h1 :
          ∑ r : Fin n,
              y r * (bSign n x d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))) =
            bSign n x d *
              ∑ r : Fin n, y r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      rw [h1, hinv d]; ring
    rw [hlhs, hrhs]
    congr 1
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases h0 : d.val = 0
    · have hb1 : bSign n x d = 1 := by unfold bSign; simp [h0]
      rw [hb1, one_mul]
    · by_cases hadj : Adj n x ⟨0, hn⟩ d
      · rw [hc_zero d hadj, mul_zero]
      · rw [bSign_eq_one_of_not_adj n hn x d h0 hadj, one_mul]
  have hy_symm : ∀ r : Fin n, y ⟨(n - r.val) % n, Nat.mod_lt _ hn⟩ = y r := by
    intro r
    simp only [y]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have h1 : 2 * Real.pi * (((n - r.val) % n : ℕ) : ℝ) * (d.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (d.val : ℝ) * (((n - r.val) % n : ℕ) : ℝ) / (n : ℝ) := by ring
    have h2 : 2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ) =
        2 * Real.pi * (d.val : ℝ) * (r.val : ℝ) / (n : ℝ) := by ring
    rw [h1, h2, cos_neg_fin n hn d r]
  refine ⟨y, hy_nonneg, hy_sum, ?_, hobj, ?_⟩
  · intro k hxk
    have hklt : k.val + 1 < n := by have := k.isLt; omega
    let d : Fin n := ⟨k.val + 1, hklt⟩
    have hadj : Adj n x ⟨0, hn⟩ d := by
      refine ⟨?_, k, hxk, Or.inl ?_⟩
      · intro heq; have := congrArg Fin.val heq; simp [d] at this
      · simp [d, Nat.mod_eq_of_lt hklt]
    have hinv_d := hinv d
    rw [hc_zero d hadj, mul_zero] at hinv_d
    exact hinv_d
  · exact parseval_half_bound n hn y hy_sum hy_symm

/-! ## Section 2: Elementary Exponential Inequalities and Finite Chernoff-Hoeffding Bounds -/

private lemma exp_add_exp_neg_le (a : ℝ) :
    Real.exp a + Real.exp (-a) ≤ 2 * Real.exp (2 * a ^ 2) := by
  by_cases h : |a| ≤ (1 : ℝ) / 2
  · have ha1 : 0 < 1 - a := by linarith [(abs_le.mp h).2]
    have ha2 : 0 < 1 + a := by linarith [(abs_le.mp h).1]
    have he1 : Real.exp a ≤ (1 - a)⁻¹ := by
      have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
      rw [← inv_inv (Real.exp a), ← Real.exp_neg]
      exact inv_anti₀ ha1 h1
    have he2 : Real.exp (-a) ≤ (1 + a)⁻¹ := by
      have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      rw [Real.exp_neg]
      exact inv_anti₀ ha2 h1
    have hsum : (1 - a)⁻¹ + (1 + a)⁻¹ = 2 * (1 - a ^ 2)⁻¹ := by
      have hne1 : 1 - a ≠ 0 := ne_of_gt ha1
      have hne2 : 1 + a ≠ 0 := ne_of_gt ha2
      have hne3 : 1 - a ^ 2 ≠ 0 := by nlinarith
      field_simp [hne1, hne2, hne3]; ring
    have ha2_le : a ^ 2 ≤ (1 : ℝ) / 4 := by
      have := (abs_le.mp h).1; have := (abs_le.mp h).2; nlinarith
    have h1a2_pos : 0 < 1 - a ^ 2 := by linarith
    have hinv_le : (1 - a ^ 2)⁻¹ ≤ Real.exp (2 * a ^ 2) := by
      rw [inv_le_comm₀ h1a2_pos (Real.exp_pos _)]
      have hexp : 1 + 2 * a ^ 2 ≤ Real.exp (2 * a ^ 2) := by
        linarith [Real.add_one_le_exp (2 * a ^ 2)]
      have hmul : 1 ≤ (1 - a ^ 2) * (1 + 2 * a ^ 2) := by nlinarith
      have hle : (Real.exp (2 * a ^ 2))⁻¹ ≤ 1 - a ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [Real.exp_pos (2 * a ^ 2)]
      exact hle
    linarith
  · have hgt : (1 : ℝ) / 2 < |a| := lt_of_not_ge h
    have h1 : a ≤ 2 * a ^ 2 := by
      have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
      have : |a| ≤ 2 * |a| ^ 2 := by nlinarith
      linarith [le_abs_self a]
    have h2 : -a ≤ 2 * a ^ 2 := by
      have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
      have : |a| ≤ 2 * |a| ^ 2 := by nlinarith
      linarith [neg_le_abs a]
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]

private lemma exp_le_quad_half (u : ℝ) (hu2 : u ≤ (1 : ℝ) / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hq : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ih' hprod_nonneg (le_trans hfa hfga)

private lemma rademacher_mgf (m : ℕ) (w : Fin m → ℝ) (W : ℝ) (hW : ∀ k, |w k| ≤ W) (t : ℝ) :
    ∑ x : Fin m → Bool, Real.exp (t * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) ≤
      (2 : ℝ) ^ m * Real.exp (2 * t ^ 2 * (m : ℝ) * W ^ 2) := by
  have hprod :
      ∑ x : Fin m → Bool, Real.exp (t * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) =
        ∏ k : Fin m, (Real.exp (t * w k) + Real.exp (-(t * w k))) := by
    have h1 : ∀ x : Fin m → Bool,
        Real.exp (t * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) =
          ∏ k : Fin m, Real.exp (t * ((if x k then (-1 : ℝ) else 1) * w k)) := by
      intro x
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [h1]
    have hps := (Fintype.prod_sum (fun (k : Fin m) (b : Bool) =>
      Real.exp (t * ((if b then (-1 : ℝ) else 1) * w k)))).symm
    rw [hps]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp [add_comm]
  rw [hprod]
  have hfactor : ∀ k : Fin m,
      Real.exp (t * w k) + Real.exp (-(t * w k)) ≤ 2 * Real.exp (2 * t ^ 2 * W ^ 2) := by
    intro k
    have h1 := exp_add_exp_neg_le (t * w k)
    have hsq : (t * w k) ^ 2 ≤ t ^ 2 * W ^ 2 := by
      have hw : (w k) ^ 2 ≤ W ^ 2 := by
        have hW0 : 0 ≤ W := le_trans (abs_nonneg _) (hW k)
        nlinarith [sq_abs (w k), hW k, abs_nonneg (w k)]
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hw (sq_nonneg t)
    have h2 : Real.exp (2 * (t * w k) ^ 2) ≤ Real.exp (2 * t ^ 2 * W ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hle :
      ∏ k : Fin m, (Real.exp (t * w k) + Real.exp (-(t * w k))) ≤
        ∏ _k : Fin m, (2 * Real.exp (2 * t ^ 2 * W ^ 2)) := by
    refine prod_le_prod_nonneg Finset.univ _ _ (fun k _ => by positivity) (fun k _ => hfactor k)
  calc ∏ k : Fin m, (Real.exp (t * w k) + Real.exp (-(t * w k)))
      ≤ ∏ _k : Fin m, (2 * Real.exp (2 * t ^ 2 * W ^ 2)) := hle
    _ = (2 * Real.exp (2 * t ^ 2 * W ^ 2)) ^ m := by simp
    _ = (2 : ℝ) ^ m * (Real.exp (2 * t ^ 2 * W ^ 2)) ^ m := by rw [mul_pow]
    _ = (2 : ℝ) ^ m * Real.exp (2 * t ^ 2 * (m : ℝ) * W ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

private lemma rademacher_tail (m : ℕ) (hm : 0 < m) (w : Fin m → ℝ) (W : ℝ) (hWpos : 0 < W)
    (hW : ∀ k, |w k| ≤ W) (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun x : Fin m → Bool =>
        u ≤ |∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ m * Real.exp (-(u ^ 2 / (8 * (m : ℝ) * W ^ 2))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let t : ℝ := u / (4 * (m : ℝ) * W ^ 2)
  have ht0 : 0 ≤ t := by positivity
  have hpos_tail : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ((Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ sgn * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k)).card : ℝ) ≤
        (2 : ℝ) ^ m * Real.exp (-(u ^ 2 / (8 * (m : ℝ) * W ^ 2))) := by
    intro sgn hsgn
    let S : Finset (Fin m → Bool) := Finset.univ.filter (fun x =>
      u ≤ sgn * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k)
    have hmarkov :
        (S.card : ℝ) * Real.exp (t * u) ≤
          ∑ x : Fin m → Bool,
            Real.exp ((t * sgn) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) := by
      calc (S.card : ℝ) * Real.exp (t * u)
          = ∑ _x ∈ S, Real.exp (t * u) := by simp
        _ ≤ ∑ x ∈ S, Real.exp ((t * sgn) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hxu : u ≤ sgn * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k :=
              (Finset.mem_filter.mp hx).2
            apply Real.exp_le_exp.mpr
            calc t * u ≤ t * (sgn * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) :=
                  mul_le_mul_of_nonneg_left hxu ht0
              _ = (t * sgn) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k := by ring
        _ ≤ ∑ x : Fin m → Bool,
              Real.exp ((t * sgn) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
    have hmgf := rademacher_mgf m w W hW (t * sgn)
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hts : 2 * (t * sgn) ^ 2 * (m : ℝ) * W ^ 2 - t * u = -(u ^ 2 / (8 * (m : ℝ) * W ^ 2)) := by
      simp only [t, mul_pow, hsgn2, mul_one]
      have hden : (m : ℝ) ≠ 0 := ne_of_gt hm0
      have hWne : W ≠ 0 := ne_of_gt hWpos
      field_simp [hden, hWne]; ring
    have hbound : (S.card : ℝ) * Real.exp (t * u) ≤
        (2 : ℝ) ^ m * Real.exp (2 * (t * sgn) ^ 2 * (m : ℝ) * W ^ 2) := le_trans hmarkov hmgf
    have hdiv : (S.card : ℝ) ≤
        (2 : ℝ) ^ m * Real.exp (2 * (t * sgn) ^ 2 * (m : ℝ) * W ^ 2) * Real.exp (-(t * u)) := by
      have h1 := mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos (-(t * u))))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      exact h1
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hts] at hdiv
    exact hdiv
  have hsub :
      Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ |∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k|) ⊆
        Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ (1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) ∪
        Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ (-1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k) := by
    intro x hx
    have habs := (Finset.mem_filter.mp hx).2
    rcases le_abs.mp habs with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hcard :
      ((Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ |∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k|)).card : ℝ) ≤
        ((Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ (1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k)).card : ℝ) +
        ((Finset.univ.filter (fun x : Fin m → Bool =>
          u ≤ (-1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k)).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Finset.univ.filter (fun x : Fin m → Bool =>
        u ≤ (1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k))
      (Finset.univ.filter (fun x : Fin m → Bool =>
        u ≤ (-1 : ℝ) * ∑ k : Fin m, (if x k then (-1 : ℝ) else 1) * w k))
    exact_mod_cast le_trans h1 h2
  have hb1 := hpos_tail 1 (Or.inl rfl)
  have hb2 := hpos_tail (-1) (Or.inr rfl)
  linarith

/-! ## Section 3: One-Level Maurey Sampling and Dense Subsampled Cosine RIP -/

private noncomputable def cosMat (n : ℕ) (k : Fin (n / 2)) (r : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))

private def binLog (n : ℕ) : ℕ :=
  if _h : n < 2 then 0 else binLog (n / 2) + 1
termination_by n

private lemma binLog_pow_le : ∀ n : ℕ, 1 ≤ n → 2 ^ binLog n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [binLog]
    split_ifs with hlt
    · simp; omega
    · have hhalf : n / 2 < n := by omega
      have hge1 : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hhalf hge1
      rw [pow_succ']
      omega

private lemma lt_binLog_pow_succ : ∀ n : ℕ, n < 2 ^ (binLog n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [binLog]
    split_ifs with hlt
    · simp; omega
    · have hrec := ih (n / 2) (by omega)
      rw [pow_succ']
      omega

private lemma dyadic_bucket_exists : ∀ (D : ℕ) (v : ℝ), 0 ≤ v → v ≤ 1 →
    v ≤ (2 : ℝ)⁻¹ ^ D ∨
      ∃ j : Fin D, (2 : ℝ)⁻¹ ^ (j.val + 1) < v ∧ v ≤ (2 : ℝ)⁻¹ ^ j.val := by
  intro D
  induction D with
  | zero =>
    intro v _ hv1
    left; simpa using hv1
  | succ D ih =>
    intro v hv0 hv1
    by_cases hle : v ≤ (2 : ℝ)⁻¹ ^ D
    · by_cases hle2 : v ≤ (2 : ℝ)⁻¹ ^ (D + 1)
      · exact Or.inl hle2
      · exact Or.inr ⟨⟨D, Nat.lt_succ_self D⟩, lt_of_not_ge hle2, hle⟩
    · rcases ih v hv0 hv1 with hbad | ⟨j, hj1, hj2⟩
      · exact absurd hbad hle
      · exact Or.inr ⟨j.castSucc, hj1, hj2⟩

private lemma weighted_hoeffding_row (n L : ℕ) (hL : 0 < L)
    (y a : Fin n → ℝ) (hy0 : ∀ r, 0 ≤ y r) (hy1 : ∑ r, y r = 1)
    (ha : ∀ r, |a r| ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ (1 : ℝ) / 4) :
    ∑ F ∈ Finset.univ.filter (fun F : Fin L → Fin n =>
        η ≤ |(∑ s : Fin L, a (F s)) / (L : ℝ) - ∑ r : Fin n, y r * a r|),
        (∏ s : Fin L, y (F s)) ≤
      2 * Real.exp (-((L : ℝ) * η ^ 2 / 32)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  let μ : ℝ := ∑ r : Fin n, y r * a r
  let W : (Fin L → Fin n) → ℝ := fun F => ∏ s : Fin L, y (F s)
  have hW0 : ∀ F, 0 ≤ W F := fun F => Finset.prod_nonneg (fun s _ => hy0 (F s))
  have hμ_abs : |μ| ≤ 1 := by
    calc |μ| = |∑ r : Fin n, y r * a r| := rfl
      _ ≤ ∑ r : Fin n, |y r * a r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n, y r := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [abs_mul, abs_of_nonneg (hy0 r)]
          have := mul_le_mul_of_nonneg_left (ha r) (hy0 r)
          linarith
      _ = 1 := hy1
  have hdiff_abs : ∀ r : Fin n, |a r - μ| ≤ 2 := by
    intro r
    have h1 := abs_sub (a r) μ
    linarith [ha r, hμ_abs]
  have hmgf : ∀ t : ℝ, |t| ≤ (1 : ℝ) / 4 →
      ∑ F : Fin L → Fin n, W F * Real.exp (t * ∑ s : Fin L, (a (F s) - μ)) ≤
        Real.exp (8 * (L : ℝ) * t ^ 2) := by
    intro t ht
    have hprod :
        ∑ F : Fin L → Fin n, W F * Real.exp (t * ∑ s : Fin L, (a (F s) - μ)) =
          ∏ _s : Fin L, (∑ r : Fin n, y r * Real.exp (t * (a r - μ))) := by
      have h1 : ∀ F : Fin L → Fin n,
          W F * Real.exp (t * ∑ s : Fin L, (a (F s) - μ)) =
            ∏ s : Fin L, (y (F s) * Real.exp (t * (a (F s) - μ))) := by
        intro F
        simp only [W, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      simp_rw [h1]
      exact (Fintype.prod_sum (fun (_s : Fin L) (r : Fin n) =>
        y r * Real.exp (t * (a r - μ)))).symm
    rw [hprod]
    have hone : ∑ r : Fin n, y r * Real.exp (t * (a r - μ)) ≤ Real.exp (8 * t ^ 2) := by
      have hterm : ∀ r : Fin n,
          y r * Real.exp (t * (a r - μ)) ≤
            y r * (1 + t * (a r - μ) + 8 * t ^ 2) := by
        intro r
        refine mul_le_mul_of_nonneg_left ?_ (hy0 r)
        have hu : t * (a r - μ) ≤ (1 : ℝ) / 2 := by
          have habs : |t * (a r - μ)| ≤ (1 : ℝ) / 2 := by
            rw [abs_mul]
            have h1 := mul_le_mul ht (hdiff_abs r) (abs_nonneg _) (by positivity)
            linarith
          exact le_trans (le_abs_self _) habs
        have hq := exp_le_quad_half (t * (a r - μ)) hu
        have hsq : (t * (a r - μ)) ^ 2 ≤ 4 * t ^ 2 := by
          have hd2 : (a r - μ) ^ 2 ≤ 4 := by
            have := hdiff_abs r
            nlinarith [sq_abs (a r - μ), abs_nonneg (a r - μ)]
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_left hd2 (sq_nonneg t)
          linarith
        linarith
      have hsum_le : ∑ r : Fin n, y r * Real.exp (t * (a r - μ)) ≤
          ∑ r : Fin n, y r * (1 + t * (a r - μ) + 8 * t ^ 2) :=
        Finset.sum_le_sum (fun r _ => hterm r)
      have hsum_eq : ∑ r : Fin n, y r * (1 + t * (a r - μ) + 8 * t ^ 2) = 1 + 8 * t ^ 2 := by
        have hrew : ∀ r : Fin n,
            y r * (1 + t * (a r - μ) + 8 * t ^ 2) =
              y r * (1 + 8 * t ^ 2) + t * (y r * a r) - (t * μ) * y r := fun r => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hy1]
        change 1 * (1 + 8 * t ^ 2) + t * μ - t * μ * 1 = 1 + 8 * t ^ 2
        ring
      have hexp : 1 + 8 * t ^ 2 ≤ Real.exp (8 * t ^ 2) := by
        linarith [Real.add_one_le_exp (8 * t ^ 2)]
      linarith
    calc ∏ _s : Fin L, (∑ r : Fin n, y r * Real.exp (t * (a r - μ)))
        ≤ ∏ _s : Fin L, Real.exp (8 * t ^ 2) :=
          prod_le_prod_nonneg Finset.univ _ _
            (fun _ _ => Finset.sum_nonneg
              (fun r _ => mul_nonneg (hy0 r) (le_of_lt (Real.exp_pos _))))
            (fun _ _ => hone)
      _ = (Real.exp (8 * t ^ 2)) ^ L := by simp
      _ = Real.exp (8 * (L : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hside : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∑ F ∈ Finset.univ.filter (fun F : Fin L → Fin n =>
          η ≤ sgn * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)), W F ≤
        Real.exp (-((L : ℝ) * η ^ 2 / 32)) := by
    intro sgn hsgn
    let t : ℝ := η / 16
    have ht0 : 0 ≤ t := by positivity
    have ht_abs : |t * sgn| ≤ (1 : ℝ) / 4 := by
      rw [abs_mul, abs_of_nonneg ht0]
      have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rw [hs1, mul_one]; simp only [t]; linarith
    let S : Finset (Fin L → Fin n) := Finset.univ.filter (fun F =>
      η ≤ sgn * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ))
    have hmarkov : (∑ F ∈ S, W F) * Real.exp (t * ((L : ℝ) * η)) ≤
        ∑ F : Fin L → Fin n, W F * Real.exp ((t * sgn) * ∑ s : Fin L, (a (F s) - μ)) := by
      rw [Finset.sum_mul]
      calc ∑ F ∈ S, W F * Real.exp (t * ((L : ℝ) * η))
          ≤ ∑ F ∈ S, W F * Real.exp ((t * sgn) * ∑ s : Fin L, (a (F s) - μ)) := by
            refine Finset.sum_le_sum (fun F hF => ?_)
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hW0 F)
            have hcond := (Finset.mem_filter.mp hF).2
            have hsum_sub : ∑ s : Fin L, (a (F s) - μ) = (∑ s : Fin L, a (F s)) - (L : ℝ) * μ := by
              rw [Finset.sum_sub_distrib]; simp
            have hmulL : (L : ℝ) * η ≤ sgn * ∑ s : Fin L, (a (F s) - μ) := by
              have h1 := mul_le_mul_of_nonneg_left hcond (le_of_lt hLpos)
              have h2 : (L : ℝ) * (sgn * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)) =
                  sgn * ∑ s : Fin L, (a (F s) - μ) := by
                rw [hsum_sub]; field_simp [hLne]
              linarith
            have h3 := mul_le_mul_of_nonneg_left hmulL ht0
            linarith
        _ ≤ ∑ F : Fin L → Fin n, W F * Real.exp ((t * sgn) * ∑ s : Fin L, (a (F s) - μ)) :=
            Finset.sum_le_univ_sum_of_nonneg
              (fun F => mul_nonneg (hW0 F) (le_of_lt (Real.exp_pos _)))
    have hbound := le_trans hmarkov (hmgf (t * sgn) ht_abs)
    have hdiv : ∑ F ∈ S, W F ≤
        Real.exp (8 * (L : ℝ) * (t * sgn) ^ 2) * Real.exp (-(t * ((L : ℝ) * η))) := by
      have h1 := mul_le_mul_of_nonneg_right hbound
        (le_of_lt (Real.exp_pos (-(t * ((L : ℝ) * η)))))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      exact h1
    rw [← Real.exp_add] at hdiv
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hexp_eq :
        8 * (L : ℝ) * (t * sgn) ^ 2 + -(t * ((L : ℝ) * η)) = -((L : ℝ) * η ^ 2 / 32) := by
      simp only [t, mul_pow, hsgn2, mul_one]; ring
    rw [hexp_eq] at hdiv
    exact hdiv
  have hsub :
      Finset.univ.filter (fun F : Fin L → Fin n =>
          η ≤ |(∑ s : Fin L, a (F s)) / (L : ℝ) - μ|) ⊆
        Finset.univ.filter (fun F : Fin L → Fin n =>
          η ≤ (1 : ℝ) * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)) ∪
        Finset.univ.filter (fun F : Fin L → Fin n =>
          η ≤ (-1 : ℝ) * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)) := by
    intro F hF
    rcases le_abs.mp (Finset.mem_filter.mp hF).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => hW0 F)
  have hle2 := sum_union_le_nonneg
    (Finset.univ.filter (fun F : Fin L → Fin n =>
      η ≤ (1 : ℝ) * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)))
    (Finset.univ.filter (fun F : Fin L → Fin n =>
      η ≤ (-1 : ℝ) * ((∑ s : Fin L, a (F s)) / (L : ℝ) - μ)))
    W hW0
  have hb1 := hside 1 (Or.inl rfl)
  have hb2 := hside (-1) (Or.inr rfl)
  linarith

private lemma exists_maurey_exact (n L : ℕ) (hL : 0 < L)
    (y : Fin n → ℝ) (hy0 : ∀ r, 0 ≤ y r) (hy1 : ∑ r, y r = 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ (1 : ℝ) / 4)
    (hsmall : 2 * ((n / 2 : ℕ) : ℝ) * Real.exp (-((L : ℝ) * η ^ 2 / 32)) < 1) :
    ∃ F : Fin L → Fin n, ∀ k : Fin (n / 2),
      |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) - ∑ r : Fin n, y r * cosMat n k r| < η := by
  let W : (Fin L → Fin n) → ℝ := fun F => ∏ s : Fin L, y (F s)
  have hW0 : ∀ F, 0 ≤ W F := fun F => Finset.prod_nonneg (fun s _ => hy0 (F s))
  have hWsum : ∑ F : Fin L → Fin n, W F = 1 := by
    have hps := (Fintype.prod_sum (fun (_s : Fin L) (r : Fin n) => y r)).symm
    change ∑ F : Fin L → Fin n, ∏ s : Fin L, y (F s) = 1
    rw [hps]
    simp [hy1]
  let Bad : (Fin L → Fin n) → Finset (Fin (n / 2)) := fun F =>
    Finset.univ.filter (fun k : Fin (n / 2) =>
      η ≤ |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) - ∑ r : Fin n, y r * cosMat n k r|)
  have hexp_bad : ∑ F : Fin L → Fin n, W F * ((Bad F).card : ℝ) < 1 := by
    have hswap : ∑ F : Fin L → Fin n, W F * ((Bad F).card : ℝ) =
        ∑ k : Fin (n / 2),
          ∑ F ∈ Finset.univ.filter (fun F : Fin L → Fin n =>
            η ≤ |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) -
              ∑ r : Fin n, y r * cosMat n k r|), W F := by
      have h1 : ∀ F : Fin L → Fin n,
          W F * ((Bad F).card : ℝ) =
            ∑ k : Fin (n / 2),
              if η ≤ |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) -
                ∑ r : Fin n, y r * cosMat n k r| then W F else 0 := by
        intro F
        simp only [Bad, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_filter]
    rw [hswap]
    have hrow : ∀ k : Fin (n / 2),
        ∑ F ∈ Finset.univ.filter (fun F : Fin L → Fin n =>
          η ≤ |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) -
            ∑ r : Fin n, y r * cosMat n k r|), W F ≤
          2 * Real.exp (-((L : ℝ) * η ^ 2 / 32)) := fun k =>
      weighted_hoeffding_row n L hL y (cosMat n k) hy0 hy1
        (fun r => Real.abs_cos_le_one _) η hη0 hη1
    calc ∑ k : Fin (n / 2),
            ∑ F ∈ Finset.univ.filter (fun F : Fin L → Fin n =>
              η ≤ |(∑ s : Fin L, cosMat n k (F s)) / (L : ℝ) -
                ∑ r : Fin n, y r * cosMat n k r|), W F
        ≤ ∑ _k : Fin (n / 2), (2 * Real.exp (-((L : ℝ) * η ^ 2 / 32))) :=
          Finset.sum_le_sum (fun k _ => hrow k)
      _ = 2 * ((n / 2 : ℕ) : ℝ) * Real.exp (-((L : ℝ) * η ^ 2 / 32)) := by
          simp; ring
      _ < 1 := hsmall
  by_contra hall
  push Not at hall
  have hge1 : ∀ F : Fin L → Fin n, 1 ≤ ((Bad F).card : ℝ) := by
    intro F
    rcases hall F with ⟨k, hk⟩
    have hmem : k ∈ Bad F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hpos : 0 < (Bad F).card := Finset.card_pos.mpr ⟨k, hmem⟩
    exact_mod_cast hpos
  have hsum_ge : 1 ≤ ∑ F : Fin L → Fin n, W F * ((Bad F).card : ℝ) := by
    calc (1 : ℝ) = ∑ F : Fin L → Fin n, W F * 1 := by simp [hWsum]
      _ ≤ ∑ F : Fin L → Fin n, W F * ((Bad F).card : ℝ) :=
          Finset.sum_le_sum (fun F _ => mul_le_mul_of_nonneg_left (hge1 F) (hW0 F))
  linarith

private lemma card_bool_fun_zero_on (m : ℕ) (U : Finset (Fin m)) :
    ((Finset.univ.filter (fun x : Fin m → Bool => ∀ k ∈ U, x k = false)).card : ℝ) *
        (2 : ℝ) ^ U.card =
      (2 : ℝ) ^ m := by
  let f : Fin m → Bool → ℝ := fun k b =>
    if k ∈ U then (if b = false then 1 else 0) else 1
  have hlhs :
      ∑ x : Fin m → Bool, ∏ k : Fin m, f k (x k) =
        ((Finset.univ.filter (fun x : Fin m → Bool => ∀ k ∈ U, x k = false)).card : ℝ) := by
    have h1 : ∀ x : Fin m → Bool,
        ∏ k : Fin m, f k (x k) = if ∀ k ∈ U, x k = false then (1 : ℝ) else 0 := by
      intro x
      split_ifs with hx
      · refine Finset.prod_eq_one (fun k _ => ?_)
        simp only [f]
        by_cases hk : k ∈ U
        · simp [hk, hx k hk]
        · simp [hk]
      · push Not at hx
        rcases hx with ⟨k, hk, hxk⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [f, hk, hxk]
    simp_rw [h1]
    rw [Finset.card_filter]
    simp
  have hrhs :
      ∑ x : Fin m → Bool, ∏ k : Fin m, f k (x k) = (2 : ℝ) ^ (Finset.univ \ U).card := by
    rw [(Fintype.prod_sum f).symm]
    have hterm : ∀ k : Fin m, ∑ b : Bool, f k b = if k ∈ U then (1 : ℝ) else 2 := by
      intro k
      simp only [f]
      split_ifs <;> norm_num
    simp_rw [hterm]
    have hunion : Finset.univ = U ∪ (Finset.univ \ U) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ U)).symm
    have hdisj : Disjoint U (Finset.univ \ U) := disjoint_sdiff_self_right
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj]
    have hp1 : ∏ k ∈ U, (if k ∈ U then (1 : ℝ) else 2) = 1 :=
      Finset.prod_eq_one (fun k hk => by simp [hk])
    have hp2 : ∏ k ∈ Finset.univ \ U, (if k ∈ U then (1 : ℝ) else 2) =
        (2 : ℝ) ^ (Finset.univ \ U).card := by
      have hcongr : ∏ k ∈ Finset.univ \ U, (if k ∈ U then (1 : ℝ) else 2) =
          ∏ _k ∈ Finset.univ \ U, (2 : ℝ) :=
        Finset.prod_congr rfl (fun k hk => by simp [(Finset.mem_sdiff.mp hk).2])
      rw [hcongr, Finset.prod_const]
    rw [hp1, hp2, one_mul]
  rw [← hlhs, hrhs, ← pow_add]
  have hcard : (Finset.univ \ U).card + U.card = m := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simpa using h1
  rw [hcard]

private def ripD (n : ℕ) : ℕ := binLog n + 2

private noncomputable def ripS (n : ℕ) : ℝ := 1000000 * (Real.log (n : ℝ)) ^ 3

private noncomputable def ripL (n j : ℕ) : ℕ :=
  Nat.ceil (1024 * (4 : ℝ) ^ j * Real.log (n : ℝ))

private noncomputable def ripU (n j : ℕ) (F : Fin (ripL n j) → Fin n) : Finset (Fin (n / 2)) :=
  Finset.univ.filter (fun k : Fin (n / 2) =>
    (2 : ℝ)⁻¹ ^ (j + 2) < |(∑ s : Fin (ripL n j), cosMat n k (F s)) / (ripL n j : ℝ)|)

private def BadRIP (n : ℕ) (x : Fin (n / 2) → Bool) : Prop :=
  ∃ j : Fin (ripD n), ∃ F : Fin (ripL n j.val) → Fin n,
    (ripS n / (12 * (ripD n : ℝ))) * (4 : ℝ) ^ j.val ≤ ((ripU n j.val F).card : ℝ) ∧
      ∀ k ∈ ripU n j.val F, x k = false

private lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h := exp_le_quad_half ((1 : ℝ) / 2) le_rfl
  linarith

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_log (Real.exp_pos _) exp_half_le_two
  rwa [Real.log_exp] at h

private lemma ripD_le_three_log (n : ℕ) (hn : 4 ≤ n) (hlog : 100 ≤ Real.log (n : ℝ)) :
    (ripD n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ binLog n ≤ (n : ℝ) := by
    exact_mod_cast binLog_pow_le n (by omega)
  have hlog_pow : Real.log ((2 : ℝ) ^ binLog n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog_pow
  have h1 : (binLog n : ℝ) * ((1 : ℝ) / 2) ≤ Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (binLog n))
    linarith
  simp only [ripD, Nat.cast_add, Nat.cast_ofNat]
  linarith

private lemma sum_sq_le_of_not_badRIP (n : ℕ) (hn : 4 ≤ n) (hlog : 100 ≤ Real.log (n : ℝ))
    (x : Fin (n / 2) → Bool) (hgood : ¬ BadRIP n x)
    (y : Fin n → ℝ) (hy0 : ∀ r, 0 ≤ y r) (hy1 : ∑ r, y r = 1)
    (hzero : ∀ k : Fin (n / 2), x k = true → ∑ r : Fin n, y r * cosMat n k r = 0)
    (hparseval : (n : ℝ) * ∑ r, (y r) ^ 2 ≤
      1 + 2 * ∑ k : Fin (n / 2), (∑ r : Fin n, y r * cosMat n k r) ^ 2) :
    ∑ r, (y r) ^ 2 ≤ ripS n / (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let σ2 : ℝ := ∑ r : Fin n, (y r) ^ 2
  have hS_ge : 4 ≤ ripS n := by
    simp only [ripS]
    nlinarith [sq_nonneg (Real.log (n : ℝ))]
  have hσ2_gt : ripS n / (n : ℝ) < σ2 := hgt
  have hnσ2_gt : ripS n < (n : ℝ) * σ2 := by
    have := (div_lt_iff₀ hn_pos).mp hσ2_gt
    linarith
  have hm_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hm_ge : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * (n / 2))
  have hsum_ay_ge : (1 : ℝ) / 2 * ((n / 2 : ℕ) : ℝ) * σ2 ≤
      ∑ k : Fin (n / 2), (∑ r : Fin n, y r * cosMat n k r) ^ 2 := by
    have h1 : (1 : ℝ) / 4 * ((n : ℝ) * σ2) ≤
        ∑ k : Fin (n / 2), (∑ r : Fin n, y r * cosMat n k r) ^ 2 := by linarith
    have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
    nlinarith
  let D := ripD n
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    simp only [D, ripD]; positivity
  let B : Fin D → Finset (Fin (n / 2)) := fun j =>
    Finset.univ.filter (fun k : Fin (n / 2) =>
      (2 : ℝ)⁻¹ ^ (j.val + 1) < |∑ r : Fin n, y r * cosMat n k r| ∧
        |∑ r : Fin n, y r * cosMat n k r| ≤ (2 : ℝ)⁻¹ ^ j.val)
  let T : Finset (Fin (n / 2)) :=
    Finset.univ.filter (fun k : Fin (n / 2) =>
      |∑ r : Fin n, y r * cosMat n k r| ≤ (2 : ℝ)⁻¹ ^ D)
  have hay_le1 : ∀ k : Fin (n / 2), |∑ r : Fin n, y r * cosMat n k r| ≤ 1 := by
    intro k
    calc |∑ r : Fin n, y r * cosMat n k r|
        ≤ ∑ r : Fin n, |y r * cosMat n k r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n, y r := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [abs_mul, abs_of_nonneg (hy0 r)]
          have hcos1 : |cosMat n k r| ≤ 1 := Real.abs_cos_le_one _
          have := mul_le_mul_of_nonneg_left hcos1 (hy0 r)
          linarith
      _ = 1 := hy1
  have hpw : ∀ k : Fin (n / 2),
      (∑ r : Fin n, y r * cosMat n k r) ^ 2 ≤
        (if k ∈ T then (2 : ℝ)⁻¹ ^ (2 * D) else 0) +
          ∑ j : Fin D, (if k ∈ B j then (4 : ℝ)⁻¹ ^ j.val else 0) := by
    intro k
    let v : ℝ := |∑ r : Fin n, y r * cosMat n k r|
    have hvsq : (∑ r : Fin n, y r * cosMat n k r) ^ 2 = v ^ 2 := (sq_abs _).symm
    rw [hvsq]
    rcases dyadic_bucket_exists D v (abs_nonneg _) (hay_le1 k) with hT | ⟨j, hj1, hj2⟩
    · have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
      have hsum0 : 0 ≤ ∑ j' : Fin D, (if k ∈ B j' then (4 : ℝ)⁻¹ ^ j'.val else 0) :=
        Finset.sum_nonneg (fun j' _ => by split_ifs <;> positivity)
      have hv2 : v ^ 2 ≤ (2 : ℝ)⁻¹ ^ (2 * D) := by
        have h1 : v ^ 2 ≤ ((2 : ℝ)⁻¹ ^ D) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hT 2
        have h2 : ((2 : ℝ)⁻¹ ^ D) ^ 2 = (2 : ℝ)⁻¹ ^ (2 * D) := by
          rw [← pow_mul, mul_comm]
        linarith
      simp only [hkT, ↓reduceIte]; linarith
    · have hkB : k ∈ B j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
      have hterm_le : (4 : ℝ)⁻¹ ^ j.val ≤
          ∑ j' : Fin D, (if k ∈ B j' then (4 : ℝ)⁻¹ ^ j'.val else 0) := by
        have h1 := Finset.single_le_sum
          (f := fun j' : Fin D => if k ∈ B j' then (4 : ℝ)⁻¹ ^ j'.val else 0)
          (fun j' _ => by split_ifs <;> positivity) (Finset.mem_univ j)
        simpa [hkB] using h1
      have hT0 : 0 ≤ (if k ∈ T then (2 : ℝ)⁻¹ ^ (2 * D) else 0) := by
        split_ifs <;> positivity
      have hv2 : v ^ 2 ≤ (4 : ℝ)⁻¹ ^ j.val := by
        have h1 : v ^ 2 ≤ ((2 : ℝ)⁻¹ ^ j.val) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hj2 2
        have h2 : ((2 : ℝ)⁻¹ ^ j.val) ^ 2 = (4 : ℝ)⁻¹ ^ j.val := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      linarith
  have hsum_split :
      ∑ k : Fin (n / 2), (∑ r : Fin n, y r * cosMat n k r) ^ 2 ≤
        ((n / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * D) +
          ∑ j : Fin D, ((B j).card : ℝ) * (4 : ℝ)⁻¹ ^ j.val := by
    have h1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpw k)
    rw [Finset.sum_add_distrib] at h1
    have hT_le : ∑ k : Fin (n / 2), (if k ∈ T then (2 : ℝ)⁻¹ ^ (2 * D) else 0) ≤
        ((n / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * D) := by
      calc ∑ k : Fin (n / 2), (if k ∈ T then (2 : ℝ)⁻¹ ^ (2 * D) else 0)
          ≤ ∑ _k : Fin (n / 2), (2 : ℝ)⁻¹ ^ (2 * D) :=
            Finset.sum_le_sum (fun k _ => by by_cases hk : k ∈ T <;> simp [hk])
        _ = ((n / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * D) := by simp
    have hB_eq :
        ∑ k : Fin (n / 2), ∑ j : Fin D, (if k ∈ B j then (4 : ℝ)⁻¹ ^ j.val else 0) =
          ∑ j : Fin D, ((B j).card : ℝ) * (4 : ℝ)⁻¹ ^ j.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : Finset.univ.filter (fun k => k ∈ B j) = B j := by
        ext k; simp
      rw [this]
    linarith
  have htail_small : (2 : ℝ)⁻¹ ^ (2 * D) ≤ (1 : ℝ) / 4 * σ2 := by
    have hltD : n < 2 ^ (binLog n + 1) := lt_binLog_pow_succ n
    have h2n : 2 * n ≤ 2 ^ D := by
      simp only [D, ripD, pow_succ']; omega
    have h2nR : (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast h2n
    have hsq : 4 * (n : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by
      have h1 : (2 * (n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2nR 2
      have h2 : ((2 : ℝ) ^ D) ^ 2 = (2 : ℝ) ^ (2 * D) := by rw [← pow_mul, mul_comm]
      have h3 : (4 : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      linarith
    have hinv : (2 : ℝ)⁻¹ ^ (2 * D) ≤ 1 / (4 * (n : ℝ)) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) hsq
    have h4n : 1 / (4 * (n : ℝ)) ≤ (1 : ℝ) / 4 * σ2 := by
      have : 4 ≤ (n : ℝ) * σ2 := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hsum_B_ge : (1 : ℝ) / 4 * ((n / 2 : ℕ) : ℝ) * σ2 ≤
      ∑ j : Fin D, ((B j).card : ℝ) * (4 : ℝ)⁻¹ ^ j.val := by
    have h1 : ((n / 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * D) ≤
        ((n / 2 : ℕ) : ℝ) * ((1 : ℝ) / 4 * σ2) :=
      mul_le_mul_of_nonneg_left htail_small (Nat.cast_nonneg _)
    linarith
  have hex_j : ∃ j : Fin D,
      (ripS n / (12 * (D : ℝ))) * (4 : ℝ) ^ j.val ≤ ((B j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt :
        ∑ j : Fin D, ((B j).card : ℝ) * (4 : ℝ)⁻¹ ^ j.val <
          ∑ _j : Fin D, (ripS n / (12 * (D : ℝ))) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by simp [D, ripD]⟩⟩)
        (fun j _ => ?_)
      have hj := hall j
      have hmul := mul_lt_mul_of_pos_right hj (show (0 : ℝ) < (4 : ℝ)⁻¹ ^ j.val by positivity)
      have hcancel : (4 : ℝ) ^ j.val * (4 : ℝ)⁻¹ ^ j.val = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      have hrew : (ripS n / (12 * (D : ℝ))) * (4 : ℝ) ^ j.val * (4 : ℝ)⁻¹ ^ j.val =
          ripS n / (12 * (D : ℝ)) := by rw [mul_assoc, hcancel, mul_one]
      linarith
    have hconst : ∑ _j : Fin D, (ripS n / (12 * (D : ℝ))) = ripS n / 12 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hD_pos]
    have hge_12 : ripS n / 12 < (1 : ℝ) / 4 * ((n / 2 : ℕ) : ℝ) * σ2 := by
      have h1 : ripS n < 3 * ((n / 2 : ℕ) : ℝ) * σ2 := by
        have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
        nlinarith
      linarith
    linarith
  rcases hex_j with ⟨j, hj⟩
  let η : ℝ := (2 : ℝ)⁻¹ ^ (j.val + 2)
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ (1 : ℝ) / 4 := by
    simp only [η, pow_add, pow_two]
    have h1 : (2 : ℝ)⁻¹ ^ j.val ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  have hL_ge : 1024 * (4 : ℝ) ^ j.val * Real.log (n : ℝ) ≤ (ripL n j.val : ℝ) :=
    Nat.le_ceil _
  have hL_pos : 0 < ripL n j.val := by
    have : (0 : ℝ) < (ripL n j.val : ℝ) := by
      have h1 : (0 : ℝ) < 1024 * (4 : ℝ) ^ j.val * Real.log (n : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have hsmall : 2 * ((n / 2 : ℕ) : ℝ) * Real.exp (-((ripL n j.val : ℝ) * η ^ 2 / 32)) < 1 := by
    have hη2 : η ^ 2 = (1 : ℝ) / (16 * (4 : ℝ) ^ j.val) := by
      simp only [η]
      rw [← pow_mul, mul_comm, pow_mul]
      have h4 : ((2 : ℝ)⁻¹ ^ 2) = (4 : ℝ)⁻¹ := by norm_num
      rw [h4, pow_add, inv_pow, inv_pow]
      field_simp; ring
    have hexp_arg : 2 * Real.log (n : ℝ) ≤ (ripL n j.val : ℝ) * η ^ 2 / 32 := by
      rw [hη2]
      have hpos4 : (0 : ℝ) < (4 : ℝ) ^ j.val := by positivity
      have h1 : (1024 * (4 : ℝ) ^ j.val * Real.log (n : ℝ)) *
          ((1 : ℝ) / (16 * (4 : ℝ) ^ j.val)) / 32 = 2 * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hpos4]; ring
      have h2 := mul_le_mul_of_nonneg_right hL_ge
        (show (0 : ℝ) ≤ (1 : ℝ) / (16 * (4 : ℝ) ^ j.val) by positivity)
      linarith
    have hexp_le : Real.exp (-((ripL n j.val : ℝ) * η ^ 2 / 32)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      have h1 : Real.exp (-((ripL n j.val : ℝ) * η ^ 2 / 32)) ≤
          Real.exp (-(2 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      linarith
    have hprod_le : 2 * ((n / 2 : ℕ) : ℝ) * Real.exp (-((ripL n j.val : ℝ) * η ^ 2 / 32)) ≤
        (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
      mul_le_mul hm_le hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt hn_pos)
    have hlt1 : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ < 1 := by
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hEq : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
      rw [hEq, inv_lt_one_iff₀]
      right; linarith
    linarith
  rcases exists_maurey_exact n (ripL n j.val) hL_pos y hy0 hy1 η hη0 hη1 hsmall with ⟨F, hF⟩
  apply hgood
  refine ⟨j, F, ?_, ?_⟩
  · have hsub : B j ⊆ ripU n j.val F := by
      intro k hk
      have hgt_ay : (2 : ℝ)⁻¹ ^ (j.val + 1) < |∑ r : Fin n, y r * cosMat n k r| :=
        (Finset.mem_filter.mp hk).2.1
      have herr := hF k
      have h2η : (2 : ℝ)⁻¹ ^ (j.val + 1) = 2 * η := by
        simp only [η, pow_succ]; ring
      have htri := abs_sub_abs_le_abs_sub
        (∑ r : Fin n, y r * cosMat n k r)
        ((∑ s : Fin (ripL n j.val), cosMat n k (F s)) / (ripL n j.val : ℝ))
      rw [abs_sub_comm] at htri
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change η < _; linarith⟩
    have hcard : ((B j).card : ℝ) ≤ ((ripU n j.val F).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hj hcard
  · intro k hk
    by_contra hne
    have htrue : x k = true := by cases hx : x k <;> simp_all
    have hz : ∑ r : Fin n, y r * cosMat n k r = 0 := hzero k htrue
    have herr := hF k
    rw [hz, sub_zero] at herr
    have hgtU : η < |(∑ s : Fin (ripL n j.val), cosMat n k (F s)) / (ripL n j.val : ℝ)| :=
      (Finset.mem_filter.mp hk).2
    linarith

private lemma card_badRIP_le (n : ℕ) (hn : 4 ≤ n) (hlog : 100 ≤ Real.log (n : ℝ)) :
    ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadRIP n x)).card : ℝ) ≤
      (2 : ℝ) ^ (n / 2) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_le : (ripD n : ℝ) ≤ 3 * Real.log (n : ℝ) := ripD_le_three_log n hn hlog
  have hD_pos : (0 : ℝ) < (ripD n : ℝ) := by simp only [ripD]; positivity
  let BadJ : Fin (ripD n) → Finset (Fin (n / 2) → Bool) := fun j =>
    Finset.univ.filter (fun x =>
      ∃ F : Fin (ripL n j.val) → Fin n,
        (ripS n / (12 * (ripD n : ℝ))) * (4 : ℝ) ^ j.val ≤ ((ripU n j.val F).card : ℝ) ∧
          ∀ k ∈ ripU n j.val F, x k = false)
  have hsub_all : Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadRIP n x) ⊆
      Finset.univ.biUnion BadJ := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨j, F, hcard, hzero⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, hcard, hzero⟩⟩
  have hcard_biUnion :
      ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadRIP n x)).card : ℝ) ≤
        ∑ j : Fin (ripD n), ((BadJ j).card : ℝ) := by
    have h1 := Finset.card_le_card hsub_all
    have h2 := Finset.card_biUnion_le (s := Finset.univ) (t := BadJ)
    exact_mod_cast le_trans h1 h2
  have hper_j : ∀ j : Fin (ripD n),
      ((BadJ j).card : ℝ) ≤ (2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2) := by
    intro j
    let GoodF : Finset (Fin (ripL n j.val) → Fin n) := Finset.univ.filter (fun F =>
      (ripS n / (12 * (ripD n : ℝ))) * (4 : ℝ) ^ j.val ≤ ((ripU n j.val F).card : ℝ))
    let ZeroX : (Fin (ripL n j.val) → Fin n) → Finset (Fin (n / 2) → Bool) := fun F =>
      Finset.univ.filter (fun x => ∀ k ∈ ripU n j.val F, x k = false)
    have hsub_j : BadJ j ⊆ GoodF.biUnion ZeroX := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨F, hcard, hzero⟩
      exact Finset.mem_biUnion.mpr
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
    have hcard_j : ((BadJ j).card : ℝ) ≤ ∑ F ∈ GoodF, ((ZeroX F).card : ℝ) := by
      have h1 := Finset.card_le_card hsub_j
      have h2 := Finset.card_biUnion_le (s := GoodF) (t := ZeroX)
      exact_mod_cast le_trans h1 h2
    have hper_F : ∀ F ∈ GoodF,
        ((ZeroX F).card : ℝ) ≤
          (2 : ℝ) ^ (n / 2) * Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) := by
      intro F hF
      have hUge : (ripS n / (12 * (ripD n : ℝ))) * (4 : ℝ) ^ j.val ≤
          ((ripU n j.val F).card : ℝ) := (Finset.mem_filter.mp hF).2
      have hEq := card_bool_fun_zero_on (n / 2) (ripU n j.val F)
      have hZX : ((ZeroX F).card : ℝ) =
          (2 : ℝ) ^ (n / 2) * ((2 : ℝ) ^ (ripU n j.val F).card)⁻¹ := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (ripU n j.val F).card := by positivity
        exact (eq_mul_inv_iff_mul_eq₀ (ne_of_gt hpos)).mpr hEq
      rw [hZX]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2ge : Real.exp (((ripU n j.val F).card : ℝ) / 2) ≤ (2 : ℝ) ^ (ripU n j.val F).card := by
        have h1 : (Real.exp ((1 : ℝ) / 2)) ^ (ripU n j.val F).card ≤
            (2 : ℝ) ^ (ripU n j.val F).card :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) exp_half_le_two _
        rw [← Real.exp_nat_mul] at h1
        have harg : ((ripU n j.val F).card : ℝ) * ((1 : ℝ) / 2) =
            ((ripU n j.val F).card : ℝ) / 2 := by ring
        rwa [harg] at h1
      have hinv_le : ((2 : ℝ) ^ (ripU n j.val F).card)⁻¹ ≤
          Real.exp (-(((ripU n j.val F).card : ℝ) / 2)) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) h2ge
      refine le_trans hinv_le (Real.exp_le_exp.mpr ?_)
      have hrat : 26000 * (Real.log (n : ℝ)) ^ 2 ≤ ripS n / (12 * (ripD n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        simp only [ripS]
        have h1 : 12 * (ripD n : ℝ) ≤ 36 * Real.log (n : ℝ) := by linarith
        nlinarith [sq_nonneg (Real.log (n : ℝ))]
      have hmul4 : 26000 * (Real.log (n : ℝ)) ^ 2 * (4 : ℝ) ^ j.val ≤
          ((ripU n j.val F).card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hrat (show (0 : ℝ) ≤ (4 : ℝ) ^ j.val by positivity)
        linarith
      linarith
    have hsum_F : ∑ F ∈ GoodF, ((ZeroX F).card : ℝ) ≤
        (GoodF.card : ℝ) *
          ((2 : ℝ) ^ (n / 2) * Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) := by
      calc ∑ F ∈ GoodF, ((ZeroX F).card : ℝ)
          ≤ ∑ _F ∈ GoodF,
              ((2 : ℝ) ^ (n / 2) *
                Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hper_F
        _ = (GoodF.card : ℝ) *
              ((2 : ℝ) ^ (n / 2) *
                Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) := by simp
    have hGF_card : (GoodF.card : ℝ) ≤
        Real.exp (1025 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) := by
      have hc1 : GoodF.card ≤ n ^ ripL n j.val := by
        calc GoodF.card ≤ (Finset.univ : Finset (Fin (ripL n j.val) → Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = n ^ ripL n j.val := by simp
      have hc2 : (GoodF.card : ℝ) ≤ (n : ℝ) ^ ripL n j.val := by exact_mod_cast hc1
      have hpow_exp : (n : ℝ) ^ ripL n j.val =
          Real.exp ((ripL n j.val : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      have hL_le : (ripL n j.val : ℝ) ≤ 1025 * (4 : ℝ) ^ j.val * Real.log (n : ℝ) := by
        have hcl := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 1024 * (4 : ℝ) ^ j.val * Real.log (n : ℝ) by positivity)
        have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
        have h1 : 1 ≤ (4 : ℝ) ^ j.val * Real.log (n : ℝ) := by nlinarith
        simp only [ripL]
        linarith
      rw [hpow_exp] at hc2
      refine le_trans hc2 (Real.exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_right hL_le (by linarith : 0 ≤ Real.log (n : ℝ))
      linarith
    have hcomb : (GoodF.card : ℝ) *
          ((2 : ℝ) ^ (n / 2) * Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) ≤
        (2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hGF_card
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2) *
          Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) by positivity)
      have h2 : Real.exp (1025 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) *
            ((2 : ℝ) ^ (n / 2) * Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) =
          (2 : ℝ) ^ (n / 2) * Real.exp (-11975 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) := by
        have hmul : Real.exp (1025 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) *
              Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) =
            Real.exp (-11975 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (1025 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) *
              ((2 : ℝ) ^ (n / 2) * Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2))
            = (2 : ℝ) ^ (n / 2) * (Real.exp (1025 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) *
                Real.exp (-13000 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2)) := by ring
          _ = (2 : ℝ) ^ (n / 2) * Real.exp (-11975 * (4 : ℝ) ^ j.val * (Real.log (n : ℝ)) ^ 2) := by
              rw [hmul]
      rw [h2] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (Real.log (n : ℝ))]
    linarith
  have hsum_all : ∑ j : Fin (ripD n), ((BadJ j).card : ℝ) ≤
      (ripD n : ℝ) * ((2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2)) := by
    calc ∑ j : Fin (ripD n), ((BadJ j).card : ℝ)
        ≤ ∑ _j : Fin (ripD n),
            ((2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2)) :=
          Finset.sum_le_sum (fun j _ => hper_j j)
      _ = (ripD n : ℝ) * ((2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2)) := by
          simp
  have hfinal :
      (ripD n : ℝ) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ)⁻¹ := by
    have hD_exp : (ripD n : ℝ) ≤ Real.exp (3 * Real.log (n : ℝ)) := by
      have := Real.add_one_le_exp (3 * Real.log (n : ℝ))
      linarith
    have h1 := mul_le_mul_of_nonneg_right hD_exp
      (le_of_lt (Real.exp_pos (-11000 * (Real.log (n : ℝ)) ^ 2)))
    rw [← Real.exp_add] at h1
    have h2 : Real.exp (3 * Real.log (n : ℝ) + -11000 * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [Real.exp_neg, Real.exp_log hn_pos] at h2
    linarith
  have hdiv : (ripD n : ℝ) * ((2 : ℝ) ^ (n / 2) * Real.exp (-11000 * (Real.log (n : ℝ)) ^ 2)) ≤
      (2 : ℝ) ^ (n / 2) / (n : ℝ) := by
    rw [div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_left hfinal (show (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2) by positivity)
    linarith
  linarith

/-! ## Section 4: `gVec` Rademacher Tails and Final Expectation Bound -/

private lemma gVec_sub_one_eq_rademacher (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool)
    (r : Fin n) :
    gVec n x r - 1 =
      ∑ k : Fin (n / 2), (if x k then (-1 : ℝ) else 1) *
        (if 2 * (k.val + 1) = n then cosMat n k r else 2 * cosMat n k r) := by
  let f : Fin n → ℝ := fun d =>
    bSign n x d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))
  have hf0 : f ⟨0, hn⟩ = 1 := by simp [f, bSign]
  have hsplit : gVec n x r = f ⟨0, hn⟩ + ∑ d ∈ Finset.univ.erase ⟨0, hn⟩, f d := by
    change ∑ d : Fin n, f d = f ⟨0, hn⟩ + ∑ d ∈ Finset.univ.erase ⟨0, hn⟩, f d
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hn⟩)]
  have hsub : gVec n x r - 1 = ∑ d ∈ Finset.univ.erase ⟨0, hn⟩, f d := by linarith
  rw [hsub]
  let pair : Fin (n / 2) → Finset (Fin n) := fun k =>
    {⟨k.val + 1, by have := k.isLt; omega⟩, ⟨n - (k.val + 1), by have := k.isLt; omega⟩}
  have hpart : Finset.univ.erase ⟨0, hn⟩ = Finset.univ.biUnion pair := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, true_and,
      pair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd0
      have hdv : d.val ≠ 0 := fun h => hd0 (Fin.ext h)
      have hdlt : d.val < n := d.isLt
      by_cases hle : d.val ≤ n / 2
      · refine ⟨⟨d.val - 1, by omega⟩, Or.inl ?_⟩
        ext; dsimp; omega
      · refine ⟨⟨n - d.val - 1, by omega⟩, Or.inr ?_⟩
        ext; dsimp; omega
    · rintro ⟨k, hk | hk⟩
      · intro heq; rw [hk] at heq; have := congrArg Fin.val heq; simp at this
      · intro heq; rw [hk] at heq; have := congrArg Fin.val heq; dsimp at this
        have := k.isLt; omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n / 2))) pair := by
    intro a _ b _ hab
    change Disjoint (pair a) (pair b)
    rw [Finset.disjoint_left]
    intro d hda hdb
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hda hdb
    have ha := a.isLt; have hb := b.isLt
    rcases hda with rfl | rfl <;> rcases hdb with h | h <;>
      (have hv := congrArg Fin.val h; dsimp at hv; apply hab; ext; omega)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk := k.isLt
  let d1 : Fin n := ⟨k.val + 1, by omega⟩
  let d2 : Fin n := ⟨n - (k.val + 1), by omega⟩
  have hb1 : bSign n x d1 = if x k then -1 else 1 := by
    unfold bSign
    have h0 : d1.val ≠ 0 := by simp [d1]
    have hmin : min d1.val (n - d1.val) = k.val + 1 := min_eq_left (by simp [d1]; omega)
    simp only [h0, ↓reduceIte, hmin, Nat.add_sub_cancel, k.isLt, ↓reduceDIte]
  have hb2 : bSign n x d2 = if x k then -1 else 1 := by
    unfold bSign
    have h0 : d2.val ≠ 0 := by simp [d2]; omega
    have hmin : min d2.val (n - d2.val) = k.val + 1 := by
      have : n - d2.val = k.val + 1 := by simp [d2]; omega
      rw [this]; exact min_eq_right (by simp [d2]; omega)
    simp only [h0, ↓reduceIte, hmin, Nat.add_sub_cancel, k.isLt, ↓reduceDIte]
  have hcos1 : Real.cos (2 * Real.pi * (r.val : ℝ) * (d1.val : ℝ) / (n : ℝ)) = cosMat n k r := rfl
  have hcos2 : Real.cos (2 * Real.pi * (r.val : ℝ) * (d2.val : ℝ) / (n : ℝ)) = cosMat n k r := by
    have hmod : (n - d1.val) % n = d2.val := Nat.mod_eq_of_lt (by simp [d1]; omega)
    have h := cos_neg_fin n hn r d1
    rw [hmod] at h
    exact h
  have hf1 : f d1 = (if x k then -1 else 1) * cosMat n k r := by simp [f, hb1, hcos1]
  have hf2 : f d2 = (if x k then -1 else 1) * cosMat n k r := by simp [f, hb2, hcos2]
  change ∑ d ∈ ({d1, d2} : Finset (Fin n)), f d = _
  by_cases heq : 2 * (k.val + 1) = n
  · simp only [heq, ↓reduceIte]
    have hd12 : d1 = d2 := by ext; simp [d1, d2]; omega
    rw [hd12, Finset.pair_eq_singleton, Finset.sum_singleton, hf2]
  · simp only [heq, ↓reduceIte]
    have hne : d1 ≠ d2 := by intro h; have := congrArg Fin.val h; simp [d1, d2] at this; omega
    rw [Finset.sum_pair hne, hf1, hf2]; ring

private lemma gVec_abs_le_n (n : ℕ) (x : Fin (n / 2) → Bool) (r : Fin n) :
    |gVec n x r| ≤ (n : ℝ) := by
  calc |gVec n x r|
      ≤ ∑ d : Fin n,
          |bSign n x d * Real.cos (2 * Real.pi * (r.val : ℝ) * (d.val : ℝ) / (n : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        rw [abs_mul]
        have hb : |bSign n x d| = 1 := by
          unfold bSign; dsimp only; split_ifs <;> norm_num
        rw [hb, one_mul]
        exact Real.abs_cos_le_one _
    _ = (n : ℝ) := by simp

private lemma gVec_tail (n : ℕ) (hn : 4 ≤ n) (r : Fin n) (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => u ≤ |gVec n x r - 1|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ (n / 2) * Real.exp (-(u ^ 2 / (16 * (n : ℝ)))) := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < n / 2 := by omega
  let w : Fin (n / 2) → ℝ := fun k =>
    if 2 * (k.val + 1) = n then cosMat n k r else 2 * cosMat n k r
  have hW : ∀ k, |w k| ≤ 2 := by
    intro k
    simp only [w, cosMat]
    split_ifs
    · linarith [Real.abs_cos_le_one (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))]
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := Real.abs_cos_le_one (2 * Real.pi * (r.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))
      linarith
  have hrew :
      Finset.univ.filter (fun x : Fin (n / 2) → Bool => u ≤ |gVec n x r - 1|) =
        Finset.univ.filter (fun x : Fin (n / 2) → Bool =>
          u ≤ |∑ k : Fin (n / 2), (if x k then (-1 : ℝ) else 1) * w k|) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gVec_sub_one_eq_rademacher n hn0 x r,
      w]
  rw [hrew]
  have hrt := rademacher_tail (n / 2) hm0 w 2 (by norm_num) hW u hu
  refine le_trans hrt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hm_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hden : 8 * ((n / 2 : ℕ) : ℝ) * 2 ^ 2 ≤ 16 * (n : ℝ) := by linarith
  have hpos1 : (0 : ℝ) < 8 * ((n / 2 : ℕ) : ℝ) * 2 ^ 2 := by
    have : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm0
    positivity
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) hpos1 hden
  linarith

private def BadInf (n : ℕ) (x : Fin (n / 2) → Bool) : Prop :=
  ∃ r : Fin n, 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ |gVec n x r - 1|

private lemma card_badInf_le (n : ℕ) (hn : 4 ≤ n) (hlog : 100 ≤ Real.log (n : ℝ)) :
    ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadInf n x)).card : ℝ) ≤
      (2 : ℝ) ^ (n / 2) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let u : ℝ := 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hu0 : 0 ≤ u := by positivity
  let S : Fin n → Finset (Fin (n / 2) → Bool) := fun r =>
    Finset.univ.filter (fun x => u ≤ |gVec n x r - 1|)
  have hsub : Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadInf n x) ⊆
      Finset.univ.biUnion S := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hcard :
      ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadInf n x)).card : ℝ) ≤
        ∑ r : Fin n, ((S r).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le)
  have hu2 : u ^ 2 / (16 * (n : ℝ)) = 4 * Real.log (n : ℝ) := by
    simp only [u, mul_pow]
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ (n : ℝ) * Real.log (n : ℝ))]
    field_simp [ne_of_gt hn_pos]; ring
  have hexp : Real.exp (-(u ^ 2 / (16 * (n : ℝ)))) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [hu2, Real.exp_neg, show 4 * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
  have hsum : ∑ r : Fin n, ((S r).card : ℝ) ≤
      (n : ℝ) * (2 * (2 : ℝ) ^ (n / 2) * ((n : ℝ) ^ 4)⁻¹) := by
    calc ∑ r : Fin n, ((S r).card : ℝ)
        ≤ ∑ _r : Fin n, (2 * (2 : ℝ) ^ (n / 2) * ((n : ℝ) ^ 4)⁻¹) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          simpa [S, hexp] using gVec_tail n hn r u hu0
      _ = (n : ℝ) * (2 * (2 : ℝ) ^ (n / 2) * ((n : ℝ) ^ 4)⁻¹) := by simp
  have hle : (n : ℝ) * (2 * (2 : ℝ) ^ (n / 2) * ((n : ℝ) ^ 4)⁻¹) ≤ (2 : ℝ) ^ (n / 2) / (n : ℝ) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ ≤ (n : ℝ)⁻¹ := by
      have hEq : 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ = 2 / (n : ℝ) ^ 3 := by
        field_simp [ne_of_gt hn_pos]
      rw [hEq, div_le_iff₀ (by positivity)]
      have hEq2 : (n : ℝ)⁻¹ * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 := by field_simp [ne_of_gt hn_pos]
      rw [hEq2]; nlinarith
    rw [div_eq_mul_inv]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2) by positivity)
    linarith
  linarith

private noncomputable def bigSet (n : ℕ) (x : Fin (n / 2) → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun r : Fin n =>
    1 + 16 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) < |gVec n x r|)

private def BadFew (n : ℕ) (x : Fin (n / 2) → Bool) : Prop :=
  (n : ℝ) / (Real.log (n : ℝ)) ^ 6 < ((bigSet n x).card : ℝ)

private lemma card_badFew_le (n : ℕ) (hn : 4 ≤ n) (hll : 100 ≤ Real.log (Real.log (n : ℝ)))
    (hlog : 100 ≤ Real.log (n : ℝ)) :
    ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadFew n x)).card : ℝ) ≤
      2 * (2 : ℝ) ^ (n / 2) / (Real.log (n : ℝ)) ^ 10 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  let u : ℝ := 16 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 / (16 * (n : ℝ)) = 16 * Real.log (Real.log (n : ℝ)) := by
    simp only [u, mul_pow]
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)))]
    field_simp [ne_of_gt hn_pos]
  have hexp : Real.exp (-(u ^ 2 / (16 * (n : ℝ)))) = ((Real.log (n : ℝ)) ^ 16)⁻¹ := by
    rw [hu2, Real.exp_neg,
      show 16 * Real.log (Real.log (n : ℝ)) =
        ((16 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log hlog_pos]
  have htot :
      ∑ x : Fin (n / 2) → Bool, ((bigSet n x).card : ℝ) ≤
        2 * (n : ℝ) * (2 : ℝ) ^ (n / 2) * ((Real.log (n : ℝ)) ^ 16)⁻¹ := by
    have hswap :
        ∑ x : Fin (n / 2) → Bool, ((bigSet n x).card : ℝ) =
          ∑ r : Fin n,
            ((Finset.univ.filter (fun x : Fin (n / 2) → Bool =>
              1 + u < |gVec n x r|)).card : ℝ) := by
      have h1 : ∀ x : Fin (n / 2) → Bool,
          ((bigSet n x).card : ℝ) =
            ∑ r : Fin n, if 1 + u < |gVec n x r| then (1 : ℝ) else 0 := by
        intro x
        simp only [bigSet, u, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.card_filter]
      simp
    rw [hswap]
    have hrow : ∀ r : Fin n,
        ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => 1 + u < |gVec n x r|)).card : ℝ) ≤
          2 * (2 : ℝ) ^ (n / 2) * ((Real.log (n : ℝ)) ^ 16)⁻¹ := by
      intro r
      have hsub :
          Finset.univ.filter (fun x : Fin (n / 2) → Bool => 1 + u < |gVec n x r|) ⊆
            Finset.univ.filter (fun x : Fin (n / 2) → Bool => u ≤ |gVec n x r - 1|) := by
        intro x hx
        have hgt := (Finset.mem_filter.mp hx).2
        have htri : |gVec n x r| - |1| ≤ |gVec n x r - 1| := abs_sub_abs_le_abs_sub _ _
        norm_num at htri
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      have h1 :
          ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => 1 + u < |gVec n x r|)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => u ≤ |gVec n x r - 1|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := gVec_tail n hn r u hu0
      rw [hexp] at h2
      linarith
    calc ∑ r : Fin n,
            ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => 1 + u < |gVec n x r|)).card : ℝ)
        ≤ ∑ _r : Fin n, (2 * (2 : ℝ) ^ (n / 2) * ((Real.log (n : ℝ)) ^ 16)⁻¹) :=
          Finset.sum_le_sum (fun r _ => hrow r)
      _ = 2 * (n : ℝ) * (2 : ℝ) ^ (n / 2) * ((Real.log (n : ℝ)) ^ 16)⁻¹ := by simp; ring
  let BF := Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadFew n x)
  have hmarkov : (BF.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 6) ≤
      ∑ x : Fin (n / 2) → Bool, ((bigSet n x).card : ℝ) := by
    calc (BF.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 6)
        = ∑ _x ∈ BF, ((n : ℝ) / (Real.log (n : ℝ)) ^ 6) := by simp
      _ ≤ ∑ x ∈ BF, ((bigSet n x).card : ℝ) :=
          Finset.sum_le_sum (fun x hx => le_of_lt (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x : Fin (n / 2) → Bool, ((bigSet n x).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have hcomb := le_trans hmarkov htot
  have hpos_t : (0 : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 6 := by positivity
  rw [← le_div_iff₀ hpos_t] at hcomb
  refine le_trans hcomb (le_of_eq ?_)
  field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hterm : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
    rw [h2]; ring
  linarith

private lemma theta_le_of_forall (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool) (B : ℝ)
    (hB : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef → X.trace = 1 →
      (∀ i j, Adj n x i j → X i j = 0) → ∑ i, ∑ j, X i j ≤ B) :
    theta n (Adj n x) ≤ B := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hne : ({s : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ X.trace = 1 ∧
      (∀ i j, Adj n x i j → X i j = 0) ∧ s = ∑ i, ∑ j, X i j}).Nonempty := by
    let X : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)
    refine ⟨∑ i, ∑ j, X i j, X, ?_, ?_, ?_, rfl⟩
    · refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp [X, Matrix.conjTranspose, Matrix.one_apply]
      · simp only [Finsupp.sum]
        refine Finset.sum_nonneg (fun i _ => ?_)
        have hterm : ∑ j ∈ v.support, star (v i) * X i j * v j = (n : ℝ)⁻¹ * (v i) ^ 2 := by
          by_cases hi : i ∈ v.support
          · rw [Finset.sum_eq_single i]
            · simp [X]; ring
            · intro j _ hji; simp [X, Matrix.one_apply_ne (Ne.symm hji)]
            · intro h; exact absurd hi h
          · have hv0 : v i = 0 := Finsupp.notMem_support_iff.mp hi
            simp [hv0]
        rw [hterm]
        positivity
    · simp [X, Matrix.trace_smul, Matrix.trace_one, inv_mul_cancel₀ hn0]
    · intro i j hadj
      simp [X, Matrix.one_apply_ne hadj.1]
  refine csSup_le hne ?_
  rintro s ⟨X, hpsd, htr, hzero, rfl⟩
  exact hB X hpsd htr hzero

private lemma theta_le_n (n : ℕ) (hn : 0 < n) (x : Fin (n / 2) → Bool) :
    theta n (Adj n x) ≤ (n : ℝ) := by
  refine theta_le_of_forall n hn x (n : ℝ) (fun X hpsd htr hzero => ?_)
  rcases circulant_reduction n hn x X hpsd htr hzero with ⟨y, hy0, hy1, _, hobj, _⟩
  rw [hobj]
  calc ∑ r : Fin n, y r * gVec n x r
      ≤ ∑ r : Fin n, y r * (n : ℝ) := by
        refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
          (le_trans (le_abs_self _) (gVec_abs_le_n n x r)) (hy0 r))
    _ = (n : ℝ) := by rw [← Finset.sum_mul, hy1, one_mul]

private lemma theta_le_of_not_badInf (n : ℕ) (hn : 4 ≤ n) (hlog : 100 ≤ Real.log (n : ℝ))
    (x : Fin (n / 2) → Bool) (hinf : ¬ BadInf n x) :
    theta n (Adj n x) ≤ 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hsqrt1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hg_le : ∀ r : Fin n, |gVec n x r| ≤ 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    intro r
    have hlt : |gVec n x r - 1| < 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      by_contra hge
      push Not at hge
      exact hinf ⟨r, hge⟩
    have htri : |gVec n x r| - |1| ≤ |gVec n x r - 1| := abs_sub_abs_le_abs_sub _ _
    norm_num at htri
    linarith
  refine theta_le_of_forall n hn0 x _ (fun X hpsd htr hzero => ?_)
  rcases circulant_reduction n hn0 x X hpsd htr hzero with ⟨y, hy0, hy1, _, hobj, _⟩
  rw [hobj]
  calc ∑ r : Fin n, y r * gVec n x r
      ≤ ∑ r : Fin n, y r * (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
          (le_trans (le_abs_self _) (hg_le r)) (hy0 r))
    _ = 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by rw [← Finset.sum_mul, hy1, one_mul]

private lemma theta_le_of_good (n : ℕ) (hn : 4 ≤ n)
    (hll : 100 ≤ Real.log (Real.log (n : ℝ))) (hlog : 100 ≤ Real.log (n : ℝ))
    (x : Fin (n / 2) → Bool) (hrip : ¬ BadRIP n x) (hinf : ¬ BadInf n x)
    (hfew : ¬ BadFew n x) :
    theta n (Adj n x) ≤ 9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsqrtll1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hg_le : ∀ r : Fin n, |gVec n x r| ≤ 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    intro r
    have hlt : |gVec n x r - 1| < 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      by_contra hge; push Not at hge; exact hinf ⟨r, hge⟩
    have htri : |gVec n x r| - |1| ≤ |gVec n x r - 1| := abs_sub_abs_le_abs_sub _ _
    norm_num at htri
    linarith
  let I : Finset (Fin n) := bigSet n x
  have hI_le : (I.card : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 6 := by
    by_contra hgt; push Not at hgt; exact hfew hgt
  let T : ℝ := 1 + 16 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  refine theta_le_of_forall n hn0 x _ (fun X hpsd htr hzero => ?_)
  rcases circulant_reduction n hn0 x X hpsd htr hzero with ⟨y, hy0, hy1, hyz, hobj, hparseval⟩
  have hrip_y : ∑ r : Fin n, (y r) ^ 2 ≤ ripS n / (n : ℝ) :=
    sum_sq_le_of_not_badRIP n hn hlog x hrip y hy0 hy1 hyz hparseval
  rw [hobj]
  have hsplit : ∑ r : Fin n, y r * gVec n x r =
      (∑ r ∈ I, y r * gVec n x r) + (∑ r ∈ Finset.univ \ I, y r * gVec n x r) := by
    have hunion : Finset.univ = I ∪ (Finset.univ \ I) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ I)).symm
    conv_lhs => rw [hunion]
    exact Finset.sum_union disjoint_sdiff_self_right
  rw [hsplit]
  have hsmall_part : ∑ r ∈ Finset.univ \ I, y r * gVec n x r ≤ T := by
    calc ∑ r ∈ Finset.univ \ I, y r * gVec n x r
        ≤ ∑ r ∈ Finset.univ \ I, y r * T := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hnot : r ∉ I := (Finset.mem_sdiff.mp hr).2
          have hleT : |gVec n x r| ≤ T := by
            by_contra hgt; push Not at hgt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hleT) (hy0 r)
      _ = (∑ r ∈ Finset.univ \ I, y r) * T := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * T := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : ∑ r ∈ Finset.univ \ I, y r ≤ ∑ r : Fin n, y r :=
            Finset.sum_le_univ_sum_of_nonneg hy0
          linarith
      _ = T := one_mul T
  have hsumI_le : ∑ r ∈ I, y r ≤ 1000 / Real.log (n : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq I y
    have hsq_I : ∑ r ∈ I, (y r) ^ 2 ≤ ripS n / (n : ℝ) :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) hrip_y
    have hprod : (∑ r ∈ I, y r) ^ 2 ≤ (1000 / Real.log (n : ℝ)) ^ 2 := by
      calc (∑ r ∈ I, y r) ^ 2
          ≤ (I.card : ℝ) * ∑ r ∈ I, (y r) ^ 2 := hcs
        _ ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 6) * (ripS n / (n : ℝ)) :=
            mul_le_mul hI_le hsq_I (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        _ = 1000000 / (Real.log (n : ℝ)) ^ 3 := by
            simp only [ripS]; field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]
        _ ≤ 1000000 / (Real.log (n : ℝ)) ^ 2 := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            nlinarith [sq_nonneg (Real.log (n : ℝ))]
        _ = (1000 / Real.log (n : ℝ)) ^ 2 := by ring
    have hnonneg : 0 ≤ ∑ r ∈ I, y r := Finset.sum_nonneg (fun r _ => hy0 r)
    nlinarith [show (0 : ℝ) ≤ 1000 / Real.log (n : ℝ) by positivity]
  have hbig_part : ∑ r ∈ I, y r * gVec n x r ≤
      9000 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    calc ∑ r ∈ I, y r * gVec n x r
        ≤ ∑ r ∈ I, y r * (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
            (le_trans (le_abs_self _) (hg_le r)) (hy0 r))
      _ = (∑ r ∈ I, y r) * (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1000 / Real.log (n : ℝ)) * (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsumI_le (by positivity)
      _ ≤ 9000 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
              Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            rw [div_le_iff₀ hlog_pos]
            have h1 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
                Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
              have hsq_le : (n : ℝ) * Real.log (n : ℝ) ≤
                  ((n : ℝ) * Real.log (Real.log (n : ℝ))) * (Real.log (n : ℝ)) ^ 2 := by
                have hfac : 1 ≤ Real.log (Real.log (n : ℝ)) * Real.log (n : ℝ) := by nlinarith
                have hmul := mul_le_mul_of_nonneg_left hfac
                  (show (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) by positivity)
                linarith
              have h2 := Real.sqrt_le_sqrt hsq_le
              rw [Real.sqrt_mul (by nlinarith : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ))),
                Real.sqrt_sq (le_of_lt hlog_pos)] at h2
              exact h2
            exact h1
          have hEq : (1000 / Real.log (n : ℝ)) * (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
              9000 * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring
          linarith
  have hT_le : T ≤ 17 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    simp only [T]; linarith
  linarith

end RandomCirculantUpperProof

theorem BR.solution : Boundless.Problems.Zip.RandomCirculantLovaszTheta.Upper := by
  classical
  open Boundless.Problems.Zip.RandomCirculantLovaszTheta RandomCirculantUpperProof in
  refine ⟨9037, Nat.ceil (Real.exp (Real.exp 100)) + 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hn_exp : Real.exp (Real.exp 100) ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (Real.exp 100)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (Real.exp 100)) ≤ n by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hlog_ge_exp : Real.exp 100 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hn_exp
    rwa [Real.log_exp] at h
  have hlog : 100 ≤ Real.log (n : ℝ) := by
    have := Real.add_one_le_exp (100 : ℝ); linarith
  have hll : 100 ≤ Real.log (Real.log (n : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlog_ge_exp
    rwa [Real.log_exp] at h
  have hsqrtll1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith
  have hpw : ∀ x : Fin (n / 2) → Bool,
      theta n (Adj n x) ≤
        9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
        (if BadRIP n x then (n : ℝ) else 0) +
        (if BadInf n x then (n : ℝ) else 0) +
        (if BadFew n x then 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) else 0) := by
    intro x
    by_cases hrip : BadRIP n x
    · have h1 := theta_le_n n hn0 x
      simp only [hrip, ↓reduceIte]
      have h2 : 0 ≤ if BadInf n x then (n : ℝ) else 0 := by split_ifs <;> positivity
      have h3 : 0 ≤ if BadFew n x then 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) else 0 := by
        split_ifs <;> positivity
      have h4 : 0 ≤ 9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by positivity
      linarith
    · by_cases hinf : BadInf n x
      · have h1 := theta_le_n n hn0 x
        simp only [hrip, hinf, ↓reduceIte]
        have h3 : 0 ≤ if BadFew n x then 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) else 0 := by
          split_ifs <;> positivity
        have h4 : 0 ≤ 9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by positivity
        linarith
      · by_cases hfew : BadFew n x
        · have h1 := theta_le_of_not_badInf n hn4 hlog x hinf
          simp only [hrip, hinf, hfew, ↓reduceIte]
          have h4 : 0 ≤ 9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by positivity
          linarith
        · have h1 := theta_le_of_good n hn4 hll hlog x hrip hinf hfew
          simp only [hrip, hinf, hfew, ↓reduceIte]
          linarith
  have hsum :
      ∑ x : Fin (n / 2) → Bool, theta n (Adj n x) ≤
        (2 : ℝ) ^ (n / 2) * (9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) +
        ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadRIP n x)).card : ℝ) * (n : ℝ) +
        ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadInf n x)).card : ℝ) * (n : ℝ) +
        ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadFew n x)).card : ℝ) *
          (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
    have h1 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpw x)
    simp only [Finset.sum_add_distrib] at h1
    have hc1 : ∑ _x : Fin (n / 2) → Bool,
        (9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) =
        (2 : ℝ) ^ (n / 2) * (9017 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
      simp
    have hc2 : ∀ (P : (Fin (n / 2) → Bool) → Prop) [DecidablePred P] (v : ℝ),
        ∑ x : Fin (n / 2) → Bool, (if P x then v else 0) =
          ((Finset.univ.filter P).card : ℝ) * v := by
      intro P _ v
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hc1, hc2 (BadRIP n), hc2 (BadInf n), hc2 (BadFew n)] at h1
    exact h1
  have hrip_b := card_badRIP_le n hn4 hlog
  have hinf_b := card_badInf_le n hn4 hlog
  have hfew_b := card_badFew_le n hn4 hll hlog
  have hterm_rip :
      ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadRIP n x)).card : ℝ) * (n : ℝ) ≤
        (2 : ℝ) ^ (n / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hrip_b (le_of_lt hn_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hn_pos)] at h1
  have hterm_inf :
      ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadInf n x)).card : ℝ) * (n : ℝ) ≤
        (2 : ℝ) ^ (n / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hinf_b (le_of_lt hn_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hn_pos)] at h1
  have hterm_few :
      ((Finset.univ.filter (fun x : Fin (n / 2) → Bool => BadFew n x)).card : ℝ) *
          (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ≤
        (2 : ℝ) ^ (n / 2) * (18 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_right hfew_b
      (show (0 : ℝ) ≤ 9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) by positivity)
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
    have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 10 ≤
        Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity)]
      have hsq_le : (n : ℝ) * Real.log (n : ℝ) ≤
          ((n : ℝ) * Real.log (Real.log (n : ℝ))) * ((Real.log (n : ℝ)) ^ 10) ^ 2 := by
        have hge : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 10 := by
          calc Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log (n : ℝ)) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hfac : Real.log (n : ℝ) ≤
            Real.log (Real.log (n : ℝ)) * ((Real.log (n : ℝ)) ^ 10) ^ 2 := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hfac (le_of_lt hn_pos)
        linarith
      have h2 := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_mul (by nlinarith : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ))),
        Real.sqrt_sq (by positivity)] at h2
      exact h2
    have hEq :
        2 * (2 : ℝ) ^ (n / 2) / (Real.log (n : ℝ)) ^ 10 *
            (9 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) =
          (2 : ℝ) ^ (n / 2) * (18 * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) /
            (Real.log (n : ℝ)) ^ 10)) := by ring
    rw [hEq] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 18))
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2) by positivity)
    linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
  simp only [expectedTheta]
  rw [div_le_iff₀ h2m_pos]
  have h1 : (2 : ℝ) ^ (n / 2) ≤
      (2 : ℝ) ^ (n / 2) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    nlinarith
  linarith
