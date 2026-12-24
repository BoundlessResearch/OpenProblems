import Boundless.Problems.MD.RhoOneMonotonicity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset MeasureTheory
open Boundless.Problems.MD.RhoOneMonotonicity

section UpperProof

open Filter Topology

/-- Auxiliary denominator function u_k(s) = k − A_k(s). -/
private noncomputable def u (k : ℕ) (s : ℝ) : ℝ := (k : ℝ) - Ak k s

/-- First derivative u_k'(s) = −A_k'(s) = e^{−s} Σ_{t<k} s^t / t!. -/
private noncomputable def up (k : ℕ) (s : ℝ) : ℝ :=
  ∑ t ∈ range k, Real.exp (-s) * s ^ t / (t.factorial : ℝ)

/-- Second derivative u_k''(s) = −e^{−s} s^{k−1} / (k−1)!. -/
private noncomputable def upp (k : ℕ) (s : ℝ) : ℝ :=
  -(Real.exp (-s) * s ^ (k - 1) / ((k - 1).factorial : ℝ))

/-- Integration-by-parts antiderivative F_k(s) = (s − u_k(s)) log(u_k(s)/k) + u_k(s). -/
private noncomputable def F (k : ℕ) (s : ℝ) : ℝ :=
  (s - u k s) * Real.log (u k s / (k : ℝ)) + u k s

/-- Finite prefix sum of the exponential series E_N(x) = Σ_{n<N} x^n / n!. -/
private noncomputable def expPart (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, x ^ n / (n.factorial : ℝ)

private lemma tendsto_expPart (x : ℝ) :
    Tendsto (fun N => expPart N x) atTop (nhds (Real.exp x)) := by
  have h : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ x
  simpa [expPart] using h.tendsto_sum_nat

private lemma Ak_zero (k : ℕ) (hk : 1 ≤ k) : Ak k 0 = (k : ℝ) := by
  unfold Ak
  cases k with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ t ∈ range m,
        (((m + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((t + 1).factorial : ℝ) *
          Real.exp (-0) * (0 : ℝ) ^ (t + 1) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp
    simp [hrest]

private lemma u_zero (k : ℕ) (hk : 1 ≤ k) : u k 0 = 0 := by
  simp [u, Ak_zero k hk]

private lemma up_zero (k : ℕ) (hk : 1 ≤ k) : up k 0 = 1 := by
  unfold up
  cases k with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ t ∈ range m,
        Real.exp (-0) * (0 : ℝ) ^ (t + 1) / ((t + 1).factorial : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp
    simp [hrest]

/-- Derivative of a single Poisson term e^{−s} s^t / t!. -/
private lemma hasDerivAt_poissonTerm (t : ℕ) (s : ℝ) :
    HasDerivAt (fun x => Real.exp (-x) * x ^ t / (t.factorial : ℝ))
      (-(Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
        if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) s := by
  have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
    have hcomp : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    convert hcomp using 1
    ring
  have hpow : HasDerivAt (fun x : ℝ => x ^ t) ((t : ℝ) * s ^ (t - 1)) s :=
    hasDerivAt_pow t s
  have hmul := hexp.mul hpow
  have hdiv := hmul.div_const (t.factorial : ℝ)
  convert hdiv using 1
  cases t with
  | zero =>
    simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hn1]

private lemma hasDerivAt_Ak (k : ℕ) (s : ℝ) : HasDerivAt (Ak k) (-up k s) s := by
  have hfun : Ak k = fun x => ∑ t ∈ range k,
      ((k : ℝ) - t) * (Real.exp (-x) * x ^ t / (t.factorial : ℝ)) := by
    ext x
    unfold Ak
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun x => ∑ t ∈ range k, ((k : ℝ) - t) * (Real.exp (-x) * x ^ t / (t.factorial : ℝ)))
      (∑ t ∈ range k, ((k : ℝ) - t) *
        (-(Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
          if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ))) s := by
    refine HasDerivAt.fun_sum fun t _ => ?_
    exact (hasDerivAt_poissonTerm t s).const_mul ((k : ℝ) - t)
  convert hsum using 1
  cases k with
  | zero => simp [up]
  | succ m =>
    have hsplit :
        ∑ t ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - t) *
          (-(Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
            if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) =
        -(∑ t ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - t) *
          (Real.exp (-s) * s ^ t / (t.factorial : ℝ))) +
        ∑ t ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - t) *
          (if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hsplit]
    have hshift :
        ∑ t ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - t) *
          (if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) =
        ∑ j ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - (j : ℝ) - 1) *
          (Real.exp (-s) * s ^ j / (j.factorial : ℝ)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hlast : ((m : ℝ) + 1 - (m : ℝ) - 1) *
          (Real.exp (-s) * s ^ m / (m.factorial : ℝ)) = 0 := by
        ring
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hshift, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    unfold up
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

private lemma deriv_Ak (k : ℕ) (s : ℝ) : deriv (Ak k) s = -up k s :=
  (hasDerivAt_Ak k s).deriv

private lemma hasDerivAt_u (k : ℕ) (s : ℝ) : HasDerivAt (u k) (up k s) s := by
  have h : HasDerivAt (u k) (0 - (-up k s)) s :=
    (hasDerivAt_const s (k : ℝ)).sub (hasDerivAt_Ak k s)
  convert h using 1
  ring

private lemma hasDerivAt_up (k : ℕ) (hk : 1 ≤ k) (s : ℝ) : HasDerivAt (up k) (upp k s) s := by
  have hsum : HasDerivAt (up k)
      (∑ t ∈ range k, (-(Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
        if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ))) s := by
    unfold up
    exact HasDerivAt.fun_sum fun t _ => hasDerivAt_poissonTerm t s
  convert hsum using 1
  cases k with
  | zero => omega
  | succ m =>
    unfold upp
    simp only [Nat.add_sub_cancel]
    have hsplit :
        ∑ t ∈ range (m + 1), (-(Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
          if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) =
        -(∑ t ∈ range (m + 1), Real.exp (-s) * s ^ t / (t.factorial : ℝ)) +
        ∑ t ∈ range (m + 1),
          (if t = 0 then 0 else Real.exp (-s) * s ^ (t - 1) / ((t - 1).factorial : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    ring

private lemma Ak_pos (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : 0 < Ak k s := by
  unfold Ak
  have h0 : 0 ∈ range k := Finset.mem_range.mpr hk
  refine Finset.sum_pos' (fun t ht => ?_) ⟨0, h0, ?_⟩
  · have htk : (t : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp ht).le
    have h1 : 0 ≤ (k : ℝ) - t := sub_nonneg.mpr htk
    have h2 : 0 < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have h3 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have h4 : 0 ≤ s ^ t := pow_nonneg hs.le t
    positivity
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
    simp only [Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    exact mul_pos hkpos hexp

private lemma up_pos (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) : 0 < up k s := by
  unfold up
  have h0 : 0 ∈ range k := Finset.mem_range.mpr hk
  refine Finset.sum_pos' (fun t _ => ?_) ⟨0, h0, ?_⟩
  · have h2 : 0 < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have h3 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have h4 : 0 ≤ s ^ t := pow_nonneg hs t
    positivity
  · simp [Real.exp_pos]

private lemma exp_neg_le_up (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ≤ up k s := by
  unfold up
  have h0 : 0 ∈ range k := Finset.mem_range.mpr hk
  have hle : Real.exp (-s) * s ^ 0 / ((0 : ℕ).factorial : ℝ) ≤
      ∑ t ∈ range k, Real.exp (-s) * s ^ t / (t.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun t => Real.exp (-s) * s ^ t / (t.factorial : ℝ)) (fun t _ => ?_) h0
    have h2 : 0 < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have h3 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have h4 : 0 ≤ s ^ t := pow_nonneg hs t
    positivity
  simpa using hle

private lemma expPart_lt_exp {N : ℕ} {s : ℝ} (hs : 0 < s) : expPart N s < Real.exp s := by
  have hle : expPart (N + 1) s ≤ Real.exp s := by
    simpa [expPart] using Real.sum_le_exp_of_nonneg hs.le (N + 1)
  have hterm : 0 < s ^ N / (N.factorial : ℝ) := by
    have hfac : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    positivity
  have hsucc : expPart (N + 1) s = expPart N s + s ^ N / (N.factorial : ℝ) := by
    simp [expPart, Finset.sum_range_succ]
  linarith

private lemma up_eq_exp_neg_mul_expPart (k : ℕ) (s : ℝ) :
    up k s = Real.exp (-s) * expPart k s := by
  unfold up expPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

private lemma up_lt_one (k : ℕ) {s : ℝ} (hs : 0 < s) : up k s < 1 := by
  rw [up_eq_exp_neg_mul_expPart]
  have hlt : expPart k s < Real.exp s := expPart_lt_exp hs
  have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
  calc Real.exp (-s) * expPart k s
      < Real.exp (-s) * Real.exp s := mul_lt_mul_of_pos_left hlt hexp
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma Ak_le_k_mul_up (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : Ak k s ≤ (k : ℝ) * up k s := by
  unfold Ak up
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hfac : 0 < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hpow : 0 ≤ s ^ t := pow_nonneg hs t
  have hkt : (k : ℝ) - (t : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hterm : 0 ≤ Real.exp (-s) * s ^ t / (t.factorial : ℝ) := by positivity
  calc ((k : ℝ) - t) / (t.factorial : ℝ) * Real.exp (-s) * s ^ t
      = ((k : ℝ) - t) * (Real.exp (-s) * s ^ t / (t.factorial : ℝ)) := by ring
    _ ≤ (k : ℝ) * (Real.exp (-s) * s ^ t / (t.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hkt hterm

private lemma u_strictMonoOn (k : ℕ) (hk : 1 ≤ k) : StrictMonoOn (u k) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun x _ => (hasDerivAt_u k x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_u k x).deriv]
    exact up_pos k hk (le_of_lt hx)

private lemma u_pos (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : 0 < u k s := by
  have h := u_strictMonoOn k hk (le_refl (0 : ℝ)) (le_of_lt hs) hs
  rwa [u_zero k hk] at h

private lemma u_lt_k (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : u k s < (k : ℝ) := by
  unfold u
  linarith [Ak_pos k hk hs]

private lemma u_lt_self (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : u k s < s := by
  have hmono : StrictMonoOn (fun x => x - u k x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun x _ => ((hasDerivAt_id x).sub (hasDerivAt_u k x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun t => t - u k t) (1 - up k x) x :=
        (hasDerivAt_id x).sub (hasDerivAt_u k x)
      rw [hd.deriv]
      linarith [up_lt_one k hx]
  have h := hmono (le_refl (0 : ℝ)) (le_of_lt hs) hs
  simp only [u_zero k hk, sub_zero] at h
  linarith

private lemma mul_exp_neg_one_le_u (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * Real.exp (-1) ≤ u k s := by
  have hmono : MonotoneOn (fun x => u k x - x * Real.exp (-1)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun x _ =>
        ((hasDerivAt_u k x).sub ((hasDerivAt_id x).mul_const (Real.exp (-1)))).continuousAt.continuousWithinAt
    · exact fun x _ =>
        ((hasDerivAt_u k x).sub ((hasDerivAt_id x).mul_const (Real.exp (-1)))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun t => u k t - t * Real.exp (-1)) (up k x - 1 * Real.exp (-1)) x :=
        (hasDerivAt_u k x).sub ((hasDerivAt_id x).mul_const (Real.exp (-1)))
      rw [hd.deriv]
      simp only [one_mul]
      have h1 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
      have h2 : Real.exp (-x) ≤ up k x := exp_neg_le_up k hk hx.1.le
      linarith
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  simp only [u_zero k hk, zero_mul, sub_zero] at h
  linarith

private lemma mul_up_lt_u (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : s * up k s < u k s := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => u k t - t * up k t) (-x * upp k x) x := by
    intro x
    have h1 := hasDerivAt_u k x
    have h2 := (hasDerivAt_id x).mul (hasDerivAt_up k hk x)
    have h3 : HasDerivAt (fun t => u k t - t * up k t) (up k x - (1 * up k x + x * upp k x)) x :=
      h1.sub h2
    convert h3 using 1
    ring
  have hmono : StrictMonoOn (fun t => u k t - t * up k t) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      unfold upp
      have hfac : 0 < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
      have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have hxpos : 0 < x := hx
      have hpow : 0 < x ^ (k - 1) := pow_pos hxpos (k - 1)
      have hval : -x * -(Real.exp (-x) * x ^ (k - 1) / ((k - 1).factorial : ℝ)) =
          x * (Real.exp (-x) * x ^ (k - 1) / ((k - 1).factorial : ℝ)) := by ring
      rw [hval]
      positivity
  have h := hmono (le_refl (0 : ℝ)) (le_of_lt hs) hs
  simp only [u_zero k hk, zero_mul, sub_zero] at h
  linarith

private lemma phi_eq (k : ℕ) (s : ℝ) : phi k s = 1 - s * up k s / u k s := by
  unfold phi u
  rw [deriv_Ak]
  ring

private lemma phi_pos (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : 0 < phi k s := by
  rw [phi_eq]
  have hu : 0 < u k s := u_pos k hk hs
  have hlt : s * up k s < u k s := mul_up_lt_u k hk hs
  have hdiv : s * up k s / u k s < 1 := (div_lt_one hu).mpr hlt
  linarith

private lemma phi_lt_one (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : phi k s < 1 := by
  rw [phi_eq]
  have hu : 0 < u k s := u_pos k hk hs
  have hup : 0 < up k s := up_pos k hk hs.le
  have hdiv : 0 < s * up k s / u k s := by positivity
  linarith

private lemma rhoE_strictMonoOn (k : ℕ) (hk : 1 ≤ k) : StrictMonoOn (rhoE k) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (rhoE k) ((u k x - x * up k x) / (u k x) ^ 2) x := by
    intro x hx
    have hu : u k x ≠ 0 := (u_pos k hk hx).ne'
    have h : HasDerivAt (rhoE k) ((1 * u k x - x * up k x) / (u k x) ^ 2) x :=
      (hasDerivAt_id x).div (hasDerivAt_u k x) hu
    convert h using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv]
    have hu : 0 < u k x := u_pos k hk hx
    have hnum : 0 < u k x - x * up k x := sub_pos.mpr (mul_up_lt_u k hk hx)
    positivity

/-- Unified binomial inequality: Σ_{j≤r} (k − j) C(m, j) ≤ k C(m, r) for r < k and r + k ≤ m. -/
private lemma binom_weighted_sum_le (k m : ℕ) :
    ∀ r : ℕ, r < k → r + k ≤ m →
      ∑ j ∈ range (r + 1), (k - j) * m.choose j ≤ k * m.choose r := by
  intro r
  induction r with
  | zero =>
    intro _ _
    simp
  | succ r ih =>
    intro hrk hrm
    rw [Finset.sum_range_succ]
    have hih := ih (by omega) (by omega)
    have hchoose : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
      have h := Nat.choose_succ_right_eq m r
      linarith
    have hkm : k * m.choose r ≤ (r + 1) * m.choose (r + 1) := by
      rw [hchoose]
      exact Nat.mul_le_mul_right (m.choose r) (by omega)
    have hsplit : (r + 1) * m.choose (r + 1) + (k - (r + 1)) * m.choose (r + 1) =
        k * m.choose (r + 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega

/-- Coefficient identity connecting the binomial bound to the polynomial ratio. -/
private lemma coeff_bound_for_m (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    let r := min (k - 1) (m - k)
    ∑ j ∈ range (r + 1), ((k : ℝ) - j) / (((m - j).factorial : ℝ) * (j.factorial : ℝ)) ≤
      (min (m - (k - 1)) k : ℝ) / (((k - 1).factorial : ℝ) * ((m - (k - 1)).factorial : ℝ)) := by
  intro r
  have hrk : r < k := by omega
  have hrm : r + k ≤ m := by omega
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [← mul_le_mul_iff_right₀ hmfac_pos]
  have hlhs_eq :
      (∑ j ∈ range (r + 1), ((k : ℝ) - j) / (((m - j).factorial : ℝ) * (j.factorial : ℝ))) *
        (m.factorial : ℝ) =
      ((∑ j ∈ range (r + 1), (k - j) * m.choose j : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjm : j ≤ m := by omega
    have hjk : j ≤ k := by omega
    have hchoose : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfmj : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    rw [Nat.cast_mul, Nat.cast_sub hjk]
    field_simp [hfj, hfmj]
    rw [← hchoose]
    ring
  have hrhs_eq :
      (min (m - (k - 1)) k : ℝ) / (((k - 1).factorial : ℝ) * ((m - (k - 1)).factorial : ℝ)) *
        (m.factorial : ℝ) =
      ((k * m.choose r : ℕ) : ℝ) := by
    by_cases hcase : m ≤ 2 * k - 2
    · have hr_val : r = m - k := by omega
      have hmin_val : min ((m : ℝ) - ((k : ℝ) - 1)) (k : ℝ) = ((m - k + 1 : ℕ) : ℝ) := by
        rw [min_eq_left (by
          have h1 : (m : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcase
          have h2 : (2 * k - 2) + 2 = 2 * k := by omega
          have h3 : ((2 * k - 2 : ℕ) : ℝ) + 2 = 2 * (k : ℝ) := by exact_mod_cast h2
          linarith)]
        have hsub : m - k + 1 + k = m + 1 := by omega
        have hsubr : ((m - k + 1 : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hsub
        linarith
      have hsub_val : m - (k - 1) = m - k + 1 := by omega
      rw [hr_val, hmin_val, hsub_val]
      have hchoose_sym : m.choose (m - k) = m.choose k := Nat.choose_symm hm
      rw [hchoose_sym]
      have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
      have hk_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have h : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega : k ≠ 0)
        exact_mod_cast h.symm
      have hmk_fac : ((m - k + 1).factorial : ℝ) =
          ((m - k + 1 : ℕ) : ℝ) * ((m - k).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m - k)
      have hfk1 : ((k - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      have hfmk1 : ((m - k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k + 1))
      have hmk1_ne : ((m - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_mul]
      field_simp [hfk1, hfmk1]
      rw [← hchoose, hk_fac, hmk_fac]
      ring
    · have hr_val : r = k - 1 := by omega
      have hmin_val : min ((m : ℝ) - ((k : ℝ) - 1)) (k : ℝ) = (k : ℝ) := min_eq_right (by
        have h1 : ((2 * k - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        have h2 : (2 * k - 1) + 1 = 2 * k := by omega
        have h3 : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast h2
        linarith)
      rw [hr_val, hmin_val]
      have hk1_le_m : k - 1 ≤ m := by omega
      have hchoose : (m.choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) *
          ((m - (k - 1)).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk1_le_m
      have hfk1 : ((k - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      have hfmk1 : ((m - (k - 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - (k - 1)))
      rw [Nat.cast_mul]
      field_simp [hfk1, hfmk1]
      linarith [hchoose]
  rw [mul_comm (m.factorial : ℝ), mul_comm (m.factorial : ℝ), hlhs_eq, hrhs_eq]
  exact_mod_cast binom_weighted_sum_le k m r hrk hrm

/-- Finite polynomial version of the pointwise upper bound (1 − u_k'(s)) A_k(s) ≤ (−u_k''(s)) u_k(s). -/
private lemma pointwise_poly_bound (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) (N : ℕ) (hN : k ≤ N) :
    (∑ i ∈ Ico k N, s ^ i / (i.factorial : ℝ)) *
      (∑ j ∈ range k, ((k : ℝ) - j) * s ^ j / (j.factorial : ℝ)) ≤
    (s ^ (k - 1) / ((k - 1).factorial : ℝ)) *
      ((k : ℝ) * expPart N s - ∑ j ∈ range k, ((k : ℝ) - j) * s ^ j / (j.factorial : ℝ)) := by
  have hrhs :
      (k : ℝ) * expPart N s - ∑ j ∈ range k, ((k : ℝ) - j) * s ^ j / (j.factorial : ℝ) =
      ∑ t ∈ Ico 1 N, (min t k : ℝ) * s ^ t / (t.factorial : ℝ) := by
    unfold expPart
    have hsplit : ∑ n ∈ range N, s ^ n / (n.factorial : ℝ) =
        (∑ n ∈ range k, s ^ n / (n.factorial : ℝ)) +
        ∑ n ∈ Ico k N, s ^ n / (n.factorial : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hN]
    rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have hhead :
        ∑ n ∈ range k, ((k : ℝ) * (s ^ n / (n.factorial : ℝ)) -
          ((k : ℝ) - n) * s ^ n / (n.factorial : ℝ)) =
        ∑ t ∈ Ico 1 k, (min t k : ℝ) * s ^ t / (t.factorial : ℝ) := by
      have h0 : ∑ n ∈ range k, ((k : ℝ) * (s ^ n / (n.factorial : ℝ)) -
          ((k : ℝ) - n) * s ^ n / (n.factorial : ℝ)) =
          ∑ n ∈ range k, (n : ℝ) * s ^ n / (n.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [h0]
      have hr : range k = insert 0 (Ico 1 k) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hr, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t ≤ k := (Finset.mem_Ico.mp ht).2.le
      rw [min_eq_left (Nat.cast_le.mpr htk)]
    have htail :
        ∑ n ∈ Ico k N, (k : ℝ) * (s ^ n / (n.factorial : ℝ)) =
        ∑ t ∈ Ico k N, (min t k : ℝ) * s ^ t / (t.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hkt : k ≤ t := (Finset.mem_Ico.mp ht).1
      rw [min_eq_right (Nat.cast_le.mpr hkt)]
      ring
    rw [hhead, htail, Finset.sum_Ico_consecutive _ hk hN]
  rw [hrhs]
  have hrhs_reindex :
      ∑ t ∈ Ico 1 N, (s ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        ((min t k : ℝ) * s ^ t / (t.factorial : ℝ)) =
      ∑ m ∈ Ico k (N + k - 1),
        (min (m - (k - 1)) k : ℝ) / (((k - 1).factorial : ℝ) * ((m - (k - 1)).factorial : ℝ)) *
          s ^ m := by
    refine Finset.sum_bij (fun t _ => t + (k - 1)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Ico] at ht ⊢
      omega
    · intro t₁ _ t₂ _ h
      omega
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      exact ⟨m - (k - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      have hsub : t + (k - 1) - (k - 1) = t := Nat.add_sub_cancel t (k - 1)
      rw [hsub]
      have hcast : ((t + (k - 1) : ℕ) : ℝ) - ((k : ℝ) - 1) = (t : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]; ring
      rw [hcast]
      have hpow : s ^ (k - 1) * s ^ t = s ^ (t + (k - 1)) := by
        rw [← pow_add, add_comm]
      calc (s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((min t k : ℝ) * s ^ t / (t.factorial : ℝ))
          = (min t k : ℝ) / (((k - 1).factorial : ℝ) * (t.factorial : ℝ)) * (s ^ (k - 1) * s ^ t) := by ring
        _ = (min t k : ℝ) / (((k - 1).factorial : ℝ) * (t.factorial : ℝ)) * s ^ (t + (k - 1)) := by rw [hpow]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum, hrhs_reindex]
  have hlhs_group :
      ∑ p ∈ (Ico k N) ×ˢ (range k),
        (s ^ p.1 / (p.1.factorial : ℝ)) * (((k : ℝ) - p.2) * s ^ p.2 / (p.2.factorial : ℝ)) =
      ∑ m ∈ Ico k (N + k - 1),
        (∑ p ∈ ((Ico k N) ×ˢ (range k)).filter (fun p => p.1 + p.2 = m),
          ((k : ℝ) - p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * s ^ m := by
    have hmap : ∀ p ∈ (Ico k N) ×ˢ (range k), p.1 + p.2 ∈ Ico k (N + k - 1) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpm : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
    rw [← hpm, pow_add]
    ring
  rw [hlhs_group]
  refine Finset.sum_le_sum fun m hm => ?_
  have hms : 0 ≤ s ^ m := pow_nonneg hs.le m
  refine mul_le_mul_of_nonneg_right ?_ hms
  set r := min (k - 1) (m - k)
  have hm_ge : k ≤ m := (Finset.mem_Ico.mp hm).1
  let Fset := ((Ico k N) ×ˢ (range k)).filter (fun p => p.1 + p.2 = m)
  have hrew :
      ∑ p ∈ Fset, ((k : ℝ) - p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
      ∑ j ∈ Fset.image Prod.snd,
        ((k : ℝ) - j) / (((m - j).factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
      have hp1 : p.1 = m - p.2 := by omega
      rw [hp1]
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.1 + p₁.2 = m := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 + p₂.2 = m := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (by omega) h
  rw [hrew]
  have hsub : Fset.image Prod.snd ⊆ range (r + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    simp only [Fset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    omega
  have hle_sum :
      ∑ j ∈ Fset.image Prod.snd,
        ((k : ℝ) - j) / (((m - j).factorial : ℝ) * (j.factorial : ℝ)) ≤
      ∑ j ∈ range (r + 1),
        ((k : ℝ) - j) / (((m - j).factorial : ℝ) * (j.factorial : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
    have hjk : (j : ℝ) ≤ (k : ℝ) := by
      have : j < r + 1 := Finset.mem_range.mp hj
      exact_mod_cast (show j ≤ k by omega)
    have hnum : 0 ≤ (k : ℝ) - j := sub_nonneg.mpr hjk
    have hf1 : 0 < ((m - j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m - j))
    have hf2 : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    positivity
  exact hle_sum.trans (coeff_bound_for_m k m hk hm_ge)

/-- Pointwise bound for all k ≥ 1 and s > 0: (1 − u_k'(s)) A_k(s) ≤ (−u_k''(s)) u_k(s). -/
private lemma pointwise_alg_bound (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    (1 - up k s) * Ak k s ≤ (-upp k s) * u k s := by
  let B : ℝ := ∑ j ∈ range k, ((k : ℝ) - j) * s ^ j / (j.factorial : ℝ)
  have hAk : Ak k s = Real.exp (-s) * B := by
    unfold Ak
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hup : 1 - up k s = Real.exp (-s) * (Real.exp s - expPart k s) := by
    rw [up_eq_exp_neg_mul_expPart]
    have h1 : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [h1]
  have hu : u k s = Real.exp (-s) * ((k : ℝ) * Real.exp s - B) := by
    unfold u
    rw [hAk]
    have h1 : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (k : ℝ) - Real.exp (-s) * B
        = (k : ℝ) * (Real.exp (-s) * Real.exp s) - Real.exp (-s) * B := by rw [h1, mul_one]
      _ = Real.exp (-s) * ((k : ℝ) * Real.exp s - B) := by ring
  have hlim_lhs : Tendsto (fun N => (expPart N s - expPart k s) * B) atTop
      (nhds ((Real.exp s - expPart k s) * B)) :=
    ((tendsto_expPart s).sub tendsto_const_nhds).mul_const B
  have hlim_rhs : Tendsto
      (fun N => (s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * expPart N s - B)) atTop
      (nhds ((s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * Real.exp s - B))) :=
    tendsto_const_nhds.mul (((tendsto_expPart s).const_mul (k : ℝ)).sub tendsto_const_nhds)
  have hev : ∀ᶠ N in atTop,
      (expPart N s - expPart k s) * B ≤
      (s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * expPart N s - B) := by
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    have hdiff : expPart N s - expPart k s = ∑ i ∈ Ico k N, s ^ i / (i.factorial : ℝ) := by
      unfold expPart
      have hsplit := Finset.sum_range_add_sum_Ico (fun i => s ^ i / (i.factorial : ℝ)) hN
      linarith
    rw [hdiff]
    exact pointwise_poly_bound k hk hs N hN
  have hlim : (Real.exp s - expPart k s) * B ≤
      (s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * Real.exp s - B) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  have hexp2 : 0 < Real.exp (-s) * Real.exp (-s) := mul_pos (Real.exp_pos (-s)) (Real.exp_pos (-s))
  have hscaled := mul_le_mul_of_nonneg_left hlim hexp2.le
  rw [hup, hAk, hu]
  unfold upp
  calc Real.exp (-s) * (Real.exp s - expPart k s) * (Real.exp (-s) * B)
      = Real.exp (-s) * Real.exp (-s) * ((Real.exp s - expPart k s) * B) := by ring
    _ ≤ Real.exp (-s) * Real.exp (-s) *
          ((s ^ (k - 1) / ((k - 1).factorial : ℝ)) * ((k : ℝ) * Real.exp s - B)) := hscaled
    _ = -( -(Real.exp (-s) * s ^ (k - 1) / ((k - 1).factorial : ℝ))) *
          (Real.exp (-s) * ((k : ℝ) * Real.exp s - B)) := by ring

/-- Pointwise integrand bound for general k ≥ 1: (1 − u_k'(s)) log(k / u_k(s)) ≤ −u_k''(s). -/
private lemma general_integrand_bound (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    (1 - up k s) * Real.log ((k : ℝ) / u k s) ≤ 1 * (-upp k s) := by
  have hu : 0 < u k s := u_pos k hk hs
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog : Real.log ((k : ℝ) / u k s) ≤ Ak k s / u k s := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hu)
    have h2 : (k : ℝ) / u k s - 1 = Ak k s / u k s := by
      have hu' : (k : ℝ) - Ak k s ≠ 0 := hu.ne'
      unfold u
      field_simp [hu']
      ring
    linarith
  have h1up : 0 ≤ 1 - up k s := sub_nonneg.mpr (up_lt_one k hs).le
  have hmul : (1 - up k s) * Real.log ((k : ℝ) / u k s) ≤ (1 - up k s) * (Ak k s / u k s) :=
    mul_le_mul_of_nonneg_left hlog h1up
  have hdiv : (1 - up k s) * (Ak k s / u k s) ≤ -upp k s := by
    rw [← mul_div_assoc, div_le_iff₀ hu]
    exact pointwise_alg_bound k hk hs
  linarith

private lemma hasDerivAt_F (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F k) ((1 - up k s) * Real.log (u k s / (k : ℝ)) + s * up k s / u k s) s := by
  have hu : u k s ≠ 0 := (u_pos k hk hs).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_ne : u k s / (k : ℝ) ≠ 0 := div_ne_zero hu hk_ne
  have h1 : HasDerivAt (fun x => x - u k x) (1 - up k s) s :=
    (hasDerivAt_id s).sub (hasDerivAt_u k s)
  have h2 : HasDerivAt (fun x => Real.log (u k x / (k : ℝ))) (up k s / u k s) s := by
    have h := ((hasDerivAt_u k s).div_const (k : ℝ)).log hdiv_ne
    convert h using 1
    field_simp [hu, hk_ne]
  have h3 := (h1.mul h2).add (hasDerivAt_u k s)
  have heq_f : F k = ((fun x => x - u k x) * fun x => Real.log (u k x / (k : ℝ))) + u k := rfl
  rw [heq_f]
  convert h3 using 1
  field_simp [hu]
  ring

private lemma tendsto_F_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (F k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  unfold F
  have hu0 : Tendsto (u k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Tendsto (u k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u k 0)) :=
      (hasDerivAt_u k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [u_zero k hk] at hc
  have hprod : Tendsto (fun s => (s - u k s) * Real.log (u k s / (k : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbound : Tendsto (fun s : ℝ => s * (Real.log ((k : ℝ) * Real.exp 1) - Real.log s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun s : ℝ => s * Real.log ((k : ℝ) * Real.exp 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hid : Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hid.mul_const (Real.log ((k : ℝ) * Real.exp 1))
      have h2 : Tendsto (fun s : ℝ => s * Real.log s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hsqrt : Tendsto (fun s : ℝ => 2 * Real.sqrt s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hc : Tendsto (fun s : ℝ => 2 * Real.sqrt s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt 0)) :=
            (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using hc
        refine squeeze_zero_norm' ?_ hsqrt
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
        have hs0 : 0 < s := hs.1
        have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
        have hlog_neg : Real.log s < 0 := Real.log_neg hs0 hs.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0, abs_of_neg hlog_neg]
        have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
        have hlog_inv : -Real.log s = 2 * Real.log (1 / Real.sqrt s) := by
          have h1 : Real.log s = 2 * Real.log (Real.sqrt s) := by
            conv_lhs => rw [← hsq]
            rw [Real.log_mul hsq_pos.ne' hsq_pos.ne']
            ring
          rw [Real.log_div one_ne_zero hsq_pos.ne', Real.log_one, zero_sub, h1]
          ring
        rw [hlog_inv]
        have hle := Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)
        have hmul : s * (2 * Real.log (1 / Real.sqrt s)) ≤ s * (2 * (1 / Real.sqrt s - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0.le
        have hsimp : s * (2 * (1 / Real.sqrt s - 1)) = 2 * Real.sqrt s - 2 * s := by
          field_simp [hsq_pos.ne']
          nlinarith [hsq]
        linarith
      have h3 := h1.sub h2
      simpa [mul_sub] using h3
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2.le
    have hu_pos : 0 < u k s := u_pos k hk hs0
    have hu_lt_k : u k s < (k : ℝ) := u_lt_k k hk hs0
    have hu_lt_s : u k s < s := u_lt_self k hk hs0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlog_neg : Real.log (u k s / (k : ℝ)) < 0 :=
      Real.log_neg (div_pos hu_pos hk_pos) ((div_lt_one hk_pos).mpr hu_lt_k)
    have hlow : s * Real.exp (-1) ≤ u k s := mul_exp_neg_one_le_u k hk hs0.le hs1
    have hlog_ge : Real.log s - Real.log ((k : ℝ) * Real.exp 1) ≤ Real.log (u k s / (k : ℝ)) := by
      have hdiv_ge : s / ((k : ℝ) * Real.exp 1) ≤ u k s / (k : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hk_pos (Real.exp_pos 1)) hk_pos]
        have h1 : s = s * Real.exp (-1) * Real.exp 1 := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have h2 : s * (k : ℝ) = (s * Real.exp (-1)) * ((k : ℝ) * Real.exp 1) := by
          calc s * (k : ℝ) = (s * Real.exp (-1) * Real.exp 1) * (k : ℝ) := by rw [← h1]
            _ = (s * Real.exp (-1)) * ((k : ℝ) * Real.exp 1) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right hlow (mul_pos hk_pos (Real.exp_pos 1)).le
      have hlog_mono := Real.log_le_log (div_pos hs0 (mul_pos hk_pos (Real.exp_pos 1))) hdiv_ge
      rwa [Real.log_div hs0.ne' (mul_pos hk_pos (Real.exp_pos 1)).ne'] at hlog_mono
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hu_lt_s), abs_of_neg hlog_neg]
    have h1 : s - u k s ≤ s := by linarith
    have h2 : -Real.log (u k s / (k : ℝ)) ≤ Real.log ((k : ℝ) * Real.exp 1) - Real.log s := by
      linarith
    have h3 : 0 ≤ -Real.log (u k s / (k : ℝ)) := by linarith
    exact mul_le_mul h1 h2 h3 hs0.le
  simpa using hprod.add hu0

private lemma phi_intervalIntegrable (k : ℕ) (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (phi k) volume 0 L := by
  have hcont : ContinuousOn (phi k) (Set.Ioc 0 L) := by
    intro s hs
    have hu : u k s ≠ 0 := (u_pos k hk hs.1).ne'
    have h1 : ContinuousAt (fun x => 1 - x * up k x / u k x) s := by
      refine continuousAt_const.sub ?_
      exact (continuousAt_id.mul (hasDerivAt_up k hk s).continuousAt).div
        (hasDerivAt_u k s).continuousAt hu
    have heq : phi k = fun x => 1 - x * up k x / u k x := funext (phi_eq k)
    rw [heq]
    exact h1.continuousWithinAt
  have haesm : AEStronglyMeasurable (phi k) (volume.restrict (Set.uIoc 0 L)) := by
    rw [Set.uIoc_of_le hL.le]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 L)), ‖phi k s‖ ≤ (1 : ℝ) := by
    rw [Set.uIoc_of_le hL.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (phi_pos k hk hs.1)]
    exact (phi_lt_one k hk hs.1).le
  have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIoc 0 L) volume :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  exact intervalIntegrable_iff.mpr (h1.mono' haesm hbound)

/-- Master integration-by-parts upper bound on L − Q_k(L) for any pointwise factor c. -/
private lemma master_ibp_bound (k : ℕ) (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L) (c : ℝ)
    (hbound : ∀ s ∈ Set.Ioc 0 L, (1 - up k s) * Real.log ((k : ℝ) / u k s) ≤ c * (-upp k s)) :
    L - Q k L ≤ F k L + c * (1 - up k L) := by
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) L,
      (L - ε) - (∫ s in ε..L, phi k s) ≤ F k L - F k ε + c * (up k ε - up k L) := by
    intro ε hε
    have hεL : ε ≤ L := hε.2.le
    have hF_deriv : ∀ s ∈ Set.uIcc ε L,
        HasDerivAt (F k) ((1 - up k s) * Real.log (u k s / (k : ℝ)) + s * up k s / u k s) s := by
      intro s hs
      rw [Set.uIcc_of_le hεL] at hs
      exact hasDerivAt_F k hk (lt_of_lt_of_le hε.1 hs.1)
    have hF_cont : ContinuousOn
        (fun s => (1 - up k s) * Real.log (u k s / (k : ℝ)) + s * up k s / u k s)
        (Set.uIcc ε L) := by
      rw [Set.uIcc_of_le hεL]
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
      have hu : u k s ≠ 0 := (u_pos k hk hs0).ne'
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_ne : u k s / (k : ℝ) ≠ 0 := div_ne_zero hu hk_ne
      have h1 : ContinuousAt (fun x => (1 - up k x) * Real.log (u k x / (k : ℝ))) s :=
        (continuousAt_const.sub (hasDerivAt_up k hk s).continuousAt).mul
          (((hasDerivAt_u k s).continuousAt.div_const (k : ℝ)).log hdiv_ne)
      have h2 : ContinuousAt (fun x => x * up k x / u k x) s :=
        (continuousAt_id.mul (hasDerivAt_up k hk s).continuousAt).div
          (hasDerivAt_u k s).continuousAt hu
      exact (h1.add h2).continuousWithinAt
    have hftc_F :
        ∫ s in ε..L, ((1 - up k s) * Real.log (u k s / (k : ℝ)) + s * up k s / u k s) =
        F k L - F k ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_cont.intervalIntegrable
    have hcont_rem : ContinuousOn
        (fun s => (1 - up k s) * Real.log ((k : ℝ) / u k s)) (Set.uIcc ε L) := by
      rw [Set.uIcc_of_le hεL]
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
      have hu : u k s ≠ 0 := (u_pos k hk hs0).ne'
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_ne : (k : ℝ) / u k s ≠ 0 := div_ne_zero hk_ne hu
      have h1 : ContinuousAt (fun x => (1 - up k x) * Real.log ((k : ℝ) / u k x)) s :=
        (continuousAt_const.sub (hasDerivAt_up k hk s).continuousAt).mul
          ((continuousAt_const.div (hasDerivAt_u k s).continuousAt hu).log hdiv_ne)
      exact h1.continuousWithinAt
    have hcont_phi : ContinuousOn (fun s => 1 - phi k s) (Set.uIcc ε L) := by
      rw [Set.uIcc_of_le hεL]
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
      have hu : u k s ≠ 0 := (u_pos k hk hs0).ne'
      have heq : (fun x => 1 - phi k x) = fun x => x * up k x / u k x := by
        ext x; rw [phi_eq]; ring
      rw [heq]
      exact ((continuousAt_id.mul (hasDerivAt_up k hk s).continuousAt).div
        (hasDerivAt_u k s).continuousAt hu).continuousWithinAt
    have hcont_upp : ContinuousOn (fun s => c * (-upp k s)) (Set.uIcc ε L) := by
      unfold upp
      fun_prop
    have hident :
        ∫ s in ε..L, (1 - phi k s) =
        (F k L - F k ε) + ∫ s in ε..L, (1 - up k s) * Real.log ((k : ℝ) / u k s) := by
      rw [← hftc_F, ← intervalIntegral.integral_add hF_cont.intervalIntegrable
        hcont_rem.intervalIntegrable]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hεL] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
      have hu : 0 < u k s := u_pos k hk hs0
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hlog_inv : Real.log ((k : ℝ) / u k s) = -Real.log (u k s / (k : ℝ)) := by
        rw [Real.log_div hkpos.ne' hu.ne', Real.log_div hu.ne' hkpos.ne']
        ring
      rw [phi_eq, hlog_inv]
      ring
    have hftc_up : ∫ s in ε..L, (c * (-upp k s)) = c * (up k ε - up k L) := by
      have hd : ∀ s ∈ Set.uIcc ε L, HasDerivAt (fun x => -(c * up k x)) (c * (-upp k s)) s := by
        intro s _
        have h := ((hasDerivAt_up k hk s).const_mul c).neg
        convert h using 1
        ring
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_upp.intervalIntegrable
      linarith
    have hmono :
        ∫ s in ε..L, (1 - up k s) * Real.log ((k : ℝ) / u k s) ≤
        ∫ s in ε..L, (c * (-upp k s)) := by
      refine intervalIntegral.integral_mono_on hεL hcont_rem.intervalIntegrable
        hcont_upp.intervalIntegrable fun s hs => ?_
      exact hbound s ⟨lt_of_lt_of_le hε.1 hs.1, hs.2⟩
    have hsub_int : ∫ s in ε..L, (1 - phi k s) = (L - ε) - ∫ s in ε..L, phi k s := by
      have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume ε L :=
        intervalIntegrable_const
      have hphi_int : IntervalIntegrable (phi k) volume ε L := by
        have hsub : phi k = fun x => 1 - (1 - phi k x) := by ext x; ring
        rw [hsub]
        exact h1.sub hcont_phi.intervalIntegrable
      rw [intervalIntegral.integral_sub h1 hphi_int, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
    linarith
  -- Pass to the limit ε → 0+
  have hQ_lim : Tendsto (fun ε => ∫ s in ε..L, phi k s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Q k L)) := by
    have hint := phi_intervalIntegrable k hk hL
    have hsplit : ∀ ε ∈ Set.Ioo (0 : ℝ) L,
        ∫ s in ε..L, phi k s = Q k L - ∫ s in (0 : ℝ)..ε, phi k s := by
      intro ε hε
      have h1 : IntervalIntegrable (phi k) volume 0 ε :=
        hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1.le hε.2.le))
      have h2 : IntervalIntegrable (phi k) volume ε L :=
        hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      unfold Q
      linarith
    have hzero : Tendsto (fun ε => ∫ s in (0 : ℝ)..ε, phi k s) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
      have hnorm : ‖∫ s in (0 : ℝ)..ε, phi k s‖ ≤ 1 * |ε - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [Set.uIoc_of_le hε.1.le] at hs
        rw [Real.norm_eq_abs, abs_of_pos (phi_pos k hk hs.1)]
        exact (phi_lt_one k hk hs.1).le
      simpa [abs_of_pos hε.1] using hnorm
    have hsub_lim : Tendsto (fun ε => Q k L - ∫ s in (0 : ℝ)..ε, phi k s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q k L)) := by
      simpa using tendsto_const_nhds.sub hzero
    refine hsub_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    exact (hsplit ε hε).symm
  have hlhs_lim : Tendsto (fun ε => (L - ε) - ∫ s in ε..L, phi k s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L - Q k L)) := by
    have h1 : Tendsto (fun ε : ℝ => L - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := L)).sub hid
    exact h1.sub hQ_lim
  have hup_lim : Tendsto (up k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : Tendsto (up k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (up k 0)) :=
      (hasDerivAt_up k hk 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [up_zero k hk] at hc
  have hrhs_lim : Tendsto (fun ε => F k L - F k ε + c * (up k ε - up k L))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F k L + c * (1 - up k L))) := by
    have h1 : Tendsto (fun ε => F k L - F k ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F k L)) := by
      simpa using tendsto_const_nhds.sub (tendsto_F_zero k hk)
    have h2 : Tendsto (fun ε => c * (up k ε - up k L)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c * (1 - up k L))) :=
      tendsto_const_nhds.mul (hup_lim.sub tendsto_const_nhds)
    exact h1.add h2
  refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
  exact hstep ε hε

/-- Elementary bound m ≤ 2^(m−1) for all m ≥ 1. -/
private lemma nat_le_two_pow_pred : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => norm_num
    | succ r ih =>
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega

/-- At L = 2k, (2 + 1/k) A_k(2k) < 1 for every k ≥ 1, hence ρ_E(k, 2k) < 2 + 1/k. -/
private lemma rhoE_two_mul_lt (k : ℕ) (hk : 1 ≤ k) : rhoE k (2 * (k : ℝ)) < 2 + 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu : 0 < u k (2 * (k : ℝ)) := u_pos k hk (by positivity)
  have hgoal : (2 + 1 / (k : ℝ)) * Ak k (2 * (k : ℝ)) < 1 := by
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one]
      have hAk1 : Ak 1 (2 * (1 : ℝ)) = Real.exp (-2) := by
        unfold Ak
        simp
      rw [hAk1]
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
        simp [Finset.sum_range_succ] at h
        linarith
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        nlinarith
      have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
      rw [hinv]
      have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
      have h3 : (3 : ℝ) * (Real.exp 2)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ hexp2_pos]
        linarith
      norm_num at h3 ⊢
      linarith
    · have hk2 : 2 ≤ k := by omega
      -- Bound Ak k (2k) < (1/2) * (2 / e)^k
      have hAk_bnd : Ak k (2 * (k : ℝ)) < (1 / 2 : ℝ) * (2 / Real.exp 1) ^ k := by
        have hsum_le :
            ∑ t ∈ range k, ((k : ℝ) - t) / (t.factorial : ℝ) * (2 * (k : ℝ)) ^ t ≤
            (2 : ℝ) ^ (k - 1) * expPart k (k : ℝ) := by
          unfold expPart
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht => ?_
          have htk : t < k := Finset.mem_range.mp ht
          have hm1 : 1 ≤ k - t := by omega
          have hpow_nat : (k - t) * 2 ^ t ≤ 2 ^ (k - 1) := by
            have h1 := nat_le_two_pow_pred (k - t) hm1
            calc (k - t) * 2 ^ t
                ≤ 2 ^ (k - t - 1) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) h1
              _ = 2 ^ ((k - t - 1) + t) := (pow_add 2 _ _).symm
              _ = 2 ^ (k - 1) := by congr 1; omega
          have hpow_r : ((k : ℝ) - t) * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (k - 1) := by
            have hcast : (((k - t) * 2 ^ t : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by
              exact_mod_cast hpow_nat
            rw [Nat.cast_mul, Nat.cast_sub htk.le, Nat.cast_pow, Nat.cast_pow] at hcast
            simpa using hcast
          have hfac : 0 < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
          have hkp : 0 ≤ (k : ℝ) ^ t := pow_nonneg hkpos.le t
          calc ((k : ℝ) - t) / (t.factorial : ℝ) * (2 * (k : ℝ)) ^ t
              = (((k : ℝ) - t) * (2 : ℝ) ^ t) * ((k : ℝ) ^ t / (t.factorial : ℝ)) := by
                rw [mul_pow]; ring
            _ ≤ (2 : ℝ) ^ (k - 1) * ((k : ℝ) ^ t / (t.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right hpow_r (by positivity)
        have hAk_eq : Ak k (2 * (k : ℝ)) = Real.exp (-(2 * (k : ℝ))) *
            ∑ t ∈ range k, ((k : ℝ) - t) / (t.factorial : ℝ) * (2 * (k : ℝ)) ^ t := by
          unfold Ak
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
        rw [hAk_eq]
        have hlt_exp : expPart k (k : ℝ) < Real.exp (k : ℝ) := expPart_lt_exp hkpos
        have hexp_neg : 0 < Real.exp (-(2 * (k : ℝ))) := Real.exp_pos _
        have h2pow : 0 < (2 : ℝ) ^ (k - 1) := by positivity
        have h1 : Real.exp (-(2 * (k : ℝ))) *
            ∑ t ∈ range k, ((k : ℝ) - t) / (t.factorial : ℝ) * (2 * (k : ℝ)) ^ t <
            Real.exp (-(2 * (k : ℝ))) * ((2 : ℝ) ^ (k - 1) * Real.exp (k : ℝ)) := by
          refine mul_lt_mul_of_pos_left ?_ hexp_neg
          exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_left hlt_exp h2pow)
        refine lt_of_lt_of_eq h1 ?_
        have hexp_mul : Real.exp (-(2 * (k : ℝ))) * Real.exp (k : ℝ) = Real.exp (-(k : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_pow : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
          rw [← Real.exp_nat_mul]; simp
        have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [div_pow, hexp_pow]
        have hexp_k_pos : 0 < Real.exp (k : ℝ) := Real.exp_pos _
        have hexp_neg_k : Real.exp (-(k : ℝ)) = (Real.exp (k : ℝ))⁻¹ := Real.exp_neg (k : ℝ)
        calc Real.exp (-(2 * (k : ℝ))) * ((2 : ℝ) ^ (k - 1) * Real.exp (k : ℝ))
            = (2 : ℝ) ^ (k - 1) * (Real.exp (-(2 * (k : ℝ))) * Real.exp (k : ℝ)) := by ring
          _ = (2 : ℝ) ^ (k - 1) * Real.exp (-(k : ℝ)) := by rw [hexp_mul]
          _ = (2 : ℝ) ^ (k - 1) / Real.exp (k : ℝ) := by rw [hexp_neg_k, div_eq_mul_inv]
          _ = 1 / 2 * ((2 : ℝ) ^ k / Real.exp (k : ℝ)) := by rw [h2k]; ring
      have he52 : (5 / 2 : ℝ) < Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
        simp [Finset.sum_range_succ] at h
        norm_num at h
        linarith
      have hratio_le : 2 / Real.exp 1 ≤ 4 / 5 := by
        rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hratio_nonneg : 0 ≤ 2 / Real.exp 1 := by positivity
      have hpow_le : (2 / Real.exp 1) ^ k ≤ (4 / 5 : ℝ) ^ 2 := by
        calc (2 / Real.exp 1) ^ k
            ≤ (4 / 5 : ℝ) ^ k := pow_le_pow_left₀ hratio_nonneg hratio_le k
          _ ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
      have hcoeff_le : 2 + 1 / (k : ℝ) ≤ 5 / 2 := by
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hinv : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2r
        linarith
      have hcoeff_pos : 0 < 2 + 1 / (k : ℝ) := by positivity
      calc (2 + 1 / (k : ℝ)) * Ak k (2 * (k : ℝ))
          < (2 + 1 / (k : ℝ)) * ((1 / 2 : ℝ) * (2 / Real.exp 1) ^ k) :=
            mul_lt_mul_of_pos_left hAk_bnd hcoeff_pos
        _ ≤ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ 2) := by
            have h1 : (1 / 2 : ℝ) * (2 / Real.exp 1) ^ k ≤ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ 2 := by
              nlinarith
            have h2 : 0 ≤ (1 / 2 : ℝ) * (2 / Real.exp 1) ^ k := by positivity
            exact mul_le_mul hcoeff_le h1 h2 (by norm_num)
        _ < 1 := by norm_num
  unfold rhoE
  rw [div_lt_iff₀ (show 0 < (k : ℝ) - Ak k (2 * (k : ℝ)) from hu)]
  have h1 : (2 + 1 / (k : ℝ)) * ((k : ℝ) - Ak k (2 * (k : ℝ))) =
      2 * (k : ℝ) + 1 - (2 + 1 / (k : ℝ)) * Ak k (2 * (k : ℝ)) := by
    field_simp [hkpos.ne']
  linarith

/-- General k ≥ 1 upper bound: L − 2k < 1 and ρ_E(k, L) < 2 + 1/k at any positive root of Q_k(L) = k. -/
private lemma upper_general (k : ℕ) (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L) (hQ : Q k L = k) :
    L - 2 * (k : ℝ) < 1 ∧ rhoE k L < 2 + 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu : 0 < u k L := u_pos k hk hL
  have hAk : 0 < Ak k L := Ak_pos k hk hL
  have hup : 0 < up k L := up_pos k hk hL.le
  have hLu : 0 < L - u k L := sub_pos.mpr (u_lt_self k hk hL)
  have hlog_neg : Real.log (u k L / (k : ℝ)) < 0 :=
    Real.log_neg (div_pos hu hkpos) ((div_lt_one hkpos).mpr (u_lt_k k hk hL))
  have hibp := master_ibp_bound k hk hL 1 (fun s hs => general_integrand_bound k hk hs.1)
  rw [hQ] at hibp
  unfold F u at hibp
  have hmain : L - 2 * (k : ℝ) ≤
      1 - Ak k L - up k L + (L - ((k : ℝ) - Ak k L)) * Real.log (((k : ℝ) - Ak k L) / (k : ℝ)) := by
    linarith
  have hdelta : L - 2 * (k : ℝ) < 1 := by
    have hprod_neg : (L - ((k : ℝ) - Ak k L)) * Real.log (((k : ℝ) - Ak k L) / (k : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (by simpa [u] using hLu) (by simpa [u] using hlog_neg)
    linarith
  refine ⟨hdelta, ?_⟩
  by_cases hL2k : 2 * (k : ℝ) ≤ L
  · have hlog_le : Real.log (((k : ℝ) - Ak k L) / (k : ℝ)) ≤ -Ak k L / (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu hkpos)
      have h2 : ((k : ℝ) - Ak k L) / (k : ℝ) - 1 = -Ak k L / (k : ℝ) := by
        field_simp [hkpos.ne']
        ring
      simpa [u, h2] using h1
    have hcoef_gt : (k : ℝ) < L - ((k : ℝ) - Ak k L) := by linarith
    have hprod_lt :
        (L - ((k : ℝ) - Ak k L)) * Real.log (((k : ℝ) - Ak k L) / (k : ℝ)) < -Ak k L := by
      have hneg : -Ak k L / (k : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) hkpos
      have h1 : (L - ((k : ℝ) - Ak k L)) * Real.log (((k : ℝ) - Ak k L) / (k : ℝ)) ≤
          (L - ((k : ℝ) - Ak k L)) * (-Ak k L / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith)
      have h2 : (L - ((k : ℝ) - Ak k L)) * (-Ak k L / (k : ℝ)) < (k : ℝ) * (-Ak k L / (k : ℝ)) :=
        mul_lt_mul_of_neg_right hcoef_gt hneg
      have h3 : (k : ℝ) * (-Ak k L / (k : ℝ)) = -Ak k L := by
        field_simp [hkpos.ne']
      linarith
    have hup_ge : Ak k L / (k : ℝ) ≤ up k L := by
      rw [div_le_iff₀ hkpos]
      linarith [Ak_le_k_mul_up k hL.le]
    have hL_lt : L < 2 * (k : ℝ) + 1 - (2 + 1 / (k : ℝ)) * Ak k L := by
      have hcomb : 2 * Ak k L + Ak k L / (k : ℝ) = (2 + 1 / (k : ℝ)) * Ak k L := by ring
      linarith
    unfold rhoE
    rw [div_lt_iff₀ (show 0 < (k : ℝ) - Ak k L from hu)]
    have hmul : (2 + 1 / (k : ℝ)) * ((k : ℝ) - Ak k L) =
        2 * (k : ℝ) + 1 - (2 + 1 / (k : ℝ)) * Ak k L := by
      field_simp [hkpos.ne']
    linarith
  · push Not at hL2k
    have hmono := rhoE_strictMonoOn k hk (Set.mem_Ioi.mpr hL) (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 2 * (k : ℝ))) hL2k
    exact hmono.trans (rhoE_two_mul_lt k hk)

/-- Elementary logarithmic bound: log y ≤ (y − y⁻¹) / 2 for all y ≥ 1. -/
private lemma log_le_half_sub_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t => (t - t⁻¹) / 2 - Real.log t) ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => t - t⁻¹) (1 + (x ^ 2)⁻¹) x := by
      have hi := hasDerivAt_inv hx0
      have hsub : HasDerivAt (fun t : ℝ => t - t⁻¹) (1 - -(x ^ 2)⁻¹) x :=
        (hasDerivAt_id x).sub hi
      have hval : 1 - -(x ^ 2)⁻¹ = 1 + (x ^ 2)⁻¹ := by ring
      rwa [hval] at hsub
    have h2 := (h1.div_const 2).sub (Real.hasDerivAt_log hx0)
    convert h2 using 1
    field_simp [hx0]
    ring
  have hmono : MonotoneOn (fun t => (t - t⁻¹) / 2 - Real.log t) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have h := hmono (le_refl (1 : ℝ)) hy hy
  simp only [inv_one, sub_self, zero_div, Real.log_one] at h
  linarith

/-- Nonnegative power-series coefficients for the k = 2 refined bound. -/
private def k2Coeff (m : ℕ) : ℝ :=
  ((m : ℝ) - 8) * (2 : ℝ) ^ m + 12 + 10 * (m : ℝ) + 2 * (m : ℝ) * ((m : ℝ) - 1) -
    if m = 0 then 4 else if m = 1 then 8 else if m = 2 then 10 else if m = 3 then 6 else 0

private lemma k2Coeff_nonneg (m : ℕ) : 0 ≤ k2Coeff m := by
  unfold k2Coeff
  by_cases hm : m < 8
  · interval_cases m <;> norm_num
  · have h8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
    have hne0 : m ≠ 0 := by omega
    have hne1 : m ≠ 1 := by omega
    have hne2 : m ≠ 2 := by omega
    have hne3 : m ≠ 3 := by omega
    simp only [hne0, hne1, hne2, hne3, ↓reduceIte, sub_zero]
    have h1 : 0 ≤ ((m : ℝ) - 8) * (2 : ℝ) ^ m := by
      exact mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) - 1) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith

private lemma x_mul_expPart (x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    x * expPart (N - 1) x = ∑ m ∈ range N, (m : ℝ) * x ^ m / (m.factorial : ℝ) := by
  cases N with
  | zero => omega
  | succ M =>
    simp only [Nat.add_sub_cancel]
    unfold expPart
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hfac]

private lemma xsq_mul_expPart (x : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    x ^ 2 * expPart (N - 2) x =
      ∑ m ∈ range N, (m : ℝ) * ((m : ℝ) - 1) * x ^ m / (m.factorial : ℝ) := by
  cases N with
  | zero => omega
  | succ M =>
    cases M with
    | zero => omega
    | succ K =>
      rw [show K + 1 + 1 - 2 = K by omega]
      unfold expPart
      rw [Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.cast_one, sub_self, mul_zero]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfac : ((n + 2).factorial : ℝ) =
          ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, show x ^ (n + 2) = x ^ 2 * x ^ n by ring]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
      have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast at hn1 hn2 ⊢
      field_simp [hn1, hn2, hf]
      ring

/-- Nonnegativity of the exact k = 2 exponential-polynomial remainder H(s) ≥ 0 for s ≥ 0. -/
private lemma k2_exp_poly_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (2 * s - 8) * Real.exp (2 * s) + (12 + 10 * s + 2 * s ^ 2) * Real.exp s -
      (4 + 8 * s + 5 * s ^ 2 + s ^ 3) := by
  let Hpart : ℕ → ℝ := fun N =>
    (2 * s) * expPart (N - 1) (2 * s) - 8 * expPart N (2 * s) +
    12 * expPart N s + 10 * (s * expPart (N - 1) s) + 2 * (s ^ 2 * expPart (N - 2) s) -
    (4 + 8 * s + 5 * s ^ 2 + s ^ 3)
  have hlim : Tendsto Hpart atTop
      (nhds ((2 * s - 8) * Real.exp (2 * s) + (12 + 10 * s + 2 * s ^ 2) * Real.exp s -
        (4 + 8 * s + 5 * s ^ 2 + s ^ 3))) := by
    have hshift1 : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩
    have hshift2 : Tendsto (fun N : ℕ => N - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 2, fun a ha => by omega⟩
    have h1 := ((tendsto_expPart (2 * s)).comp hshift1).const_mul (2 * s)
    have h2 := (tendsto_expPart (2 * s)).const_mul 8
    have h3 := (tendsto_expPart s).const_mul 12
    have h4 := (((tendsto_expPart s).comp hshift1).const_mul s).const_mul 10
    have h5 := (((tendsto_expPart s).comp hshift2).const_mul (s ^ 2)).const_mul 2
    have hall := ((((h1.sub h2).add h3).add h4).add h5).sub (tendsto_const_nhds (x := 4 + 8 * s + 5 * s ^ 2 + s ^ 3))
    have hval :
        (2 * s * Real.exp (2 * s) - 8 * Real.exp (2 * s) + 12 * Real.exp s +
          10 * (s * Real.exp s) + 2 * (s ^ 2 * Real.exp s) -
          (4 + 8 * s + 5 * s ^ 2 + s ^ 3)) =
        ((2 * s - 8) * Real.exp (2 * s) + (12 + 10 * s + 2 * s ^ 2) * Real.exp s -
          (4 + 8 * s + 5 * s ^ 2 + s ^ 3)) := by ring
    rwa [hval] at hall
  have hev : ∀ᶠ N in atTop, 0 ≤ Hpart N := by
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hpoly :
        4 + 8 * s + 5 * s ^ 2 + s ^ 3 =
        ∑ m ∈ range N,
          (if m = 0 then (4 : ℝ) else if m = 1 then 8 else if m = 2 then 10 else if m = 3 then 6 else 0) *
            s ^ m / (m.factorial : ℝ) := by
      have hsplit : range N = range 4 ∪ Ico 4 N := by
        ext m
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega)]
      have htail : ∑ m ∈ Ico 4 N,
          (if m = 0 then (4 : ℝ) else if m = 1 then 8 else if m = 2 then 10 else if m = 3 then 6 else 0) *
            s ^ m / (m.factorial : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm4 : 4 ≤ m := (Finset.mem_Ico.mp hm).1
        have h0 : m ≠ 0 := by omega
        have h1 : m ≠ 1 := by omega
        have h2 : m ≠ 2 := by omega
        have h3 : m ≠ 3 := by omega
        simp [h0, h1, h2, h3]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num [Nat.factorial]
      ring
    have hHpart : Hpart N = ∑ m ∈ range N, k2Coeff m * (s ^ m / (m.factorial : ℝ)) := by
      dsimp only [Hpart]
      rw [x_mul_expPart (2 * s) N (by omega), x_mul_expPart s N (by omega),
        xsq_mul_expPart s N (by omega), hpoly]
      unfold expPart
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold k2Coeff
      rw [mul_pow]
      ring
    rw [hHpart]
    refine Finset.sum_nonneg fun m _ => ?_
    have hc : 0 ≤ k2Coeff m := k2Coeff_nonneg m
    have hf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hp : 0 ≤ s ^ m := pow_nonneg hs m
    positivity
  exact ge_of_tendsto hlim hev

/-- Refined pointwise integrand bound for k = 2 with factor c = 3/4. -/
private lemma k2_integrand_bound {s : ℝ} (hs : 0 < s) :
    (1 - up 2 s) * Real.log ((2 : ℝ) / u 2 s) ≤ (3 / 4 : ℝ) * (-upp 2 s) := by
  have hu : 0 < u 2 s := u_pos 2 (by norm_num) hs
  have hu_lt : u 2 s < 2 := u_lt_k 2 (by norm_num) hs
  have hge1 : 1 ≤ (2 : ℝ) / u 2 s := (one_le_div hu).mpr hu_lt.le
  have hlog := log_le_half_sub_inv hge1
  have h1up : 0 ≤ 1 - up 2 s := sub_nonneg.mpr (up_lt_one 2 hs).le
  have hstep1 : (1 - up 2 s) * Real.log ((2 : ℝ) / u 2 s) ≤
      (1 - up 2 s) * (((2 : ℝ) / u 2 s - ((2 : ℝ) / u 2 s)⁻¹) / 2) :=
    mul_le_mul_of_nonneg_left hlog h1up
  -- Express Ak 2 s, u 2 s, up 2 s, upp 2 s explicitly
  have hAk2 : Ak 2 s = (2 + s) * Real.exp (-s) := by
    unfold Ak
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
    ring
  have hu2 : u 2 s = 2 - (2 + s) * Real.exp (-s) := by
    unfold u; rw [hAk2]; norm_num
  have hup2 : up 2 s = (1 + s) * Real.exp (-s) := by
    unfold up
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
    ring
  have hupp2 : -upp 2 s = s * Real.exp (-s) := by
    unfold upp
    norm_num [Nat.factorial]
    ring
  have hstep2 : (1 - up 2 s) * (((2 : ℝ) / u 2 s - ((2 : ℝ) / u 2 s)⁻¹) / 2) ≤
      (3 / 4 : ℝ) * (-upp 2 s) := by
    have h4u : 0 < 4 * u 2 s := by linarith
    have hrew : (1 - up 2 s) * (((2 : ℝ) / u 2 s - ((2 : ℝ) / u 2 s)⁻¹) / 2) =
        (1 - up 2 s) * (4 - (u 2 s) ^ 2) / (4 * u 2 s) := by
      field_simp [hu.ne']
      ring
    rw [hrew, div_le_iff₀ h4u]
    have hH := k2_exp_poly_nonneg hs.le
    have hexp3 : 0 < Real.exp (-3 * s) := Real.exp_pos (-3 * s)
    have hscaled := mul_nonneg hexp3.le hH
    have he1 : Real.exp (-3 * s) * Real.exp (2 * s) = Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-3 * s) * Real.exp s = Real.exp (-s) * Real.exp (-s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-3 * s) = Real.exp (-s) * Real.exp (-s) * Real.exp (-s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hdiff : (3 / 4 : ℝ) * (-upp 2 s) * (4 * u 2 s) - (1 - up 2 s) * (4 - (u 2 s) ^ 2) =
        Real.exp (-3 * s) * ((2 * s - 8) * Real.exp (2 * s) +
          (12 + 10 * s + 2 * s ^ 2) * Real.exp s - (4 + 8 * s + 5 * s ^ 2 + s ^ 3)) := by
      rw [hu2, hup2, hupp2]
      calc (3 / 4 : ℝ) * (s * Real.exp (-s)) * (4 * (2 - (2 + s) * Real.exp (-s))) -
            (1 - (1 + s) * Real.exp (-s)) * (4 - (2 - (2 + s) * Real.exp (-s)) ^ 2)
          = (2 * s - 8) * Real.exp (-s) +
            (12 + 10 * s + 2 * s ^ 2) * (Real.exp (-s) * Real.exp (-s)) -
            (4 + 8 * s + 5 * s ^ 2 + s ^ 3) * (Real.exp (-s) * Real.exp (-s) * Real.exp (-s)) := by
            ring
        _ = (2 * s - 8) * (Real.exp (-3 * s) * Real.exp (2 * s)) +
            (12 + 10 * s + 2 * s ^ 2) * (Real.exp (-3 * s) * Real.exp s) -
            (4 + 8 * s + 5 * s ^ 2 + s ^ 3) * Real.exp (-3 * s) := by
            rw [he1, he2, he3]
        _ = Real.exp (-3 * s) * ((2 * s - 8) * Real.exp (2 * s) +
            (12 + 10 * s + 2 * s ^ 2) * Real.exp s - (4 + 8 * s + 5 * s ^ 2 + s ^ 3)) := by
            ring
    linarith
  exact hstep1.trans hstep2

/-- Separating bound for k = 2: every positive root of Q_2(L) = 2 satisfies ρ_E(2, L) < 2.469087894. -/
private lemma upper_k2 {L : ℝ} (hL : 0 < L) (hQ : Q 2 L = 2) : rhoE 2 L < 2.469087894 := by
  have hu : 0 < u 2 L := u_pos 2 (by norm_num) hL
  have hAk : 0 < Ak 2 L := Ak_pos 2 (by norm_num) hL
  have hup : 0 < up 2 L := up_pos 2 (by norm_num) hL.le
  have hLu : 0 < L - u 2 L := sub_pos.mpr (u_lt_self 2 (by norm_num) hL)
  have hlog_neg : Real.log (u 2 L / 2) < 0 :=
    Real.log_neg (div_pos hu (by norm_num)) ((div_lt_one (by norm_num)).mpr (u_lt_k 2 (by norm_num) hL))
  have hibp := master_ibp_bound 2 (by norm_num) hL (3 / 4) (fun s hs => k2_integrand_bound hs.1)
  rw [hQ] at hibp
  unfold F u at hibp
  have hprod_neg : (L - (2 - Ak 2 L)) * Real.log ((2 - Ak 2 L) / 2) < 0 :=
    mul_neg_of_pos_of_neg (by simpa [u] using hLu) (by simpa [u] using hlog_neg)
  have hL_lt : L < 19 / 4 := by
    norm_num at hibp ⊢
    linarith
  have hmono := rhoE_strictMonoOn 2 (by norm_num) hL (by norm_num) hL_lt
  -- Certify exp(19/4) > 92 via 7 terms of the exponential Taylor series
  have hexp92 : (92 : ℝ) < Real.exp (19 / 4) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 19 / 4 by norm_num) 7
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h
    linarith
  have hAk_194 : Ak 2 (19 / 4) = (27 / 4 : ℝ) / Real.exp (19 / 4) := by
    unfold Ak
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [Real.exp_neg, div_eq_mul_inv]
    norm_num [Nat.factorial]
    ring
  have hAk_lt : Ak 2 (19 / 4) < 27 / 368 := by
    rw [hAk_194, div_lt_iff₀ (Real.exp_pos (19 / 4))]
    linarith
  have hu_gt : (709 / 368 : ℝ) < 2 - Ak 2 (19 / 4) := by linarith
  have hrho_194 : rhoE 2 (19 / 4) < 2.469087894 := by
    unfold rhoE
    simp only [Nat.cast_ofNat]
    have hden_pos : (0 : ℝ) < 2 - Ak 2 (19 / 4) := by linarith
    rw [div_lt_iff₀ hden_pos]
    norm_num
    linarith
  exact hmono.trans hrho_194

end UpperProof

/-- Complete proof of `Upper` for `CS-J-MECH-0012` (`Boundless.Problems.MD.RhoOneMonotonicity`). -/
theorem upper_true : Upper :=
  ⟨fun k hk _ hL hQ => upper_general k hk hL hQ, fun _ hL hQ => upper_k2 hL hQ⟩

theorem BR.solution : Boundless.Problems.MD.RhoOneMonotonicity.Upper := upper_true
