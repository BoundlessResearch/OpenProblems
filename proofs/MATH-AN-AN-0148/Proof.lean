import Boundless.Problems.Curated.ConvexSpaceabilityOfStrict1PLipschitzBiva
import Mathlib

namespace MATHANAN0148

/-- The convex piecewise-linear function `φ_s`. -/
noncomputable def phi (a s x : ℝ) : ℝ := max (s + (1 - a) * (x - 2 * s)) (a * x + 1 - 2 * a)

/-- `C_s(u,v) = min(u, v, φ_s(u+v))`. -/
noncomputable def Cf (a s u v : ℝ) : ℝ := min u (min v (phi a s (u + v)))

lemma Cf_le_u (a s u v : ℝ) : Cf a s u v ≤ u := min_le_left _ _
lemma Cf_le_v (a s u v : ℝ) : Cf a s u v ≤ v := le_trans (min_le_right _ _) (min_le_left _ _)
lemma Cf_le_phi (a s u v : ℝ) : Cf a s u v ≤ phi a s (u + v) :=
  le_trans (min_le_right _ _) (min_le_right _ _)
lemma Cf_cases (a s u v : ℝ) :
    Cf a s u v = u ∨ Cf a s u v = v ∨ Cf a s u v = phi a s (u + v) := by
  unfold Cf
  rcases min_choice u (min v (phi a s (u + v))) with h1 | h1
  · exact Or.inl h1
  · rw [h1]
    rcases min_choice v (phi a s (u + v)) with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
lemma phi_ge1 (a s x : ℝ) : s + (1 - a) * (x - 2 * s) ≤ phi a s x := le_max_left _ _
lemma phi_ge2 (a s x : ℝ) : a * x + 1 - 2 * a ≤ phi a s x := le_max_right _ _
lemma phi_cases (a s x : ℝ) :
    phi a s x = s + (1 - a) * (x - 2 * s) ∨ phi a s x = a * x + 1 - 2 * a := max_choice _ _

theorem Cf_two_inc (a s u1 u2 v1 v2 : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1)
    (hu : u1 ≤ u2) (hv : v1 ≤ v2) :
    0 ≤ Cf a s u2 v2 - Cf a s u2 v1 - Cf a s u1 v2 + Cf a s u1 v1 := by
  have hdu : 0 ≤ u2 - u1 := by linarith
  have hdv : 0 ≤ v2 - v1 := by linarith
  have h1 := mul_nonneg hdu (by linarith : (0:ℝ) ≤ 2 * a - 1)
  have h2 := mul_nonneg hdv (by linarith : (0:ℝ) ≤ 2 * a - 1)
  have h3 := mul_nonneg hdu (by linarith : (0:ℝ) ≤ 1 - a)
  have h4 := mul_nonneg hdv (by linarith : (0:ℝ) ≤ 1 - a)
  have h5 := mul_nonneg hdu (by linarith : (0:ℝ) ≤ a)
  have h6 := mul_nonneg hdv (by linarith : (0:ℝ) ≤ a)
  have a1 := Cf_le_u a s u2 v1
  have a2 := Cf_le_v a s u2 v1
  have a3 := Cf_le_phi a s u2 v1
  have b1 := Cf_le_u a s u1 v2
  have b2 := Cf_le_v a s u1 v2
  have b3 := Cf_le_phi a s u1 v2
  have c1 := Cf_le_u a s u2 v2
  have c2 := Cf_le_v a s u2 v2
  have c3 := Cf_le_phi a s u2 v2
  have d1 := Cf_le_u a s u1 v1
  have d2 := Cf_le_v a s u1 v1
  have d3 := Cf_le_phi a s u1 v1
  have p11 := phi_ge1 a s (u1 + v1)
  have p12 := phi_ge2 a s (u1 + v1)
  have p21 := phi_ge1 a s (u2 + v2)
  have p22 := phi_ge2 a s (u2 + v2)
  have q1 : u2 * a - u1 * a ≤ u2 - u1 := by nlinarith
  have q2 : v2 * a - v1 * a ≤ v2 - v1 := by nlinarith
  rcases Cf_cases a s u2 v2 with e22 | e22 | e22 <;>
  rcases Cf_cases a s u1 v1 with e11 | e11 | e11 <;>
  rcases phi_cases a s (u2 + v1) with f21 | f21 <;>
  rcases phi_cases a s (u1 + v2) with f12 | f12 <;>
  · rw [e22, e11]
    linarith




lemma phi_nonneg (a s x : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ phi a s x := by
  have := le_max_left (s + (1 - a) * (x - 2 * s)) (a * x + 1 - 2 * a)
  unfold phi
  nlinarith [mul_nonneg hs (by linarith : (0:ℝ) ≤ 2 * a - 1),
    mul_nonneg hx (by linarith : (0:ℝ) ≤ 1 - a)]

lemma Cf_zero_left (a s v : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    Cf a s 0 v = 0 := by
  have h := phi_nonneg a s (0 + v) ha ha1 hs (by linarith)
  unfold Cf
  exact min_eq_left (le_min hv h)

lemma Cf_zero_right (a s u : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Cf a s u 0 = 0 := by
  have h := phi_nonneg a s (u + 0) ha ha1 hs (by linarith)
  unfold Cf
  rw [min_eq_left h, min_eq_right hu]

lemma phi_ge_of_one (a s u : ℝ) (ha1 : a ≤ 1) (hu : u ≤ 1) : u ≤ phi a s (u + 1) := by
  have := le_max_right (s + (1 - a) * (u + 1 - 2 * s)) (a * (u + 1) + 1 - 2 * a)
  unfold phi
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 - u)]

lemma Cf_one_right (a s u : ℝ) (ha1 : a ≤ 1) (hu : u ≤ 1) : Cf a s u 1 = u := by
  have h := phi_ge_of_one a s u ha1 hu
  unfold Cf
  exact min_eq_left (le_min hu h)

lemma Cf_one_left (a s v : ℝ) (ha1 : a ≤ 1) (hv : v ≤ 1) : Cf a s 1 v = v := by
  have h := phi_ge_of_one a s v ha1 hv
  rw [add_comm] at h
  unfold Cf
  rw [min_eq_left h, min_eq_right hv]

lemma Cf_pin (a s : ℝ) (ha : 1 / 2 ≤ a) (hs : s ≤ 1 / 2) :
    Cf a s (3 / 4) (3 / 4) = 1 - a / 2 := by
  have hphi : phi a s (3 / 4 + 3 / 4) = 1 - a / 2 := by
    unfold phi
    rw [max_eq_right]
    · ring
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - s) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
  unfold Cf
  rw [hphi, min_eq_right (by linarith : 1 - a / 2 ≤ (3:ℝ) / 4),
    min_eq_right (by linarith : 1 - a / 2 ≤ (3:ℝ) / 4)]

lemma Cf_diag (a s t : ℝ) (ha : 1 / 2 ≤ a) (hs : 0 ≤ s) (ht : t ≤ 1 / 2) :
    Cf a s t t = t - (2 * a - 1) * max (t - s) 0 := by
  unfold Cf
  rcases le_total t s with h | h
  · rw [max_eq_right (by linarith : t - s ≤ 0)]
    have : t ≤ phi a s (t + t) := by
      have := le_max_left (s + (1 - a) * (t + t - 2 * s)) (a * (t + t) + 1 - 2 * a)
      unfold phi
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s - t) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
    rw [min_eq_left this, min_self]; ring
  · rw [max_eq_left (by linarith : 0 ≤ t - s)]
    have hp : phi a s (t + t) = s + (1 - a) * (t + t - 2 * s) := by
      unfold phi
      apply max_eq_left
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + s - 2 * t) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
    have hle : s + (1 - a) * (t + t - 2 * s) ≤ t := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - s) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
    rw [hp, min_eq_right hle, min_eq_right hle]; ring




theorem powmean (p x y : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2:ℝ) ^ (1 / p) / 2 * (x + y) ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hm : 0 ≤ (x + y) / 2 := by linarith
  have hA : 0 ≤ x ^ p + y ^ p := by positivity
  have h1 : ((x + y) / 2) ^ p ≤ (x ^ p + y ^ p) / 2 := by
    have := (convexOn_rpow hp).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : (1 / 2 * x + 1 / 2 * y) = (x + y) / 2 := by ring
    rw [e] at this
    linarith
  have h2 : (x + y) / 2 ≤ ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
    calc (x + y) / 2 = (((x + y) / 2) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hm, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hm _) h1 (by positivity)
  rw [Real.div_rpow hA (by norm_num)] at h2
  have h2p : 0 < (2:ℝ) ^ (1 / p) := by positivity
  rw [le_div_iff₀ h2p] at h2
  nlinarith

theorem le_pnorm (p x y : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ (x ^ p + y ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  calc x = (x ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx _)
        (le_add_of_nonneg_right (Real.rpow_nonneg hy _)) (by positivity)

theorem Cf_lip (a s u1 v1 u2 v2 M : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1)
    (hMu : |u1 - u2| ≤ M) (hMv : |v1 - v2| ≤ M) (hMa : a * (|u1 - u2| + |v1 - v2|) ≤ M) :
    |Cf a s u1 v1 - Cf a s u2 v2| ≤ M := by
  unfold Cf phi
  have hsum : |(u1 + v1) - (u2 + v2)| ≤ |u1 - u2| + |v1 - v2| := by
    have : (u1 + v1) - (u2 + v2) = (u1 - u2) + (v1 - v2) := by ring
    rw [this]; exact abs_add_le _ _
  have hL1 : |(s + (1 - a) * (u1 + v1 - 2 * s)) - (s + (1 - a) * (u2 + v2 - 2 * s))| ≤ M := by
    have : (s + (1 - a) * (u1 + v1 - 2 * s)) - (s + (1 - a) * (u2 + v2 - 2 * s))
        = (1 - a) * ((u1 + v1) - (u2 + v2)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a)]
    have h0 : 0 ≤ |u1 - u2| + |v1 - v2| := by positivity
    nlinarith [abs_nonneg ((u1 + v1) - (u2 + v2))]
  have hL2 : |(a * (u1 + v1) + 1 - 2 * a) - (a * (u2 + v2) + 1 - 2 * a)| ≤ M := by
    have : (a * (u1 + v1) + 1 - 2 * a) - (a * (u2 + v2) + 1 - 2 * a)
        = a * ((u1 + v1) - (u2 + v2)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ a)]
    nlinarith [abs_nonneg ((u1 + v1) - (u2 + v2))]
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le hMu ?_)
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le hMv ?_)
  exact le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le hL1 hL2)

theorem strict_gap (p p' : ℝ) (hp : 1 ≤ p) (hpp : p < p') :
    (|(3/4:ℝ) - 1| ^ p' + |(3/4:ℝ) - 1| ^ p') ^ (1 / p') < (2:ℝ) ^ (1 / p) / 2 / 2 := by
  have hp' : 0 < p' := by linarith
  have e : |(3/4:ℝ) - 1| = 1 / 4 := by norm_num [abs_of_neg]
  rw [e]
  have e2 : ((1/4:ℝ) ^ p' + (1/4:ℝ) ^ p') ^ (1 / p') = (2:ℝ) ^ (1 / p') * (1 / 4) := by
    rw [← two_mul, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp'.ne', Real.rpow_one]
  rw [e2]
  have : (2:ℝ) ^ (1 / p') < (2:ℝ) ^ (1 / p) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt (by linarith) hpp)
  linarith

theorem a_bounds (p : ℝ) (hp : 1 ≤ p) :
    1 / 2 < (2:ℝ) ^ (1 / p) / 2 ∧ (2:ℝ) ^ (1 / p) / 2 ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 < (2:ℝ) ^ (1 / p) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h2 : (2:ℝ) ^ (1 / p) ≤ 2 ^ (1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp0]; exact hp)
  rw [Real.rpow_one] at h2
  constructor <;> linarith


theorem ramp_LI (c : ℕ → ℝ) (S : Finset ℕ) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      ∑ k ∈ S, c k * max (t - 1 / ((k : ℝ) + 3)) 0 = 0) → ∀ k ∈ S, c k = 0 := by
  induction S using Finset.induction_on_max with
  | empty => intro _ k hk; simp at hk
  | insert m S hlt ih =>
    intro h
    have hmS : m ∉ S := fun hm => lt_irrefl m (hlt m hm)
    have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    set t : ℝ := 2 / (2 * (m:ℝ) + 5) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hzero : ∀ k ∈ S, max (t - 1 / ((k : ℝ) + 3)) 0 = 0 := by
      intro k hk
      have hkm : (k:ℝ) + 1 ≤ m := by exact_mod_cast hlt k hk
      apply max_eq_right
      have : t ≤ 1 / ((k:ℝ) + 3) := by
        rw [ht, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hpos : 0 < t - 1 / ((m:ℝ) + 3) := by
      rw [ht, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hS0 : ∑ k ∈ S, c k * max (t - 1 / ((k : ℝ) + 3)) 0 = 0 :=
      Finset.sum_eq_zero (fun k hk => by rw [hzero k hk, mul_zero])
    have hcm : c m = 0 := by
      have := h t ht0 ht1
      rw [Finset.sum_insert hmS, hS0, add_zero, max_eq_left hpos.le] at this
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' hpos.ne'
    have ih' := ih (fun t' h0 h1 => by
      have := h t' h0 h1
      rwa [Finset.sum_insert hmS, hcm, zero_mul, zero_add] at this)
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hcm
    · exact ih' k hk

open DriveCurated.Batch248.FM693

noncomputable def aP (p : ℝ) : ℝ := (2:ℝ) ^ (1 / p) / 2

noncomputable def copS (a s : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) :
    BivariateCopula where
  toFun u v := Cf a s u.1 v.1
  grounded_left v := Cf_zero_left a s v.1 ha ha1 hs v.2.1
  grounded_right u := Cf_zero_right a s u.1 ha ha1 hs u.2.1
  marginal_right u := Cf_one_right a s u.1 ha1 u.2.2
  marginal_left v := Cf_one_left a s v.1 ha1 v.2.2
  two_increasing u₁ u₂ v₁ v₂ hu hv := Cf_two_inc a s u₁.1 u₂.1 v₁.1 v₂.1 ha ha1 hu hv

theorem copS_lip (p s : ℝ) (hp : 1 ≤ p) (hs : 0 ≤ s) :
    IsOnePLipschitz p (copS (aP p) s (a_bounds p hp).1.le (a_bounds p hp).2 hs) := by
  intro u₁ u₂ v₁ v₂
  have hx := abs_nonneg (u₁.1 - u₂.1)
  have hy := abs_nonneg (v₁.1 - v₂.1)
  have h1 := le_pnorm p _ _ hp hx hy
  have h2 := le_pnorm p _ _ hp hy hx
  rw [add_comm] at h2
  have h3 := powmean p _ _ hp hx hy
  exact Cf_lip (aP p) s u₁.1 v₁.1 u₂.1 v₂.1 _ (a_bounds p hp).1.le (a_bounds p hp).2 h1 h2 h3

noncomputable def q34 : Set.Icc (0:ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
noncomputable def q1 : Set.Icc (0:ℝ) 1 := ⟨1, by norm_num, by norm_num⟩

def Kset (p : ℝ) : Set BivariateCopula :=
  { F | IsOnePLipschitz p F ∧ F.toFun q34 q34 = 1 - aP p / 2 }

theorem K_sub (p : ℝ) (hp : 1 ≤ p) : Kset p ⊆ StrictOnePLipschitzCopulas p := by
  intro F ⟨hF, hv⟩
  refine ⟨hF, fun p' hpp hF' => ?_⟩
  have h := hF' q34 q1 q34 q1
  have h11 : F.toFun q1 q1 = 1 := F.marginal_left q1
  rw [hv, h11] at h
  have hg : (|(3/4:ℝ) - 1| ^ p' + |(3/4:ℝ) - 1| ^ p') ^ (1 / p') < aP p / 2 :=
    strict_gap p p' hp hpp
  have hb : 1 / 2 < aP p ∧ aP p ≤ 1 := a_bounds p hp
  simp only [q34, q1] at h
  have : |1 - aP p / 2 - 1| = aP p / 2 := by
    rw [show 1 - aP p / 2 - 1 = -(aP p / 2) by ring, abs_neg,
      abs_of_pos (by linarith [hb.1])]
  rw [this] at h
  linarith

theorem K_convex (p : ℝ) : IsConvexInCopulas (Kset p) := by
  intro F ⟨hF, hFv⟩ G ⟨hG, hGv⟩ t ht0 ht1
  refine ⟨fun u₁ u₂ v₁ v₂ => ?_, ?_⟩
  · show |((1 - t) * F.toFun u₁ v₁ + t * G.toFun u₁ v₁) -
        ((1 - t) * F.toFun u₂ v₂ + t * G.toFun u₂ v₂)| ≤ _
    have e : ((1 - t) * F.toFun u₁ v₁ + t * G.toFun u₁ v₁) -
        ((1 - t) * F.toFun u₂ v₂ + t * G.toFun u₂ v₂) =
        (1 - t) * (F.toFun u₁ v₁ - F.toFun u₂ v₂) + t * (G.toFun u₁ v₁ - G.toFun u₂ v₂) := by ring
    rw [e]
    have h1 := hF u₁ u₂ v₁ v₂
    have h2 := hG u₁ u₂ v₁ v₂
    calc _ ≤ |(1 - t) * (F.toFun u₁ v₁ - F.toFun u₂ v₂)| + |t * (G.toFun u₁ v₁ - G.toFun u₂ v₂)| :=
          abs_add_le _ _
      _ = (1 - t) * |F.toFun u₁ v₁ - F.toFun u₂ v₂| + t * |G.toFun u₁ v₁ - G.toFun u₂ v₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t), abs_of_nonneg ht0]
      _ ≤ (1 - t) * _ + t * _ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 ht0)
      _ = _ := by ring
  · show (1 - t) * F.toFun q34 q34 + t * G.toFun q34 q34 = _
    rw [hFv, hGv]; ring

theorem K_closed (p : ℝ) : IsUniformlyClosedInCopulas (Kset p) := by
  intro G hG
  refine ⟨fun u₁ u₂ v₁ v₂ => ?_, ?_⟩
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨F, ⟨hF, _⟩, hFG⟩ := hG (ε / 2) (by linarith)
    have h1 := hFG u₁ v₁
    have h2 := hFG u₂ v₂
    have h3 := hF u₁ u₂ v₁ v₂
    have tri : |G.toFun u₁ v₁ - G.toFun u₂ v₂| ≤ |F.toFun u₁ v₁ - G.toFun u₁ v₁| +
        |F.toFun u₁ v₁ - F.toFun u₂ v₂| + |F.toFun u₂ v₂ - G.toFun u₂ v₂| := by
      have e : G.toFun u₁ v₁ - G.toFun u₂ v₂ = -(F.toFun u₁ v₁ - G.toFun u₁ v₁) +
          (F.toFun u₁ v₁ - F.toFun u₂ v₂) + (F.toFun u₂ v₂ - G.toFun u₂ v₂) := by ring
      rw [e]
      calc _ ≤ |-(F.toFun u₁ v₁ - G.toFun u₁ v₁) + (F.toFun u₁ v₁ - F.toFun u₂ v₂)| +
            |F.toFun u₂ v₂ - G.toFun u₂ v₂| := abs_add_le _ _
        _ ≤ _ := by
          have := abs_add_le (-(F.toFun u₁ v₁ - G.toFun u₁ v₁)) (F.toFun u₁ v₁ - F.toFun u₂ v₂)
          rw [abs_neg] at this
          linarith
    linarith
  · by_contra hne
    have hpos : 0 < |G.toFun q34 q34 - (1 - aP p / 2)| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨F, ⟨_, hFv⟩, hFG⟩ := hG _ hpos
    have := hFG q34 q34
    rw [hFv, abs_sub_comm] at this
    exact lt_irrefl _ this

theorem BR_solution_aux : StrictOnePLipschitzCopulasConvexSpaceable := by
  intro p hp
  have ha : 1 / 2 < aP p ∧ aP p ≤ 1 := a_bounds p hp
  refine ⟨Kset p, K_sub p hp, K_convex p, K_closed p, ?_⟩
  have hs : ∀ n : ℕ, (0:ℝ) ≤ 1 / ((n:ℝ) + 3) := fun n => by positivity
  refine ⟨fun n => copS (aP p) (1 / ((n:ℝ) + 3)) ha.1.le ha.2 (hs n), fun n => ?_, ?_⟩
  · refine ⟨copS_lip p _ hp (hs n), ?_⟩
    show Cf (aP p) (1 / ((n:ℝ) + 3)) (3 / 4) (3 / 4) = 1 - aP p / 2
    apply Cf_pin _ _ ha.1.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  · intro S c hc
    apply ramp_LI c S
    intro t ht0 ht1
    have htI : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht0, by linarith⟩
    have hd := hc ⟨t, htI⟩ ⟨t, htI⟩
    have hm := hc q1 ⟨t, htI⟩
    simp only [copS] at hd hm
    have hm' : ∑ k ∈ S, c k * t = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hm
      intro k _
      rw [show (q1 : Set.Icc (0:ℝ) 1).1 = 1 from rfl, Cf_one_left _ _ _ ha.2 (ht1.trans (by norm_num))]
    have hd' : ∑ k ∈ S, c k * (t - (2 * aP p - 1) * max (t - 1 / ((k:ℝ) + 3)) 0) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hd
      intro k _
      rw [Cf_diag _ _ _ ha.1.le (hs k) ht1]
    have e : ∑ k ∈ S, c k * (t - (2 * aP p - 1) * max (t - 1 / ((k:ℝ) + 3)) 0) =
        ∑ k ∈ S, c k * t - (2 * aP p - 1) * ∑ k ∈ S, c k * max (t - 1 / ((k:ℝ) + 3)) 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [e, hm', zero_sub, neg_eq_zero] at hd'
    rcases mul_eq_zero.1 hd' with h | h
    · linarith [ha.1]
    · exact h

end MATHANAN0148

theorem BR.solution : DriveCurated.Batch248.FM693.StrictOnePLipschitzCopulasConvexSpaceable :=
  MATHANAN0148.BR_solution_aux
