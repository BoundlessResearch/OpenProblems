import Boundless.Problems.Curated.ShorelineSearchThreeRobots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Boundless.Problems.Curated.ShorelineSearchThreeRobots


/-- A 1-Lipschitz path from the origin touching the lines `<x,u1> = 1` and `<x,u2> = 1` with
`<u1,u2> = -a`, `a ≥ 0`, needs time at least `1 + 2a`. -/
theorem two_lines_lb (g : ℝ → Plane) (hg : LipschitzWith 1 g) (h0 : g 0 = 0)
    (u1 u2 : Plane) (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (a : ℝ) (ha : 0 ≤ a)
    (hin : inner ℝ u1 u2 = -a) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : 1 ≤ inner ℝ (g s) u1) (hq : 1 ≤ inner ℝ (g t) u2) : 1 + 2 * a ≤ t := by
  set v : Plane := u2 + (2 * a) • u1 with hv
  have hvn : ‖v‖ ^ 2 = 1 := by
    rw [hv, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu1, hu2, real_inner_comm u1 u2, hin, RCLike.conj_to_real]
    ring
  have hvle : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
  have d1 : ‖g s‖ ≤ s := by
    have := hg.dist_le_mul s 0
    simp [h0, abs_of_nonneg hs] at this
    simpa using this
  have d2 : ‖g t - g s‖ ≤ t - s := by
    have := hg.dist_le_mul t s
    simp [dist_eq_norm, abs_of_nonneg (sub_nonneg.2 hst)] at this
    simpa using this
  have c1 : inner ℝ (g s) v ≤ ‖g s‖ := by
    calc inner ℝ (g s) v ≤ ‖g s‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖g s‖ * 1 := by gcongr
      _ = ‖g s‖ := mul_one _
  have c2 : inner ℝ (g t - g s) u2 ≤ ‖g t - g s‖ := by
    calc inner ℝ (g t - g s) u2 ≤ ‖g t - g s‖ * ‖u2‖ := real_inner_le_norm _ _
      _ = ‖g t - g s‖ := by rw [hu2, mul_one]
  have e1 : inner ℝ (g s) v = inner ℝ (g s) u2 + 2 * a * inner ℝ (g s) u1 := by
    rw [hv, inner_add_right, inner_smul_right]
  have e2 : inner ℝ (g t - g s) u2 = inner ℝ (g t) u2 - inner ℝ (g s) u2 := inner_sub_left _ _ _
  nlinarith

theorem fin3_aux : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d ≠ b → d ≠ c → d = a := by
  intro a b c d h1 h2 h3 h4 h5
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-- A 3-colouring of `ℕ` in which any two of three consecutive values differ is 3-periodic,
so it cannot have period `3m+1`. -/
theorem comb_contra (f : ℕ → Fin 3) (h1 : ∀ j, f j ≠ f (j + 1)) (h2 : ∀ j, f j ≠ f (j + 2))
    (m : ℕ) (hper : ∀ j, f (j + (3 * m + 1)) = f j) : False := by
  have h3 : ∀ j, f (j + 3) = f j := fun j =>
    fin3_aux (f j) (f (j + 1)) (f (j + 2)) (f (j + 3)) (h1 j) (h2 j) (h1 (j + 1))
      (by have := h2 (j + 1); exact fun h => this (h.symm)) (by have := h1 (j + 2); exact fun h => this (h.symm))
  have hk : ∀ k, f (3 * k) = f 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [show 3 * (k + 1) = 3 * k + 3 by ring, h3, ih]
  have := hper 2
  rw [show 2 + (3 * m + 1) = 3 * (m + 1) by ring, hk] at this
  exact h2 0 this


/-- With `ρ = 2πm/(3m+1)` and `m` large, `cos ρ` and `cos 2ρ` are below `(1-c)/2`. -/
theorem trig_bounds (c : ℝ) (hc : c < 2) : ∃ m : ℕ,
    cos (2 * π * m / (3 * m + 1)) < (1 - c) / 2 ∧
    cos (2 * (2 * π * m / (3 * m + 1))) < (1 - c) / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / (2 - c))
  have hc' : 0 < 2 - c := by linarith
  have hN : (0 : ℝ) < 3 * m + 1 := by positivity
  set x := 2 * π * m / (3 * m + 1) with hx
  set e := 2 * π / (3 * (3 * m + 1)) with he
  have he0 : 0 < e := by positivity
  have hxe : x - π = -(π / 3) - e := by
    rw [hx, he]; field_simp; ring
  have h2xe : 2 * x - π = π / 3 - 2 * e := by
    rw [hx, he]; field_simp; ring
  -- `e` is small
  have hpi := pi_le_four
  have hm8 : 8 < (2 - c) * m := by
    have := (div_lt_iff₀ hc').1 hm; linarith
  have hesmall : 4 * e < 2 - c := by
    rw [he, show 4 * (2 * π / (3 * (3 * (m : ℝ) + 1))) = 8 * π / (3 * (3 * m + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have k1 : cos x = -cos (x - π) := by rw [cos_sub_pi]; ring
  have k2 : cos (2 * x) = -cos (2 * x - π) := by rw [cos_sub_pi]; ring
  have a1 := abs_cos_sub_cos_le (x - π) (-(π / 3))
  have a2 := abs_cos_sub_cos_le (2 * x - π) (π / 3)
  rw [cos_neg, cos_pi_div_three] at a1
  rw [cos_pi_div_three] at a2
  rw [hxe] at a1
  rw [h2xe] at a2
  have b1 : |-(π / 3) - e - -(π / 3)| = e := by rw [show -(π / 3) - e - -(π / 3) = -e by ring, abs_neg, abs_of_pos he0]
  have b2 : |π / 3 - 2 * e - π / 3| = 2 * e := by rw [show π / 3 - 2 * e - π / 3 = -(2 * e) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [b1] at a1
  rw [b2] at a2
  refine ⟨m, ?_, ?_⟩
  · rw [k1, hxe]; have := (abs_le.1 a1).1; linarith
  · rw [k2, h2xe]; have := (abs_le.1 a2).1; linarith


/-- Unit vector at angle `θ`. -/
noncomputable def dirv (θ : ℝ) : Plane := !₂[cos θ, sin θ]

theorem dirv_inner (a b : ℝ) : inner ℝ (dirv a) (dirv b) = cos (b - a) := by
  simp only [dirv, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, cos_sub]

theorem dirv_norm (a : ℝ) : ‖dirv a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [dirv, Fin.sum_univ_two]

/-- Two directions whose inner product is below `(1-c)/2 ≤ 0` cannot both be found by the same
robot by time `c` at distance `1`. -/
theorem conflict (g : ℝ → Plane) (hg : LipschitzWith 1 g) (h0 : g 0 = 0) (c : ℝ) (hc1 : 1 ≤ c)
    (u1 u2 : Plane) (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hin : inner ℝ u1 u2 < (1 - c) / 2)
    (s t : ℝ) (hs : 0 ≤ s) (hsc : s ≤ c) (ht : 0 ≤ t) (htc : t ≤ c)
    (hp : 1 ≤ inner ℝ (g s) u1) (hq : 1 ≤ inner ℝ (g t) u2) : False := by
  have ha : 0 ≤ -inner ℝ u1 u2 := by linarith
  rcases le_total s t with hst | hts
  · have := two_lines_lb g hg h0 u1 u2 hu1 hu2 _ ha (by ring) s t hs hst hp hq
    linarith
  · have ha' : 0 ≤ -inner ℝ u2 u1 := by rw [real_inner_comm]; exact ha
    have := two_lines_lb g hg h0 u2 u1 hu2 hu1 _ ha' (by ring) t s ht hts hq hp
    rw [real_inner_comm] at this
    linarith

theorem BR.solution : Goal := by
  intro γ hγ c hc
  by_contra hcon0
  have hcon : ∀ u : Plane, ‖u‖ = 1 → ∀ d : ℝ, 0 < d → Found γ u d (c * d) := by
    intro u hu d hd
    by_contra hn
    exact hcon0 ⟨u, hu, d, hd, hn⟩
  set c' := max c 1 with hc'
  have hc'2 : c' < 2 := max_lt hc (by norm_num)
  have hc'1 : 1 ≤ c' := le_max_right _ _
  obtain ⟨m, h1, h2⟩ := trig_bounds c' hc'2
  set x := 2 * π * m / (3 * m + 1) with hx
  let w : ℕ → Plane := fun j => dirv (j * x)
  have hw : ∀ j, ‖w j‖ = 1 := fun j => dirv_norm _
  have hF : ∀ u : Plane, ‖u‖ = 1 → Found γ u 1 c' := by
    intro u hu
    obtain ⟨i, t, ht0, htc, hti⟩ := hcon u hu 1 one_pos
    exact ⟨i, t, ht0, by rw [mul_one] at htc; exact htc.trans (le_max_left _ _), hti⟩
  classical
  let r : Plane → Fin 3 := fun u => if h : Found γ u 1 c' then h.choose else 0
  have hr : ∀ u : Plane, ‖u‖ = 1 → ∃ t, 0 ≤ t ∧ t ≤ c' ∧ 1 ≤ inner ℝ (γ (r u) t) u := by
    intro u hu
    have h := hF u hu
    simp only [r, h, ↓reduceDIte]
    exact h.choose_spec
  let f : ℕ → Fin 3 := fun j => r (w j)
  have key : ∀ j k, inner ℝ (w j) (w k) < (1 - c') / 2 → f j ≠ f k := by
    intro j k hin hjk
    obtain ⟨s, hs0, hsc, hs⟩ := hr (w j) (hw j)
    obtain ⟨t, ht0, htc, ht⟩ := hr (w k) (hw k)
    have hk' : f k = f j := hjk.symm
    simp only [f] at hk'
    rw [hk'] at ht
    exact conflict (γ (r (w j))) (hγ _).1 (hγ _).2 c' hc'1 (w j) (w k) (hw j) (hw k) hin
      s t hs0 hsc ht0 htc hs ht
  refine comb_contra f (fun j => key j (j + 1) ?_) (fun j => key j (j + 2) ?_) m ?_
  · simp only [w, dirv_inner]
    convert h1 using 2
    push_cast; ring
  · simp only [w, dirv_inner]
    convert h2 using 2
    push_cast; ring
  · intro j
    have : w (j + (3 * m + 1)) = w j := by
      simp only [w]
      have e : ((j + (3 * m + 1) : ℕ) : ℝ) * x = (j : ℝ) * x + (m : ℕ) * (2 * π) := by
        rw [hx]; push_cast; field_simp
      rw [e, dirv, dirv, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    simp only [f, this]
