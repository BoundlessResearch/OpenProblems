import Boundless.Problems.ReserveLean.W46AiFlowCentre

namespace FC
open Reserve.EmergingAI.FlowCentre Filter Topology Set

variable {d n : Nat}

noncomputable def phi (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) (l : Fin n) : ℝ :=
  (t / (1 - t)) * ∑ j, y j * (a l j - a k j) - (t / (1 - t)) ^ 2 * (∑ j, (a l j - a k j) ^ 2) / 2

noncomputable def G (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) : Vec d := fun j =>
  (∑ l, Real.exp (phi a k t y l) * (a l j - a k j)) / (∑ l, Real.exp (phi a k t y l)) / (1 - t) ^ 2

def P (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) : Vec d := fun j => t * a k j + (1 - t) * y j

noncomputable def Y (γ : ℝ → Vec d → Vec d) (a : Fin n → Vec d) (k : Fin n) (x : Vec d) (t : ℝ) :
    Vec d := fun j => (γ t x j - t * a k j) / (1 - t)

lemma weight_P (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (ht : t < 1) (y : Vec d) (l : Fin n) :
    weight a t (P a k t y) l = Real.exp (phi a k t y l) / ∑ m, Real.exp (phi a k t y m) := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have e1 : ∀ m, -squaredDistance (P a k t y) (fun j => t * a m j) / (2 * (1 - t) ^ 2)
      = ∑ j, -((t * a k j + (1 - t) * y j - t * a m j) ^ 2 / (2 * (1 - t) ^ 2)) := by
    intro m; simp only [squaredDistance, P]; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  have e2 : ∀ m, phi a k t y m = ∑ j, ((t / (1 - t)) * (y j * (a m j - a k j))
      - (t / (1 - t)) ^ 2 * (a m j - a k j) ^ 2 / 2) := by
    intro m; simp only [phi]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have key : ∀ m, -squaredDistance (P a k t y) (fun j => t * a m j) / (2 * (1 - t) ^ 2)
      = phi a k t y m + -squaredDistance (P a k t y) (fun j => t * a k j) / (2 * (1 - t) ^ 2) := by
    intro m
    rw [e1, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  have hden : ∑ m, Real.exp (-squaredDistance (P a k t y) (fun j => t * a m j) / (2 * (1 - t) ^ 2))
      = (∑ m, Real.exp (phi a k t y m)) *
        Real.exp (-squaredDistance (P a k t y) (fun j => t * a k j) / (2 * (1 - t) ^ 2)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by rw [key m, Real.exp_add]
  unfold weight
  rw [hden, key l, Real.exp_add, mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos _))]

lemma sum_weight (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (x : Vec d) : ∑ l, weight a t x l = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩))

lemma G_eq (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (ht : t < 1) (y : Vec d) (j : Fin d) :
    G a k t y j = (∑ l, weight a t (P a k t y) l * (a l j - a k j)) / (1 - t) ^ 2 := by
  simp only [G, weight_P a k t ht]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma gamma_eq_P (γ : ℝ → Vec d → Vec d) (a : Fin n → Vec d) (k : Fin n) (x : Vec d) (t : ℝ)
    (ht : t < 1) : γ t x = P a k t (Y γ a k x t) := by
  have h1 : (1 - t) ≠ 0 := by linarith
  funext j; simp only [P, Y]; field_simp; ring

lemma hasDeriv_Y (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (x : Vec d) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Y γ a k x) (G a k t (Y γ a k x t)) t := by
  have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
  rw [hasDerivAt_pi]; intro j
  have hγ := hf.2.2.1 x t ht j
  have := (hγ.sub ((hasDerivAt_id t).mul_const (a k j))).div
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) (by simpa using h1)
  convert this using 1
  · funext s; simp only [Y, Pi.div_apply, Pi.sub_apply, id]
  rw [G_eq a k t ht.2, ← gamma_eq_P γ a k x t ht.2]
  simp only [velocity, id, Pi.sub_apply]
  have hs1 : ∑ l, weight a t (γ t x) l * (a l j - a k j)
      = (∑ l, weight a t (γ t x) l * a l j) - a k j := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight a k, one_mul]
  have hs2 : ∑ l, weight a t (γ t x) l * (a l j - γ t x j)
      = (∑ l, weight a t (γ t x) l * a l j) - γ t x j := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight a k, one_mul]
  rw [hs1, hs2]
  field_simp
  ring


lemma softmax_mvt (φ α v : Fin n → ℝ) (k : Fin n) (hvk : v k = 0) (A V e : ℝ)
    (hA : ∀ l, |α l| ≤ A) (hV : ∀ l, |v l| ≤ V) (he0 : 0 ≤ e)
    (he : ∀ c ∈ Icc (0:ℝ) 1, ∀ l, l ≠ k →
      Real.exp (φ l + c * α l) / ∑ m, Real.exp (φ m + c * α m) ≤ e) :
    |(∑ l, Real.exp (φ l + α l) * v l) / (∑ l, Real.exp (φ l + α l))
      - (∑ l, Real.exp (φ l) * v l) / (∑ l, Real.exp (φ l))| ≤ 2 * A * V * (n * e) := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA k)
  have hV0 : 0 ≤ V := le_trans (abs_nonneg _) (hV k)
  set E : Fin n → ℝ → ℝ := fun l c => Real.exp (φ l + c * α l) with hEdef
  have hE : ∀ l c, HasDerivAt (E l) (E l c * (1 * α l)) c := fun l c =>
    (((hasDerivAt_id c).mul_const (α l)).const_add (φ l)).exp
  have hEpos : ∀ l c, 0 < E l c := fun l c => Real.exp_pos _
  set N : ℝ → ℝ := fun c => ∑ l, E l c * v l with hN
  set Z : ℝ → ℝ := fun c => ∑ l, E l c with hZ
  set N' : ℝ → ℝ := fun c => ∑ l, E l c * (1 * α l) * v l with hN'
  set Z' : ℝ → ℝ := fun c => ∑ l, E l c * (1 * α l) with hZ'
  have hNd : ∀ c, HasDerivAt N (N' c) c := fun c => by
    have := HasDerivAt.sum (u := Finset.univ) (fun l _ => (hE l c).mul_const (v l))
    convert this using 1; funext x; simp [hN]
  have hZd : ∀ c, HasDerivAt Z (Z' c) c := fun c => by
    have := HasDerivAt.sum (u := Finset.univ) (fun l _ => hE l c)
    convert this using 1; funext x; simp [hZ]
  have hZpos : ∀ c, 0 < Z c := fun c => Finset.sum_pos (fun l _ => hEpos l c) ⟨k, Finset.mem_univ k⟩
  have hFd : ∀ c, HasDerivAt (fun c => N c / Z c) ((N' c * Z c - N c * Z' c) / (Z c) ^ 2) c :=
    fun c => (hNd c).div (hZd c) (ne_of_gt (hZpos c))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun c => N c / Z c)
    (fun c => (N' c * Z c - N c * Z' c) / (Z c) ^ 2) zero_lt_one
    (fun x _ => (hFd x).continuousAt.continuousWithinAt) (fun x _ => hFd x)
  have h1 : (fun c => N c / Z c) 1 = (∑ l, Real.exp (φ l + α l) * v l) / (∑ l, Real.exp (φ l + α l)) := by
    simp [hN, hZ, hEdef]
  have h0 : (fun c => N c / Z c) 0 = (∑ l, Real.exp (φ l) * v l) / (∑ l, Real.exp (φ l)) := by
    simp [hN, hZ, hEdef]
  rw [← h1, ← h0, show (1:ℝ) - 0 = 1 by norm_num, div_one] at *
  rw [← hcs]
  -- the derivative identity
  have hid : N' c * Z c - N c * Z' c = ∑ l, E l c * v l * (α l * Z c - Z' c) := by
    simp only [hN', hN, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hterm : ∀ l, |α l * Z c - Z' c| ≤ 2 * A * Z c := by
    intro l
    have : α l * Z c - Z' c = ∑ m, E m c * (α l - α m) := by
      simp only [hZ, hZ', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [this, hZ, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_of_pos (hEpos m c)]
    have : |α l - α m| ≤ 2 * A := by
      have := abs_sub (α l) (α m); linarith [hA l, hA m]
    nlinarith [hEpos m c]
  have hZc := hZpos c
  rw [hid, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ l, |E l c * v l * (α l * Z c - Z' c) / Z c ^ 2| ≤ 2 * A * V * e := by
    intro l
    by_cases hl : l = k
    · subst hl; rw [hvk]; simp; positivity
    have hel : E l c / Z c ≤ e := he c (Ioo_subset_Icc_self hc) l hl
    have hrw : E l c * v l * (α l * Z c - Z' c) / Z c ^ 2
        = (E l c / Z c) * v l * ((α l * Z c - Z' c) / Z c) := by
      field_simp
    rw [hrw, abs_mul, abs_mul, abs_of_pos (div_pos (hEpos l c) hZc), abs_div, abs_of_pos hZc]
    have h3 : |α l * Z c - Z' c| / Z c ≤ 2 * A := by
      rw [div_le_iff₀ hZc]; exact hterm l
    have h4 : 0 ≤ E l c / Z c := le_of_lt (div_pos (hEpos l c) hZc)
    calc E l c / Z c * |v l| * (|α l * Z c - Z' c| / Z c) ≤ e * V * (2 * A) := by
          apply mul_le_mul (mul_le_mul hel (hV l) (abs_nonneg _) he0) h3 (by positivity)
            (by positivity)
      _ = 2 * A * V * e := by ring
  calc ∑ l, |E l c * v l * (α l * Z c - Z' c) / Z c ^ 2| ≤ ∑ _l : Fin n, 2 * A * V * e :=
        Finset.sum_le_sum fun l _ => hb l
    _ = 2 * A * V * (n * e) := by simp; ring

lemma exp_bound (q Q η : ℝ) (hq : 0 < q) (hη : 0 < η) : ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s →
    Real.exp (s * Q - s ^ 2 * q / 2) * (1 + s) ^ 3 ≤ η := by
  refine ⟨max (max 1 (4 * |Q| / q)) (49152 / (q ^ 4 * η)), le_max_of_le_left (le_max_left _ _), ?_⟩
  intro s hs
  have hs1 : 1 ≤ s := le_trans (le_max_of_le_left (le_max_left _ _)) hs
  have hs2 : 4 * |Q| / q ≤ s := le_trans (le_max_of_le_left (le_max_right _ _)) hs
  have hs3 : 49152 / (q ^ 4 * η) ≤ s := le_trans (le_max_right _ _) hs
  have hq4 : 0 < q ^ 4 * η := by positivity
  rw [div_le_iff₀ hq] at hs2
  rw [div_le_iff₀ hq4] at hs3
  set x := s * q / 4 with hx
  have hxpos : 0 < x := by positivity
  have hQ : Q ≤ |Q| := le_abs_self Q
  have hexp : Real.exp (s * Q - s ^ 2 * q / 2) ≤ Real.exp (-x) := by
    apply Real.exp_le_exp.mpr
    have : s * Q ≤ s * (s * q / 4) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith
  have hx4 : Real.exp (-x) * x ^ 4 ≤ 24 := by
    have h := Real.pow_div_factorial_le_exp x (le_of_lt hxpos) 4
    have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at h
    have : x ^ 4 ≤ 24 * Real.exp x := by linarith [(div_le_iff₀ (by norm_num : (0:ℝ) < 24)).mp h]
    calc Real.exp (-x) * x ^ 4 ≤ Real.exp (-x) * (24 * Real.exp x) :=
          mul_le_mul_of_nonneg_left this (le_of_lt (Real.exp_pos _))
      _ = 24 := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hcube : (1 + s) ^ 3 ≤ 8 * s ^ 3 := by nlinarith
  have hfin : Real.exp (-x) * (8 * s ^ 3) ≤ η := by
    have hx4pos : 0 < x ^ 4 := by positivity
    refine le_of_mul_le_mul_right ?_ hx4pos
    calc Real.exp (-x) * (8 * s ^ 3) * x ^ 4 = (Real.exp (-x) * x ^ 4) * (8 * s ^ 3) := by ring
      _ ≤ 24 * (8 * s ^ 3) := mul_le_mul_of_nonneg_right hx4 (by positivity)
      _ ≤ η * x ^ 4 := by
          rw [hx]
          have h5 : 49152 * s ^ 3 ≤ s * (q ^ 4 * η) * s ^ 3 :=
            mul_le_mul_of_nonneg_right hs3 (by positivity)
          have e : η * (s * q / 4) ^ 4 = s * (q ^ 4 * η) * s ^ 3 / 256 := by ring
          rw [e]; linarith
  calc Real.exp (s * Q - s ^ 2 * q / 2) * (1 + s) ^ 3 ≤ Real.exp (-x) * (8 * s ^ 3) :=
        mul_le_mul hexp hcube (by positivity) (le_of_lt (Real.exp_pos _))
    _ ≤ η := hfin

lemma key_est (a : Fin n → Vec d) (k : Fin n) (ha : Function.Injective a) (η : ℝ) (hη : 0 < η) :
    ∃ t0 : ℝ, 1 / 2 ≤ t0 ∧ t0 < 1 ∧ ∀ t, t0 ≤ t → t < 1 → ∀ l, l ≠ k → ∀ y : Vec d,
      ‖y - a k‖ ≤ 1 → Real.exp (phi a k t y l) ≤ η * (1 - t) ^ 3 := by
  have hl : ∀ l, ∃ S : ℝ, 1 ≤ S ∧ (l ≠ k → ∀ s, S ≤ s →
      Real.exp (s * ((‖a k‖ + 1) * ∑ j, |a l j - a k j|) - s ^ 2 * (∑ j, (a l j - a k j) ^ 2) / 2)
        * (1 + s) ^ 3 ≤ η) := by
    intro l
    by_cases hlk : l = k
    · exact ⟨1, le_refl _, fun h => absurd hlk h⟩
    have hne : a l ≠ a k := fun h => hlk (ha h)
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
    have hq : 0 < ∑ j, (a l j - a k j) ^ 2 := by
      have h0 : 0 < (a l j0 - a k j0) ^ 2 := by
        have : a l j0 - a k j0 ≠ 0 := sub_ne_zero.mpr hj0
        positivity
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j => (a l j - a k j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j0))
    obtain ⟨S, hS1, hS⟩ := exp_bound _ ((‖a k‖ + 1) * ∑ j, |a l j - a k j|) η hq hη
    exact ⟨S, hS1, fun _ => hS⟩
  choose S hS1 hS using hl
  set T := ∑ l, S l with hT
  have hST : ∀ l, S l ≤ T := fun l =>
    Finset.single_le_sum (f := S) (fun m _ => le_trans zero_le_one (hS1 m)) (Finset.mem_univ l)
  have hT1 : 1 ≤ T := le_trans (hS1 k) (hST k)
  refine ⟨T / (1 + T), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith
  intro t ht0 ht1 l hlk y hy
  have h1t : 0 < 1 - t := by linarith
  set s := t / (1 - t) with hsdef
  have hsT : T ≤ s := by
    rw [hsdef, le_div_iff₀ h1t]
    rw [div_le_iff₀ (by linarith)] at ht0
    linarith
  have hs0 : 0 ≤ s := by linarith
  have key := hS l hlk s (le_trans (hST l) hsT)
  have hphi : phi a k t y l ≤ s * ((‖a k‖ + 1) * ∑ j, |a l j - a k j|)
      - s ^ 2 * (∑ j, (a l j - a k j) ^ 2) / 2 := by
    simp only [phi]
    rw [← hsdef]
    have hyj : ∀ j, |y j| ≤ ‖a k‖ + 1 := by
      intro j
      have h1 : ‖y j‖ ≤ ‖y‖ := norm_le_pi_norm y j
      have h2 : ‖y‖ ≤ ‖y - a k‖ + ‖a k‖ := by
        have := norm_add_le (y - a k) (a k); simpa using this
      rw [Real.norm_eq_abs] at h1; linarith
    have : ∑ j, y j * (a l j - a k j) ≤ (‖a k‖ + 1) * ∑ j, |a l j - a k j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc y j * (a l j - a k j) ≤ |y j * (a l j - a k j)| := le_abs_self _
        _ = |y j| * |a l j - a k j| := abs_mul _ _
        _ ≤ (‖a k‖ + 1) * |a l j - a k j| := mul_le_mul_of_nonneg_right (hyj j) (abs_nonneg _)
    nlinarith
  have hinv : (1 - t) ^ 3 * (1 + s) ^ 3 = 1 := by
    rw [← mul_pow, hsdef]; field_simp; ring
  calc Real.exp (phi a k t y l)
      ≤ Real.exp (s * ((‖a k‖ + 1) * ∑ j, |a l j - a k j|) - s ^ 2 * (∑ j, (a l j - a k j) ^ 2) / 2)
        := Real.exp_le_exp.mpr hphi
    _ = Real.exp (s * ((‖a k‖ + 1) * ∑ j, |a l j - a k j|) - s ^ 2 * (∑ j, (a l j - a k j) ^ 2) / 2)
        * (1 + s) ^ 3 * (1 - t) ^ 3 := by rw [mul_assoc, mul_comm ((1 + s) ^ 3), hinv, mul_one]
    _ ≤ η * (1 - t) ^ 3 := mul_le_mul_of_nonneg_right key (by positivity)

/- Part C: drift and Lipschitz bounds for `G`. -/

lemma phi_line (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y h : Vec d) (c : ℝ) (l : Fin n) :
    phi a k t (y + c • h) l
      = phi a k t y l + c * ((t / (1 - t)) * ∑ j, h j * (a l j - a k j)) := by
  have : ∑ j, (y + c • h) j * (a l j - a k j)
      = ∑ j, y j * (a l j - a k j) + c * ∑ j, h j * (a l j - a k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [phi]; rw [this]; ring

lemma phi_self (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) : phi a k t y k = 0 := by
  simp [phi]

lemma sum_exp_pos (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) :
    0 < ∑ m, Real.exp (phi a k t y m) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, Finset.mem_univ k⟩

lemma one_le_sum_exp (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) :
    1 ≤ ∑ m, Real.exp (phi a k t y m) := by
  have := Finset.single_le_sum (f := fun m => Real.exp (phi a k t y m))
    (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ k)
  simpa [phi_self] using this

lemma sm_le_exp (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) (l : Fin n) :
    Real.exp (phi a k t y l) / ∑ m, Real.exp (phi a k t y m) ≤ Real.exp (phi a k t y l) :=
  div_le_self (le_of_lt (Real.exp_pos _)) (one_le_sum_exp a k t y)

lemma sm_le_one (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (y : Vec d) (l : Fin n) :
    Real.exp (phi a k t y l) / ∑ m, Real.exp (phi a k t y m) ≤ 1 := by
  rw [div_le_one (sum_exp_pos a k t y)]
  exact Finset.single_le_sum (f := fun m => Real.exp (phi a k t y m))
    (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ l)

lemma abs_le_B (a : Fin n → Vec d) (k : Fin n) (B : ℝ) (hB : ∀ l, ∑ j, |a l j - a k j| ≤ B)
    (l : Fin n) (j : Fin d) : |a l j - a k j| ≤ B :=
  le_trans (Finset.single_le_sum (f := fun j => |a l j - a k j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)) (hB l)

lemma G_lip (a : Fin n → Vec d) (k : Fin n) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) (y h : Vec d)
    (B : ℝ) (hB : ∀ l, ∑ j, |a l j - a k j| ≤ B) (e : ℝ) (he0 : 0 ≤ e)
    (he : ∀ c ∈ Icc (0:ℝ) 1, ∀ l, l ≠ k →
      Real.exp (phi a k t (y + c • h) l) / ∑ m, Real.exp (phi a k t (y + c • h) m) ≤ e) :
    ‖G a k t (y + h) - G a k t y‖ ≤ 2 * (t / (1 - t)) * B * B * (n * e) / (1 - t) ^ 2 * ‖h‖ := by
  have h1t : 0 < 1 - t := by linarith
  have hs0 : 0 ≤ t / (1 - t) := div_nonneg ht0 (le_of_lt h1t)
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hB k)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  set α : Fin n → ℝ := fun l => (t / (1 - t)) * ∑ j, h j * (a l j - a k j) with hα
  have hA : ∀ l, |α l| ≤ t / (1 - t) * B * ‖h‖ := by
    intro l
    simp only [hα]
    rw [abs_mul, abs_of_nonneg hs0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |h j * (a l j - a k j)| ≤ ∑ j, ‖h‖ * |a l j - a k j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := norm_le_pi_norm h j; rwa [Real.norm_eq_abs] at this
      _ = ‖h‖ * ∑ j, |a l j - a k j| := by rw [Finset.mul_sum]
      _ ≤ ‖h‖ * B := mul_le_mul_of_nonneg_left (hB l) (norm_nonneg _)
      _ = B * ‖h‖ := by ring
  have hmvt := softmax_mvt (phi a k t y) α (fun l => a l j - a k j) k (by simp) _ B e hA
    (abs_le_B a k B hB · j) he0 (by
      intro c hc l hl
      have := he c hc l hl
      simp only [phi_line] at this
      exact this)
  have hyh : ∀ l, phi a k t (y + h) l = phi a k t y l + α l := by
    intro l; have := phi_line a k t y h 1 l; simp only [one_smul, one_mul] at this; exact this
  simp only [G, Pi.sub_apply, hyh]
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 - t) ^ 2)]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 2 * (t / (1 - t) * B * ‖h‖) * B * (n * e) := hmvt
    _ = _ := by field_simp

/-- Global Lipschitz bound on `[0, T]`. -/
lemma G_lip_global (a : Fin n → Vec d) (k : Fin n) (T : ℝ) (hT : T < 1) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (y y' : Vec d) (B : ℝ) (hB : ∀ l, ∑ j, |a l j - a k j| ≤ B) :
    ‖G a k t y' - G a k t y‖ ≤ 2 * B * B * n / (1 - T) ^ 3 * ‖y' - y‖ := by
  have ht : t < 1 := lt_of_le_of_lt htT hT
  have h1t : 0 < 1 - t := by linarith
  have h1T : 0 < 1 - T := by linarith
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hB k)
  have := G_lip a k t ht0 ht y (y' - y) B hB 1 zero_le_one (fun c _ l _ => sm_le_one a k t _ l)
  rw [add_sub_cancel] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hst : t / (1 - t) / (1 - t) ^ 2 ≤ 1 / (1 - T) ^ 3 := by
    have e : t / (1 - t) / (1 - t) ^ 2 = t / (1 - t) ^ 3 := by
      rw [div_div]; congr 1; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (1 - T) ^ 3 ≤ (1 - t) ^ 3 := pow_le_pow_left₀ (le_of_lt h1T) (by linarith) 3
    have h4 : t * (1 - T) ^ 3 ≤ (1 - T) ^ 3 := by nlinarith [pow_pos h1T 3]
    linarith
  calc 2 * (t / (1 - t)) * B * B * (n * 1) / (1 - t) ^ 2
      = 2 * B * B * n * (t / (1 - t) / (1 - t) ^ 2) := by ring
    _ ≤ 2 * B * B * n * (1 / (1 - T) ^ 3) :=
        mul_le_mul_of_nonneg_left hst (by positivity)
    _ = 2 * B * B * n / (1 - T) ^ 3 := by ring

/-- The two estimates near the atom, from `key_est`. -/
lemma G_near (a : Fin n → Vec d) (k : Fin n) (η : ℝ) (hη : 0 < η) (t0 : ℝ)
    (ht0 : 1 / 2 ≤ t0)
    (hkey : ∀ t, t0 ≤ t → t < 1 → ∀ l, l ≠ k → ∀ y : Vec d,
      ‖y - a k‖ ≤ 1 → Real.exp (phi a k t y l) ≤ η * (1 - t) ^ 3)
    (B : ℝ) (hB : ∀ l, ∑ j, |a l j - a k j| ≤ B) (t : ℝ) (htt0 : t0 ≤ t) (ht1 : t < 1) :
    (∀ y, ‖y - a k‖ ≤ 1 → ‖G a k t y‖ ≤ n * B * η) ∧
    (∀ y y', ‖y - a k‖ ≤ 1 → ‖y' - a k‖ ≤ 1 →
      ‖G a k t y' - G a k t y‖ ≤ 2 * B * B * (n * η) * ‖y' - y‖) := by
  have h1t : 0 < 1 - t := by linarith
  have ht0' : 0 ≤ t := by linarith
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hB k)
  constructor
  · intro y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    simp only [G]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 - t) ^ 2),
      div_le_iff₀ (by positivity), Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l, |Real.exp (phi a k t y l) * (a l j - a k j) / ∑ m, Real.exp (phi a k t y m)|
        ≤ B * η * (1 - t) ^ 2 := by
      intro l
      by_cases hl : l = k
      · subst hl; simp; positivity
      rw [mul_div_right_comm, abs_mul, abs_of_nonneg (by
        exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (sum_exp_pos a k t y)))]
      have h1 := (sm_le_exp a k t y l).trans (hkey t htt0 ht1 l hl y hy)
      have h2 : η * (1 - t) ^ 3 ≤ η * (1 - t) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
        have : (1 - t) ^ 3 = (1 - t) ^ 2 * (1 - t) := by ring
        rw [this]; nlinarith [pow_pos h1t 2]
      calc _ ≤ η * (1 - t) ^ 2 * B :=
            mul_le_mul (h1.trans h2) (abs_le_B a k B hB l j) (abs_nonneg _) (by positivity)
        _ = B * η * (1 - t) ^ 2 := by ring
    calc ∑ l, |Real.exp (phi a k t y l) * (a l j - a k j) / ∑ m, Real.exp (phi a k t y m)|
        ≤ ∑ _l : Fin n, B * η * (1 - t) ^ 2 := Finset.sum_le_sum fun l _ => hterm l
      _ = n * B * η * (1 - t) ^ 2 := by simp; ring
  · intro y y' hy hy'
    have hseg : ∀ c ∈ Icc (0:ℝ) 1, ‖y + c • (y' - y) - a k‖ ≤ 1 := by
      intro c hc
      have : y + c • (y' - y) - a k = (1 - c) • (y - a k) + c • (y' - a k) := by
        funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc.1,
        abs_of_nonneg (by linarith [hc.2])]
      nlinarith [hc.1, hc.2]
    have := G_lip a k t ht0' ht1 y (y' - y) B hB (η * (1 - t) ^ 3) (by positivity)
      (fun c hc l hl => (sm_le_exp a k t _ l).trans (hkey t htt0 ht1 l hl _ (hseg c hc)))
    rw [add_sub_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : 2 * (t / (1 - t)) * B * B * (n * (η * (1 - t) ^ 3)) / (1 - t) ^ 2
        = 2 * B * B * (n * η) * t := by
      have h1t' : (1 - t) ≠ 0 := ne_of_gt h1t
      field_simp
    rw [this]
    have : t ≤ 1 := le_of_lt ht1
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hB0 hB0) (Nat.cast_nonneg n)) (le_of_lt hη)]

/- Part D: trajectories. -/

lemma Y_zero (γ : ℝ → Vec d → Vec d) (a : Fin n → Vec d) (k : Fin n) (ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (x : Vec d) : Y γ a k x 0 = x := by
  funext j; simp [Y, hf.1 x]

lemma Y_hit (γ : ℝ → Vec d → Vec d) (a : Fin n → Vec d) (k : Fin n) (x : Vec d) (t : ℝ)
    (ht : t < 1) (hx : γ t x = a k) : Y γ a k x t = a k := by
  have h1 : (1 - t) ≠ 0 := by linarith
  funext j; simp only [Y, hx]; field_simp

lemma contY (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (x : Vec d) : ContinuousOn (Y γ a k x) (Ico 0 1) := by
  refine continuousOn_pi.mpr fun j => ?_
  have hγ : ContinuousOn (fun t => γ t x j) (Ico 0 1) :=
    (continuous_apply j).comp_continuousOn (hf.2.1 x)
  refine (hγ.sub (continuousOn_id.mul continuousOn_const)).div
    (continuousOn_const.sub continuousOn_id) ?_
  intro t ht; exact sub_ne_zero.mpr (ne_of_gt ht.2)

lemma hasDeriv_Yneg (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (x : Vec d) (u : ℝ) (hu : -u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => Y γ a k x (-u)) (-G a k (-u) (Y γ a k x (-u))) u := by
  have := (hasDeriv_Y a k γ ψ hf x (-u) hu).scomp u (hasDerivAt_neg u)
  simpa [Function.comp_def] using this

lemma contYneg (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (x : Vec d) (p q : ℝ) (hp : -1 < p) (hq : q ≤ 0) :
    ContinuousOn (fun u => Y γ a k x (-u)) (Icc p q) := by
  refine (contY a k γ ψ hf x).comp continuousOn_neg ?_
  intro u hu; constructor <;> linarith [hu.1, hu.2]

/-- Tail bound (bootstrap). -/
lemma tail (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (t0 : ℝ) (ht0 : 1 / 2 ≤ t0)
    (hdrift : ∀ t, t0 ≤ t → t < 1 → ∀ y, ‖y - a k‖ ≤ 1 → ‖G a k t y‖ ≤ 1 / 4)
    (t2 : ℝ) (ht02 : t0 ≤ t2) (ht2 : t2 < 1) (x : Vec d) (hx : γ t2 x = a k) :
    ∀ t ∈ Icc t0 t2, ‖Y γ a k x t - a k‖ ≤ (t2 - t) / 2 := by
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f := fun u => Y γ a k x (-u) - a k) (a := -t2) (b := -t0)
    (f' := fun u => -G a k (-u) (Y γ a k x (-u)))
    (B := fun u => (u + t2) / 2) (B' := fun _ => 1 / 2)
    ((contYneg a k γ ψ hf x (-t2) (-t0) (by linarith) (by linarith)).sub continuousOn_const)
    (fun u hu => ((hasDeriv_Yneg a k γ ψ hf x u
      ⟨by linarith [hu.2], by linarith [hu.1]⟩).sub_const (a k)).hasDerivWithinAt)
    (by simp [Y_hit γ a k x t2 ht2 hx])
    (fun u => by
      have := ((hasDerivAt_id u).add_const t2).div_const 2
      simpa using this)
    (by
      intro u hu heq
      show ‖-G a k (-u) (Y γ a k x (-u))‖ < 1 / 2
      rw [norm_neg]
      have heq' : ‖Y γ a k x (-u) - a k‖ = (u + t2) / 2 := heq
      have hle : ‖Y γ a k x (-u) - a k‖ ≤ 1 := by
        rw [heq']; linarith [hu.2]
      have := hdrift (-u) (by linarith [hu.2]) (by linarith [hu.1]) _ hle
      linarith)
  intro t ht
  have := key (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [neg_neg] at this
  linarith

/-- Backward Gronwall: the hitting points of `a k` at times `t1 ≤ t2` are close. -/
lemma cauchy_step (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (t0 : ℝ) (ht0 : 1 / 2 ≤ t0) (ht01 : t0 < 1)
    (hdrift : ∀ t, t0 ≤ t → t < 1 → ∀ y, ‖y - a k‖ ≤ 1 → ‖G a k t y‖ ≤ 1 / 4)
    (K : ℝ) (hK : 0 ≤ K)
    (hnear : ∀ t, t0 ≤ t → t < 1 → ∀ y y', ‖y - a k‖ ≤ 1 → ‖y' - a k‖ ≤ 1 →
      ‖G a k t y' - G a k t y‖ ≤ K * ‖y' - y‖)
    (hglob : ∀ t, 0 ≤ t → t ≤ t0 → ∀ y y', ‖G a k t y' - G a k t y‖ ≤ K * ‖y' - y‖)
    (t1 t2 : ℝ) (ht01' : t0 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 < 1) :
    dist (ψ t1 (a k)) (ψ t2 (a k)) ≤ (t2 - t1) / 2 * Real.exp K := by
  have ht1 : t1 < 1 := lt_of_le_of_lt ht12 ht2
  have hx1 : γ t1 (ψ t1 (a k)) = a k := hf.2.2.2.2 t1 ⟨by linarith, ht1⟩ (a k)
  have hx2 : γ t2 (ψ t2 (a k)) = a k := hf.2.2.2.2 t2 ⟨by linarith, ht2⟩ (a k)
  have tl1 := tail a k γ ψ hf t0 ht0 hdrift t1 ht01' ht1 _ hx1
  have tl2 := tail a k γ ψ hf t0 ht0 hdrift t2 (le_trans ht01' ht12) ht2 _ hx2
  let S : ℝ → Set (Vec d) := fun u => {y | t0 ≤ -u → ‖y - a k‖ ≤ 1}
  have hv : ∀ u ∈ Ico (-t1) 0, LipschitzOnWith (Real.toNNReal K)
      (fun y => -G a k (-u) y) (S u) := by
    intro u hu
    rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal K hK]
    intro y hy y' hy'
    rw [dist_eq_norm, dist_eq_norm, neg_sub_neg]
    by_cases h : t0 ≤ -u
    · have := hnear (-u) h (by linarith [hu.1]) y y' ((show t0 ≤ -u → ‖y - a k‖ ≤ 1 from hy) h)
        ((show t0 ≤ -u → ‖y' - a k‖ ≤ 1 from hy') h)
      rw [norm_sub_rev y y']; exact this
    · rw [norm_sub_rev y y']
      exact hglob (-u) (by linarith [hu.2]) (le_of_lt (not_le.mp h)) y y'
  have mem : ∀ x t2', t1 ≤ t2' → (∀ t ∈ Icc t0 t2', ‖Y γ a k x t - a k‖ ≤ (t2' - t) / 2) →
      t2' < 1 → ∀ u ∈ Ico (-t1) 0, Y γ a k x (-u) ∈ S u := by
    intro x t2' h12 htl h2 u hu
    show t0 ≤ -u → ‖Y γ a k x (-u) - a k‖ ≤ 1
    intro h
    have := htl (-u) ⟨h, by linarith [hu.1]⟩
    linarith [hu.2]
  have G1 := dist_le_of_trajectories_ODE_of_mem (v := fun u y => -G a k (-u) y) (s := S)
    (f := fun u => Y γ a k (ψ t1 (a k)) (-u)) (g := fun u => Y γ a k (ψ t2 (a k)) (-u))
    (a := -t1) (b := 0) (δ := (t2 - t1) / 2) hv
    (contYneg a k γ ψ hf _ (-t1) 0 (by linarith) le_rfl)
    (fun u hu => (hasDeriv_Yneg a k γ ψ hf _ u ⟨by linarith [hu.2], by linarith [hu.1]⟩).hasDerivWithinAt)
    (mem _ t1 le_rfl tl1 ht1)
    (contYneg a k γ ψ hf _ (-t1) 0 (by linarith) le_rfl)
    (fun u hu => (hasDeriv_Yneg a k γ ψ hf _ u ⟨by linarith [hu.2], by linarith [hu.1]⟩).hasDerivWithinAt)
    (mem _ t2 ht12 tl2 ht2)
    (by
      simp only [neg_neg, Y_hit γ a k _ t1 ht1 hx1]
      rw [dist_eq_norm, norm_sub_rev]
      exact tl2 t1 ⟨ht01', ht12⟩)
    0 ⟨by linarith, le_rfl⟩
  simp only [neg_zero, Y_zero γ a k ψ hf, Real.coe_toNNReal K hK] at G1
  refine G1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Forward Gronwall from time 0 to time `τ`, through an `ε → 0` limit. -/
lemma forward_est (a : Fin n → Vec d) (k : Fin n) (γ ψ : ℝ → Vec d → Vec d)
    (hf : IsExactFlow a γ ψ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (K : ℝ) (hK : 0 ≤ K)
    (hglob : ∀ t, 0 ≤ t → t ≤ τ → ∀ y y', ‖G a k t y' - G a k t y‖ ≤ K * ‖y' - y‖)
    (x x' : Vec d) : dist (Y γ a k x τ) (Y γ a k x' τ) ≤ dist x x' * Real.exp K := by
  have hv : ∀ t ∈ Ico (0:ℝ) τ, LipschitzOnWith (Real.toNNReal K) (G a k t) univ := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal K hK]
    intro y _ y' _
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y y', norm_sub_rev (G a k t y)]
    exact hglob t ht.1 (le_of_lt ht.2) y y'
  have hε : ∀ ε ∈ Ioo (0:ℝ) τ, dist (Y γ a k x τ) (Y γ a k x' τ)
      ≤ dist (Y γ a k x ε) (Y γ a k x' ε) * Real.exp K := by
    intro ε hε
    have G1 := dist_le_of_trajectories_ODE_of_mem (v := G a k) (s := fun _ => univ)
      (f := Y γ a k x) (g := Y γ a k x') (a := ε) (b := τ) (K := Real.toNNReal K)
      (fun t ht => hv t ⟨by linarith [ht.1, hε.1], ht.2⟩)
      ((contY a k γ ψ hf x).mono fun t ht => ⟨by linarith [ht.1, hε.1], by linarith [ht.2]⟩)
      (fun t ht => (hasDeriv_Y a k γ ψ hf x t ⟨by linarith [ht.1, hε.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      ((contY a k γ ψ hf x').mono fun t ht => ⟨by linarith [ht.1, hε.1], by linarith [ht.2]⟩)
      (fun t ht => (hasDeriv_Y a k γ ψ hf x' t ⟨by linarith [ht.1, hε.1], by linarith [ht.2]⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) le_rfl τ ⟨le_of_lt hε.2, le_rfl⟩
    rw [Real.coe_toNNReal K hK] at G1
    refine G1.trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
    apply Real.exp_le_exp.mpr
    nlinarith [hε.1, hε.2]
  have hlim : Tendsto (fun ε => dist (Y γ a k x ε) (Y γ a k x' ε) * Real.exp K)
      (𝓝[Ioo 0 τ] 0) (𝓝 (dist x x' * Real.exp K)) := by
    have cz : ∀ z, Tendsto (Y γ a k z) (𝓝[Ioo 0 τ] 0) (𝓝 z) := by
      intro z
      have h1 : ContinuousWithinAt (Y γ a k z) (Ioo 0 τ) 0 :=
        ((contY a k γ ψ hf z) 0 ⟨le_rfl, zero_lt_one⟩).mono
          (fun t ht => ⟨le_of_lt ht.1, by linarith [ht.2]⟩)
      have h2 := h1.tendsto
      rw [Y_zero γ a k ψ hf] at h2; exact h2
    have c1 := cz x
    have c2 := cz x'
    exact (c1.dist c2).mul_const _
  have : NeBot (𝓝[Ioo 0 τ] (0:ℝ)) := by rw [nhdsWithin_Ioo_eq_nhdsGT hτ0]; infer_instance
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hε)

theorem main (a : Fin n → Vec d) (ha : Function.Injective a)
    (γ ψ : ℝ → Vec d → Vec d) (hf : IsExactFlow a γ ψ) (k : Fin n) : ∃ c : Vec d,
    Tendsto (fun t => ψ t (a k)) (𝓝[<] (1 : ℝ)) (𝓝 c) ∧
    Tendsto (fun t => γ t c) (𝓝[<] (1 : ℝ)) (𝓝 (a k)) := by
  set B : ℝ := ∑ l, ∑ j, |a l j - a k j| with hBdef
  have hB : ∀ l, ∑ j, |a l j - a k j| ≤ B := fun l =>
    Finset.single_le_sum (f := fun l => ∑ j, |a l j - a k j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set η : ℝ := 1 / (4 * (n * B + 1)) with hη
  have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg n) hB0
  have hη0 : 0 < η := by positivity
  have hnBη : (n : ℝ) * B * η ≤ 1 / 4 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨t0, ht0, ht01, hkey⟩ := key_est a k ha η hη0
  have hnear := fun t (h1 : t0 ≤ t) (h2 : t < 1) => G_near a k η hη0 t0 ht0 hkey B hB t h1 h2
  have hdrift : ∀ t, t0 ≤ t → t < 1 → ∀ y, ‖y - a k‖ ≤ 1 → ‖G a k t y‖ ≤ 1 / 4 :=
    fun t h1 h2 y hy => ((hnear t h1 h2).1 y hy).trans hnBη
  set K : ℝ := max (2 * B * B * (n * η)) (2 * B * B * n / (1 - t0) ^ 3) with hK
  have h1t0 : 0 < 1 - t0 := by linarith
  have hK0 : 0 ≤ K := le_max_of_le_left (by positivity)
  have hcs := cauchy_step a k γ ψ hf t0 ht0 ht01 hdrift K hK0
    (fun t h1 h2 y y' hy hy' => ((hnear t h1 h2).2 y y' hy hy').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun t h1 h2 y y' => (G_lip_global a k t0 ht01 t h1 h2 y y' B hB).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  -- existence of the centre
  have hdist : ∀ t1 t2, t0 ≤ t1 → t0 ≤ t2 → t1 < 1 → t2 < 1 →
      dist (ψ t1 (a k)) (ψ t2 (a k)) ≤ |t2 - t1| / 2 * Real.exp K := by
    intro t1 t2 h1 h2 h1' h2'
    rcases le_total t1 t2 with h | h
    · rw [abs_of_nonneg (by linarith)]; exact hcs t1 t2 h1 h h2'
    · rw [dist_comm, abs_of_nonpos (by linarith)]
      have := hcs t2 t1 h2 h h1'; linarith
  obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun t => ψ t (a k)) (𝓝[<] (1:ℝ)) (𝓝 c) := by
    apply cauchy_map_iff_exists_tendsto.mp
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := min (1 - t0) (ε / Real.exp K) with hδ
    have hδ0 : 0 < δ := lt_min h1t0 (div_pos hε (Real.exp_pos _))
    refine ⟨(fun t => ψ t (a k)) '' Ioo (1 - δ) 1,
      image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
    have hδ1 : δ ≤ 1 - t0 := min_le_left _ _
    have hδ2 : δ ≤ ε / Real.exp K := min_le_right _ _
    have := hdist t1 t2 (by linarith [ht1.1]) (by linarith [ht2.1]) ht1.2 ht2.2
    have habs : |t2 - t1| < δ := by
      rw [abs_lt]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
    have hexp := Real.exp_pos K
    calc dist (ψ t1 (a k)) (ψ t2 (a k)) ≤ |t2 - t1| / 2 * Real.exp K := this
      _ < δ * Real.exp K := by
          apply mul_lt_mul_of_pos_right _ hexp; linarith [abs_nonneg (t2 - t1)]
      _ ≤ ε / Real.exp K * Real.exp K := mul_le_mul_of_nonneg_right hδ2 (le_of_lt hexp)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hexp)
  refine ⟨c, hc, ?_⟩
  -- the centre flows to `a k`
  have hYc : ∀ τ, t0 ≤ τ → τ < 1 → ‖Y γ a k c τ - a k‖ ≤ (1 - τ) / 2 := by
    intro τ hτ0 hτ1
    have h1τ : 0 < 1 - τ := by linarith
    set K' := 2 * B * B * n / (1 - τ) ^ 3 with hK'
    have hK'0 : 0 ≤ K' := by positivity
    have hfw := fun x x' => forward_est a k γ ψ hf τ (by linarith) hτ1 K' hK'0
      (fun t h1 h2 y y' => G_lip_global a k τ hτ1 t h1 h2 y y' B hB) x x'
    have hbound : ∀ t2 ∈ Ioo τ 1, ‖Y γ a k c τ - a k‖
        ≤ (t2 - τ) / 2 + dist c (ψ t2 (a k)) * Real.exp K' := by
      intro t2 ht2
      have hx2 : γ t2 (ψ t2 (a k)) = a k := hf.2.2.2.2 t2 ⟨by linarith [ht2.1], ht2.2⟩ (a k)
      have tl := tail a k γ ψ hf t0 ht0 hdrift t2 (by linarith [ht2.1]) ht2.2 _ hx2 τ
        ⟨hτ0, le_of_lt ht2.1⟩
      have fw := hfw c (ψ t2 (a k))
      rw [dist_eq_norm] at fw
      calc ‖Y γ a k c τ - a k‖
          = ‖(Y γ a k c τ - Y γ a k (ψ t2 (a k)) τ) + (Y γ a k (ψ t2 (a k)) τ - a k)‖ := by
            congr 1; abel
        _ ≤ ‖Y γ a k c τ - Y γ a k (ψ t2 (a k)) τ‖ + ‖Y γ a k (ψ t2 (a k)) τ - a k‖ :=
            norm_add_le _ _
        _ ≤ (t2 - τ) / 2 + dist c (ψ t2 (a k)) * Real.exp K' := by linarith
    have hlim : Tendsto (fun t2 => (t2 - τ) / 2 + dist c (ψ t2 (a k)) * Real.exp K')
        (𝓝[<] (1:ℝ)) (𝓝 ((1 - τ) / 2 + dist c c * Real.exp K')) := by
      refine Tendsto.add ?_ ((tendsto_const_nhds.dist hc).mul_const _)
      exact ((((continuous_id.sub continuous_const).div_const 2).tendsto 1).mono_left
        nhdsWithin_le_nhds)
    rw [dist_self, zero_mul, add_zero] at hlim
    exact ge_of_tendsto hlim
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : τ < 1)) fun t2 ht2 =>
        hbound t2 ht2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ => (1 - t) * ((1 - t) / 2)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (1 - t) * ((1 - t) / 2)) (𝓝 (1:ℝ)) (𝓝 ((1 - 1) * ((1 - 1) / 2))) :=
      ((continuous_const.sub continuous_id).mul
        ((continuous_const.sub continuous_id).div_const 2)).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsq
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT ht01) fun t ht => ?_
  show ‖γ t c - a k‖ ≤ (1 - t) * ((1 - t) / 2)
  have ht1 : t < 1 := ht.2
  have h1t : 0 < 1 - t := by linarith
  have hY := hYc t (le_of_lt ht.1) ht1
  have : γ t c - a k = (1 - t) • (Y γ a k c t - a k) := by
    rw [gamma_eq_P γ a k c t ht1]
    funext j; simp only [P, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos h1t]
  exact mul_le_mul_of_nonneg_left hY (le_of_lt h1t)

end FC

theorem BR.solution : Reserve.EmergingAI.FlowCentre.Goal :=
  fun _ _ _ _ a ha γ ψ hf k => FC.main a ha γ ψ hf k
