import Boundless.Problems.Curated.CS_H_CI_0010

open Boundless.Curated.CS_H_CI_0010
open Boundless.Curated.CS_H_CI_0010.Clip Boundless.Curated.CS_H_CI_0010.Survival

noncomputable section

namespace BR0010

lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma sum_div' {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ) :
    ∑ x, f x / c = (∑ x, f x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ## Moments under `draws` -/

section moments
variable {Ω : Type} [Fintype Ω]

lemma draws_mul (n : ℕ) (p : Ω → ℝ) (φ : Fin n → Ω → ℝ) :
    ∑ x : Fin n → Ω, draws n p x * ∏ m, φ m (x m) = ∏ m, ∑ o, p o * φ m o := by
  unfold draws
  rw [Fintype.prod_sum (fun m o => p o * φ m o)]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib]

lemma draws_one (n : ℕ) (p : Ω → ℝ) (hp1 : ∑ o, p o = 1) : ∑ x : Fin n → Ω, draws n p x = 1 := by
  have := draws_mul n p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this, hp1, Finset.prod_const_one]

lemma draws_single (n : ℕ) (p : Ω → ℝ) (hp1 : ∑ o, p o = 1) (i : Fin n) (φ : Ω → ℝ) :
    ∑ x : Fin n → Ω, draws n p x * φ (x i) = ∑ o, p o * φ o := by
  have := draws_mul n p (fun m o => if m = i then φ o else 1)
  have e : ∀ x : Fin n → Ω, ∏ m, (if m = i then φ (x m) else 1) = φ (x i) := by
    intro x; rw [Finset.prod_ite_eq']; simp
  simp only [e] at this
  rw [this]
  have e2 : ∀ m, ∑ o, p o * (if m = i then φ o else 1) = if m = i then ∑ o, p o * φ o else 1 := by
    intro m; split_ifs
    · rfl
    · simp only [mul_one, hp1]
  simp only [e2]
  rw [Finset.prod_ite_eq']; simp

lemma draws_pair (n : ℕ) (p : Ω → ℝ) (hp1 : ∑ o, p o = 1) {i k : Fin n} (hik : i ≠ k)
    (φ ψ : Ω → ℝ) :
    ∑ x : Fin n → Ω, draws n p x * (φ (x i) * ψ (x k)) = (∑ o, p o * φ o) * ∑ o, p o * ψ o := by
  have := draws_mul n p (fun m o => (if m = i then φ o else 1) * (if m = k then ψ o else 1))
  have e : ∀ x : Fin n → Ω,
      ∏ m, ((if m = i then φ (x m) else 1) * (if m = k then ψ (x m) else 1)) = φ (x i) * ψ (x k) := by
    intro x; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  simp only [e] at this
  rw [this]
  have e2 : ∀ m, ∑ o, p o * ((if m = i then φ o else 1) * (if m = k then ψ o else 1)) =
      (if m = i then ∑ o, p o * φ o else 1) * (if m = k then ∑ o, p o * ψ o else 1) := by
    intro m
    by_cases h1 : m = i
    · subst h1
      simp [hik]
    · by_cases h2 : m = k
      · subst h2
        simp [h1]
      · simp [h1, h2, hp1]
  simp only [e2]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp

lemma draws_var (n : ℕ) (hn : 0 < n) (p : Ω → ℝ) (hp1 : ∑ o, p o = 1) (h : Ω → ℝ)
    (hc : ∑ o, p o * h o = 0) :
    ∑ x : Fin n → Ω, draws n p x * ((∑ i, h (x i)) / n) ^ 2 = (∑ o, p o * h o ^ 2) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e1 : ∀ x : Fin n → Ω, draws n p x * ((∑ i, h (x i)) / n) ^ 2 =
      (∑ i, ∑ k, draws n p x * (h (x i) * h (x k))) / (n:ℝ) ^ 2 := by
    intro x
    rw [div_pow, sq (∑ i, h (x i)), Finset.sum_mul_sum, mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  simp only [e1]
  rw [sum_div', Finset.sum_comm]
  have e2 : ∀ i : Fin n, ∑ x : Fin n → Ω, ∑ k, draws n p x * (h (x i) * h (x k)) =
      ∑ o, p o * h o ^ 2 := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have := draws_single n p hp1 i (fun o => h o ^ 2)
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => by ring
    · intro k _ hk
      rw [draws_pair n p hp1 (Ne.symm hk), hc, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [e2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- pushforward of a product law along a per-coordinate map -/
lemma draws_push {C : Type} [Fintype C] [DecidableEq C] (n : ℕ) (p : Ω → ℝ) (cls : Ω → C)
    (F : (Fin n → C) → ℝ) :
    ∑ x : Fin n → Ω, draws n p x * F (cls ∘ x) =
      ∑ y : Fin n → C, draws n (fun c => ∑ a, if cls a = c then p a else 0) y * F y := by
  have e : ∀ y : Fin n → C, draws n (fun c => ∑ a, if cls a = c then p a else 0) y =
      ∑ x : Fin n → Ω, if cls ∘ x = y then draws n p x else 0 := by
    intro y
    unfold draws
    rw [Fintype.prod_sum (fun i a => if cls a = y i then p a else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_ite_zero]
    congr 1
    exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

end moments

/-! ## A Le Cam lemma -/

lemma lecam {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (hPQ : ∀ y, P y = 0 → Q y = 0)
    (sP : ∑ y, P y = 1) (sQ : ∑ y, Q y = 1) (χ : ℝ) (hχ : ∑ y, Q y ^ 2 / P y ≤ 1 + χ)
    (g : Y → ℝ) (a b : ℝ) :
    (1 - (1/4 + χ) / 2) * ((a - b) ^ 2 / 2) ≤ err P g a + err Q g b := by
  have h1 : ∀ y, min (P y) (Q y) * ((a - b) ^ 2 / 2) ≤ P y * (g y - a) ^ 2 + Q y * (g y - b) ^ 2 := by
    intro y
    have m1 := min_le_left (P y) (Q y)
    have m2 := min_le_right (P y) (Q y)
    have m0 : 0 ≤ min (P y) (Q y) := le_min (hP y) (hQ y)
    have k : (a - b) ^ 2 / 2 ≤ (g y - a) ^ 2 + (g y - b) ^ 2 := by
      nlinarith [sq_nonneg (2 * g y - a - b)]
    nlinarith [mul_le_mul_of_nonneg_left k m0, mul_le_mul_of_nonneg_right m1 (sq_nonneg (g y - a)),
      mul_le_mul_of_nonneg_right m2 (sq_nonneg (g y - b))]
  have h2 : ∀ y, |P y - Q y| ≤ P y / 4 + (P y - Q y) ^ 2 / P y := by
    intro y
    rcases eq_or_lt_of_le (hP y) with h0 | hp
    · rw [← h0, hPQ y h0.symm]; simp
    have e : P y / 4 + (P y - Q y) ^ 2 / P y = (P y ^ 2 / 4 + (P y - Q y) ^ 2) / P y := by
      field_simp
    rw [e, le_div_iff₀ hp]
    nlinarith [sq_nonneg (|P y - Q y| - P y / 2), sq_abs (P y - Q y)]
  have h3 : ∑ y, (P y - Q y) ^ 2 / P y = ∑ y, Q y ^ 2 / P y - 1 := by
    have e : ∀ y, (P y - Q y) ^ 2 / P y = P y - 2 * Q y + Q y ^ 2 / P y := by
      intro y
      rcases eq_or_lt_of_le (hP y) with h0 | hp
      · rw [← h0, hPQ y h0.symm]; simp
      · have := hp.ne'; field_simp; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sP, sQ]
    ring
  have h4 : ∑ y, |P y - Q y| ≤ 1/4 + χ := by
    calc ∑ y, |P y - Q y| ≤ ∑ y, (P y / 4 + (P y - Q y) ^ 2 / P y) := Finset.sum_le_sum fun y _ => h2 y
      _ = 1/4 + (∑ y, Q y ^ 2 / P y - 1) := by
          rw [Finset.sum_add_distrib, h3, sum_div', sP]
      _ ≤ 1/4 + χ := by linarith
  have h5 : ∑ y, min (P y) (Q y) = 1 - (∑ y, |P y - Q y|) / 2 := by
    have e : ∀ y, min (P y) (Q y) = (P y + Q y - |P y - Q y|) / 2 := by
      intro y
      rcases le_total (P y) (Q y) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [e]
    rw [sum_div', Finset.sum_sub_distrib, Finset.sum_add_distrib, sP, sQ]
    ring
  unfold err
  rw [← Finset.sum_add_distrib]
  calc (1 - (1/4 + χ) / 2) * ((a - b) ^ 2 / 2) ≤ (∑ y, min (P y) (Q y)) * ((a - b) ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [h5]; linarith
    _ = ∑ y, min (P y) (Q y) * ((a - b) ^ 2 / 2) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun y _ => h1 y

lemma iid_prod {C : Type} [Fintype C] (n : ℕ) (f : C → ℝ) :
    ∑ x : Fin n → C, ∏ i, f (x i) = (∑ b, f b) ^ n := by
  rw [← Fintype.prod_sum (fun _ b => f b), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma chi_draws {C : Type} [Fintype C] (n : ℕ) (q0 q1 : C → ℝ) :
    ∑ y, draws n q1 y ^ 2 / draws n q0 y = (∑ c, q1 c ^ 2 / q0 c) ^ n := by
  have e : ∀ y : Fin n → C, draws n q1 y ^ 2 / draws n q0 y = ∏ i, (q1 (y i) ^ 2 / q0 (y i)) := by
    intro y
    unfold draws
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp only [e]
  exact iid_prod n (fun c => q1 c ^ 2 / q0 c)

lemma pow_bound (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hnx : n * x ≤ 1/4) : (1 + x) ^ n ≤ 4/3 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h
  have hx1 : x ≤ 1/4 := by nlinarith
  have h2 := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -x) n
  have e : (1 + -x) = 1 - x := by ring
  rw [e] at h2
  have h1 : (1 + x) ^ n * (1 - x) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h0 : 0 ≤ (1 + x) ^ n := pow_nonneg (by linarith) n
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

/-! ## Observation structure -/

section obs
variable {Ω : Type} [Fintype Ω]

lemma visible_cond (z : Path) : ¬((visible z).2.1 < 1 ∧ (visible z).2.2 = none) := by
  rintro ⟨h1, h2⟩
  simp only [visible, duration] at h1 h2
  split_ifs at h2 with h
  rw [min_eq_right (not_le.1 h).le] at h1
  exact lt_irrefl _ h1

lemma duration_le (z : Path) : duration z ≤ 1 := min_le_right _ _

/-- an atom's record is a visible record exactly when it is observed -/
lemma data_cases (M : Model Ω) (i : Ω) :
    (duration (M.path i) ≤ M.censor i ∧ data M i = visible (M.path i)) ∨
    (¬ duration (M.path i) ≤ M.censor i ∧ (data M i).2.1 < 1 ∧ (data M i).2.2 = none) := by
  by_cases h : duration (M.path i) ≤ M.censor i
  · left; exact ⟨h, by simp only [data, observe, h, ↓reduceIte]⟩
  · right
    refine ⟨h, ?_, ?_⟩
    · simp only [data, observe, h, ↓reduceIte]
      linarith [duration_le (M.path i), not_le.1 h]
    · simp only [data, observe, h, ↓reduceIte]

lemma weighted_data (M : Model Ω) (e : Endpoint) (G : Bool → ℝ → ℝ) (i : Ω) :
    weighted e G (data M i) = if duration (M.path i) ≤ M.censor i then
      signed e (visible (M.path i)) / G (M.path i).1 (duration (M.path i)) else 0 := by
  rcases data_cases M i with ⟨h, hd⟩ | ⟨h, h1, h2⟩
  · rw [ite_pos' h, hd]
    unfold weighted
    rw [ite_neg' (visible_cond _)]
    rfl
  · rw [ite_neg' h]
    unfold weighted
    rw [ite_pos' ⟨h1, h2⟩]

lemma ipcw_data (M : Model Ω) (G : Bool → ℝ → ℝ) (i : Ω) :
    ipcw G (data M i) = if duration (M.path i) ≤ M.censor i then
      1 / G (M.path i).1 (duration (M.path i)) else 0 := by
  rcases data_cases M i with ⟨h, hd⟩ | ⟨h, h1, h2⟩
  · rw [ite_pos' h, hd]
    unfold ipcw
    rw [ite_neg' (visible_cond _)]
    rfl
  · rw [ite_neg' h]
    unfold ipcw
    rw [ite_pos' ⟨h1, h2⟩]

lemma weight_data (M : Model Ω) (r : ℝ) (i : Ω) :
    weight r (data M i) = if duration (M.path i) ≤ M.censor i then 1 / r else 0 := by
  rcases data_cases M i with ⟨h, hd⟩ | ⟨h, h1, h2⟩
  · rw [ite_pos' h, hd]
    unfold weight
    rw [ite_neg' (visible_cond _)]
  · rw [ite_neg' h]
    unfold weight
    rw [ite_pos' ⟨h1, h2⟩]

lemma value_bound (M : Model Ω) (e : Endpoint) (i : Ω) :
    0 ≤ value e (visible (M.path i)) ∧ value e (visible (M.path i)) ≤ 1 := by
  cases e
  · simp only [value, visible]
    exact ⟨le_min (M.time i) zero_le_one, duration_le _⟩
  · simp only [value]; split_ifs <;> norm_num
  · simp only [value]; split_ifs <;> norm_num

lemma signed_sq (M : Model Ω) (e : Endpoint) (i : Ω) : signed e (visible (M.path i)) ^ 2 ≤ 4 := by
  have hv := value_bound M e i
  unfold signed
  have : (if (visible (M.path i)).1 then (2:ℝ) else -2) ^ 2 = 4 := by split_ifs <;> norm_num
  rw [mul_pow, this]
  nlinarith

end obs

/-! ## Part 4 and Part 1 -/

theorem part4 {Ω : Type} [Fintype Ω] (M : Model Ω) (G : Bool → ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (h : calibrated M G r) :
    (∑ i, M.p i * ipcw G (data M i)) = 1 ∧
    (∑ i, M.p i * (ipcw G (data M i) - 1)^2) =
      (∑ i, M.p i * (1/G (M.path i).1 (duration (M.path i)))) - 1 ∧
    (∑ i, M.p i * (ipcw G (data M i) - 1)^2) ≤ 1/r - 1 := by
  have hG : ∀ i, 0 < G (M.path i).1 (duration (M.path i)) := fun i => lt_of_lt_of_le hr (h.1 i)
  have cal := h.2
  have e1 : ∑ i, M.p i * ipcw G (data M i) = 1 := by
    have := cal (fun z => 1 / G z.1 (duration z))
    simp only [ipcw_data]
    have e : ∀ i, M.p i * (if duration (M.path i) ≤ M.censor i then
        1 / G (M.path i).1 (duration (M.path i)) else 0) =
        M.p i * (if duration (M.path i) ≤ M.censor i then
        (fun z : Path => 1 / G z.1 (duration z)) (M.path i) else 0) := fun i => rfl
    rw [Finset.sum_congr rfl fun i _ => e i, this]
    calc ∑ i, M.p i * (G (M.path i).1 (duration (M.path i)) * (1 / G (M.path i).1 (duration (M.path i))))
        = ∑ i, M.p i := Finset.sum_congr rfl fun i _ => by
          rw [mul_one_div_cancel (hG i).ne', mul_one]
      _ = 1 := M.one
  have e2 : ∑ i, M.p i * (ipcw G (data M i) - 1)^2 =
      (∑ i, M.p i * (1/G (M.path i).1 (duration (M.path i)))) - 1 := by
    have hsq := cal (fun z => (1 / G z.1 (duration z)) ^ 2)
    have k : ∀ i, M.p i * (ipcw G (data M i) - 1) ^ 2 =
        M.p i * (if duration (M.path i) ≤ M.censor i then
          (fun z : Path => (1 / G z.1 (duration z)) ^ 2) (M.path i) else 0) -
        2 * (M.p i * ipcw G (data M i)) + M.p i := by
      intro i
      rw [ipcw_data]
      split_ifs <;> ring
    simp only [k, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, M.one]
    rw [hsq]
    have k2 : ∀ i, M.p i * (G (M.path i).1 (duration (M.path i)) *
        (1 / G (M.path i).1 (duration (M.path i))) ^ 2) =
        M.p i * (1 / G (M.path i).1 (duration (M.path i))) := by
      intro i
      have := (hG i).ne'
      field_simp
    simp only [k2]
    ring
  refine ⟨e1, e2, ?_⟩
  rw [e2]
  have : ∑ i, M.p i * (1 / G (M.path i).1 (duration (M.path i))) ≤ ∑ i, M.p i * (1 / r) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hr (h.1 i)) (M.nn i)
  rw [← Finset.sum_mul, M.one, one_mul] at this
  linarith

theorem part1 {Ω : Type} [Fintype Ω] (M : Model Ω) (e : Endpoint) (n : ℕ) (hn : 0 < n)
    (G : Bool → ℝ → ℝ) (r : ℝ) (hr : 0 < r) (h : calibrated M G r) :
    risk M e n (adaptiveMean r (weighted e G)) ≤ 4 * rate n r := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hnr : 0 < (n:ℝ) * r := mul_pos hn' hr
  have hG : ∀ i, 0 < G (M.path i).1 (duration (M.path i)) := fun i => lt_of_lt_of_le hr (h.1 i)
  have hd1 := draws_one n M.p M.one
  -- the target is bounded by 2
  have ht : target M e ^ 2 ≤ 4 := by
    have : |target M e| ≤ 2 := by
      unfold target
      calc |∑ i, M.p i * signed e (visible (M.path i))|
          ≤ ∑ i, |M.p i * signed e (visible (M.path i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, M.p i * 2 := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (M.nn i)]
            refine mul_le_mul_of_nonneg_left ?_ (M.nn i)
            have := signed_sq M e i
            rw [← sq_abs] at this
            nlinarith [abs_nonneg (signed e (visible (M.path i)))]
        _ = 2 := by rw [← Finset.sum_mul, M.one, one_mul]
    nlinarith [abs_nonneg (target M e), sq_abs (target M e)]
  unfold risk adaptiveMean
  by_cases hsmall : (n:ℝ) * r ≤ 1
  · simp only [hsmall, ↓reduceIte]
    unfold err
    have : rate n r = 1 := by
      unfold rate; apply min_eq_left; rw [le_div_iff₀ hnr, one_mul]; exact hsmall
    rw [this]
    simp only [zero_sub, neg_sq, ← Finset.sum_mul, hd1, one_mul]
    linarith
  · simp only [hsmall, ↓reduceIte]
    have hrate : rate n r = 1 / (n * r) := by
      unfold rate; apply min_eq_right; rw [div_le_iff₀ hnr, one_mul]; exact (not_le.1 hsmall).le
    let w : Ω → ℝ := fun i => weighted e G (data M i)
    have hw1 : ∑ i, M.p i * w i = target M e := by
      have := h.2 (fun z => signed e (visible z) / G z.1 (duration z))
      simp only [w, weighted_data]
      rw [this]
      unfold target
      exact Finset.sum_congr rfl fun i _ => by
        have := (hG i).ne'
        field_simp
    have hw2 : ∑ i, M.p i * w i ^ 2 ≤ 4 / r := by
      have := h.2 (fun z => (signed e (visible z) / G z.1 (duration z)) ^ 2)
      have e1 : ∀ i, M.p i * w i ^ 2 = M.p i * (if duration (M.path i) ≤ M.censor i then
          (fun z : Path => (signed e (visible z) / G z.1 (duration z)) ^ 2) (M.path i) else 0) := by
        intro i
        simp only [w, weighted_data]
        split_ifs <;> ring
      simp only [e1]
      rw [this]
      calc ∑ i, M.p i * (G (M.path i).1 (duration (M.path i)) *
            (signed e (visible (M.path i)) / G (M.path i).1 (duration (M.path i))) ^ 2)
          ≤ ∑ i, M.p i * (4 / r) := Finset.sum_le_sum fun i _ => by
            apply mul_le_mul_of_nonneg_left _ (M.nn i)
            have hg := hG i
            have hgr := h.1 i
            rw [div_pow, ← mul_div_assoc, show G (M.path i).1 (duration (M.path i)) *
              signed e (visible (M.path i)) ^ 2 / G (M.path i).1 (duration (M.path i)) ^ 2 =
              signed e (visible (M.path i)) ^ 2 / G (M.path i).1 (duration (M.path i)) by
                field_simp]
            calc signed e (visible (M.path i)) ^ 2 / G (M.path i).1 (duration (M.path i))
                ≤ 4 / G (M.path i).1 (duration (M.path i)) :=
                  div_le_div_of_nonneg_right (signed_sq M e i) hg.le
              _ ≤ 4 / r := div_le_div_of_nonneg_left (by norm_num) hr hgr
        _ = 4 / r := by rw [← Finset.sum_mul, M.one, one_mul]
    have hc : ∑ i, M.p i * (w i - target M e) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hw1, ← Finset.sum_mul, M.one, one_mul, sub_self]
    have hv := draws_var n hn M.p M.one (fun i => w i - target M e) hc
    have e2 : ∀ x : Fin n → Ω, freq (weighted e G) (data M ∘ x) - target M e =
        (∑ i, (w (x i) - target M e)) / n := by
      intro x
      unfold freq
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn'.ne']
      rfl
    unfold err
    simp only [e2, hv]
    have k : ∑ o, M.p o * (w o - target M e) ^ 2 ≤ 4 / r := by
      have : ∑ o, M.p o * (w o - target M e) ^ 2 = ∑ o, M.p o * w o ^ 2 - target M e ^ 2 := by
        have e3 : ∀ o, M.p o * (w o - target M e) ^ 2 =
            M.p o * w o ^ 2 - 2 * target M e * (M.p o * w o) + target M e ^ 2 * M.p o := by
          intro o; ring
        simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, M.one]
        ring
      rw [this]
      nlinarith [sq_nonneg (target M e)]
    rw [hrate, div_le_iff₀ hn']
    calc ∑ o, M.p o * (w o - target M e) ^ 2 ≤ 4 / r := k
      _ = 4 * (1 / (n * r)) * n := by field_simp

/-! ## The two-point construction -/

abbrev C := Bool × Option Bool

def piw (θ : ℝ) (a τ : Bool) : ℝ := if a then (if τ then θ else 1 - θ) else 1/2
def mp (θ r : ℝ) (z : Atom) : ℝ := piw θ z.1 z.2.1 / 2 * (if z.2.2 then r else 1 - r)
def mpath (z : Atom) : Path := (z.1, if z.2.1 then 2 else 1/2, !z.2.1)
def mcensor (z : Atom) : ℝ := if z.2.2 then 2 else 0

lemma piw_nn (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a τ : Bool) : 0 ≤ piw θ a τ := by
  unfold piw; split_ifs <;> linarith

lemma mp_nn (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (z : Atom) :
    0 ≤ mp θ r z := by
  unfold mp
  refine mul_nonneg (div_nonneg (piw_nn θ h0 h1 _ _) two_pos.le) ?_
  split_ifs <;> linarith

def model (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) : Model Atom where
  p := mp θ r
  path := mpath
  censor := mcensor
  nn := mp_nn θ r h0 h1 r0 r1
  one := by
    simp only [mp, piw, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num; ring
  time := by
    intro z
    show (0:ℝ) ≤ if z.2.1 then 2 else 1/2
    split_ifs <;> norm_num
  nonneg := by
    intro z
    show (0:ℝ) ≤ if z.2.2 then 2 else 0
    split_ifs <;> norm_num
  fair := by
    simp only [mp, piw, mpath, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num; ring

lemma obs_eval (z : Atom) : duration (mpath z) ≤ mcensor z ↔ z.2.2 = true := by
  obtain ⟨a, τ, o⟩ := z
  cases τ <;> cases o <;> norm_num [duration, mpath, mcensor]

lemma model_cal (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 < r) (r1 : r ≤ 1) :
    calibrated (model θ r h0 h1 r0.le r1) (fun _ _ => r) r := by
  refine ⟨fun _ => le_rfl, fun f => ?_⟩
  show ∑ z, mp θ r z * (if duration (mpath z) ≤ mcensor z then f (mpath z) else 0) =
    ∑ z, mp θ r z * (r * f (mpath z))
  simp only [obs_eval]
  simp only [mp, mpath, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num
  ring

def cls (z : Atom) : C := (z.1, if z.2.2 then some z.2.1 else none)

def emb (c : C) : Record :=
  match c.2 with
  | none => (c.1, 0, none)
  | some τ => visible (mpath (c.1, τ, true))

def q (θ r : ℝ) (c : C) : ℝ := ∑ a, if cls a = c then mp θ r a else 0

lemma data_eq (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (z : Atom) :
    data (model θ r h0 h1 r0 r1) z = emb (cls z) := by
  show observe (mpath z) (mcensor z) = emb (cls z)
  obtain ⟨a, τ, o⟩ := z
  cases o
  · have h : ¬ duration (mpath (a, τ, false)) ≤ mcensor (a, τ, false) := by
      rw [obs_eval]; simp
    unfold observe
    rw [ite_neg' h]
    rfl
  · have h : duration (mpath (a, τ, true)) ≤ mcensor (a, τ, true) := (obs_eval _).2 rfl
    unfold observe
    rw [ite_pos' h]
    rfl

lemma risk_push (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (e : Endpoint)
    (n : ℕ) (g : (Fin n → Record) → ℝ) :
    risk (model θ r h0 h1 r0 r1) e n g =
      err (draws n (q θ r)) (fun y => g (emb ∘ y)) (target (model θ r h0 h1 r0 r1) e) := by
  unfold risk err
  have hd : ∀ x : Fin n → Atom, data (model θ r h0 h1 r0 r1) ∘ x = emb ∘ (cls ∘ x) := by
    intro x; funext i; exact data_eq θ r h0 h1 r0 r1 (x i)
  simp only [hd]
  exact draws_push n (mp θ r) cls
    (fun y => (g (emb ∘ y) - target (model θ r h0 h1 r0 r1) e) ^ 2)

lemma q_none (θ r : ℝ) (a : Bool) : q θ r (a, none) = (1 - r) / 2 := by
  cases a <;> simp [q, cls, mp, piw, Fintype.sum_prod_type] <;> ring

lemma q_ctrl (θ r : ℝ) (τ : Bool) : q θ r (false, some τ) = r / 4 := by
  cases τ <;> simp [q, cls, mp, piw, Fintype.sum_prod_type] <;> ring

lemma q_tt (θ r : ℝ) : q θ r (true, some true) = θ * r / 2 := by
  simp [q, cls, mp, piw, Fintype.sum_prod_type]; ring

lemma q_tf (θ r : ℝ) : q θ r (true, some false) = (1 - θ) * r / 2 := by
  simp [q, cls, mp, piw, Fintype.sum_prod_type]; ring

lemma sum_C (f : C → ℝ) : ∑ c, f c = f (false, none) + f (false, some false) + f (false, some true) +
    (f (true, none) + f (true, some false) + f (true, some true)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_option, Fintype.sum_bool]
  ring

lemma q_sum (θ r : ℝ) : ∑ c, q θ r c = 1 := by
  rw [sum_C, q_none, q_none, q_ctrl, q_ctrl, q_tt, q_tf]; ring

lemma q_nn (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (c : C) :
    0 ≤ q θ r c := by
  unfold q
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact mp_nn θ r h0 h1 r0 r1 a
  · exact le_rfl

lemma sq_div_self' (x : ℝ) : x ^ 2 / x = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · rw [sq, mul_div_assoc, div_self h, mul_one]

lemma chi_q (r δ : ℝ) (r0 : 0 < r) :
    ∑ c, q (1/2 + δ) r c ^ 2 / q (1/2) r c = 1 + 2 * r * δ ^ 2 := by
  rw [sum_C]
  simp only [q_none, q_ctrl, q_tt, q_tf, sq_div_self']
  have := r0.ne'
  field_simp
  ring

def vT : Endpoint → ℝ
  | .rmst => 1
  | .surv => 1
  | .cif => 0

def vF : Endpoint → ℝ
  | .rmst => 1/2
  | .surv => 0
  | .cif => 1

lemma vis_t (a o : Bool) : visible (mpath (a, true, o)) = (a, 1, none) := by
  simp only [visible, mpath, duration, ↓reduceIte]
  norm_num

lemma vis_f (a o : Bool) : visible (mpath (a, false, o)) = (a, 1/2, some true) := by
  simp only [visible, mpath, duration, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  norm_num

lemma target_eval (θ r : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) (e : Endpoint) :
    target (model θ r h0 h1 r0 r1) e = θ * vT e + (1 - θ) * vF e - (vT e + vF e) / 2 := by
  show ∑ z, mp θ r z * signed e (visible (mpath z)) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, vis_t, vis_f]
  cases e <;> simp [signed, value, mp, piw, vT, vF] <;> ring

lemma gap_sq (e : Endpoint) : 1/4 ≤ (vT e - vF e) ^ 2 := by
  cases e <;> norm_num [vT, vF]

theorem part2 (e : Endpoint) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1)
    (g : (Fin n → Record) → ℝ) :
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧ rate n r / 512 ≤ risk M e n g := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hnr : 0 < (n:ℝ) * r := mul_pos hn' hr
  set R := rate n r with hR
  have hR0 : 0 < R := lt_min one_pos (by positivity)
  have hRn : R * (n * r) ≤ 1 := by
    have : R ≤ 1 / (n * r) := min_le_right _ _
    rwa [le_div_iff₀ hnr] at this
  have hR1 : R ≤ 1 := min_le_left _ _
  set s := √R with hs
  have hs2 : s ^ 2 = R := Real.sq_sqrt hR0.le
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := by nlinarith
  set δ := s / 4 with hδ
  have hθ0 : (0:ℝ) ≤ 1/2 := by norm_num
  have hθ1 : (1:ℝ)/2 ≤ 1 := by norm_num
  have hθ0' : 0 ≤ 1/2 + δ := by positivity
  have hθ1' : 1/2 + δ ≤ 1 := by linarith
  set M0 := model (1/2) r hθ0 hθ1 hr.le hu
  set M1 := model (1/2 + δ) r hθ0' hθ1' hr.le hu
  -- chi-square control
  have hx : (n:ℝ) * (2 * r * δ ^ 2) ≤ 1/4 := by
    have : (n:ℝ) * (2 * r * δ ^ 2) = R * (n * r) / 8 := by rw [hδ, div_pow, hs2]; ring
    rw [this]; linarith
  have hchi : ∑ y, draws n (q (1/2 + δ) r) y ^ 2 / draws n (q (1/2) r) y ≤ 1 + 1/3 := by
    rw [chi_draws, chi_q r δ hr]
    have := pow_bound (2 * r * δ ^ 2) n (by positivity) hx
    linarith
  have hq0 : ∀ c, q (1/2) r c = 0 → q (1/2 + δ) r c = 0 := by
    rintro ⟨a, c⟩ h
    cases c with
    | none => rw [q_none] at h ⊢; exact h
    | some τ =>
      exfalso
      cases a
      · rw [q_ctrl] at h; linarith
      · cases τ
        · rw [q_tf] at h; linarith
        · rw [q_tt] at h; linarith
  have hP : ∀ y, 0 ≤ draws n (q (1/2) r) y := fun y =>
    Finset.prod_nonneg fun i _ => q_nn _ r hθ0 hθ1 hr.le hu _
  have hQ : ∀ y, 0 ≤ draws n (q (1/2 + δ) r) y := fun y =>
    Finset.prod_nonneg fun i _ => q_nn _ r hθ0' hθ1' hr.le hu _
  have hPQ : ∀ y, draws n (q (1/2) r) y = 0 → draws n (q (1/2 + δ) r) y = 0 := by
    intro y hy
    unfold draws at hy ⊢
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 hy
    exact Finset.prod_eq_zero_iff.2 ⟨i, Finset.mem_univ _, hq0 _ hi⟩
  have key := lecam _ _ hP hQ hPQ (draws_one n _ (q_sum _ r)) (draws_one n _ (q_sum _ r)) (1/3)
    hchi (fun y => g (emb ∘ y)) (target M0 e) (target M1 e)
  have hT : (target M0 e - target M1 e) ^ 2 = δ ^ 2 * (vT e - vF e) ^ 2 := by
    rw [target_eval, target_eval]; ring
  have hgap := gap_sq e
  have hd2 : δ ^ 2 = R / 16 := by rw [hδ, div_pow, hs2]; norm_num
  have hsum : R / 256 ≤ risk M0 e n g + risk M1 e n g := by
    rw [risk_push, risk_push]
    rw [hT, hd2] at key
    have : 0 ≤ R := hR0.le
    nlinarith
  rcases le_total (risk M0 e n g) (risk M1 e n g) with h | h
  · exact ⟨M1, model_cal _ r hθ0' hθ1' hr hu, by linarith⟩
  · exact ⟨M0, model_cal _ r hθ0 hθ1 hr hu, by linarith⟩

theorem part3 (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ M : Model Atom, calibrated M (fun _ _ => r) r ∧
    (∑ i, M.p i * weight r (data M i)) = 1 ∧
    (∑ i, M.p i * (weight r (data M i) - 1)^2) = 1/r - 1 := by
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1:ℝ)/2 ≤ 1 := by norm_num
  set M := model (1/2) r h0 h1 hr.le hu
  have hc := model_cal (1/2) r h0 h1 hr hu
  obtain ⟨e1, e2, _⟩ := part4 M (fun _ _ => r) r hr hc
  refine ⟨M, hc, e1, ?_⟩
  rw [show (∑ i, M.p i * (weight r (data M i) - 1)^2) =
    ∑ i, M.p i * (ipcw (fun _ _ => r) (data M i) - 1)^2 from rfl, e2]
  rw [← Finset.sum_mul, M.one, one_mul]

end BR0010

open BR0010 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0010.OpenProblem :=
  ⟨fun M e n hn G r hr h => part1 M e n hn G r hr h,
   fun e n hn r hr hu g => part2 e n hn r hr hu g,
   fun r hr hu => part3 r hr hu,
   fun M G r hr h => part4 M G r hr h⟩
