import Boundless.Problems.Curated.BorodinKostochka
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Hall.Basic

namespace BKLargeDegreeProof

open SimpleGraph Finset

lemma exp_le_one_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  rcases le_or_gt x (-1) with hx1 | hx1
  · have hexp : Real.exp x ≤ 1 := by
      have : Real.exp x ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      simpa using this
    nlinarith
  · have h1 : 0 < 1 - x := by linarith
    have h2 : 1 - x ≤ Real.exp (-x) := by
      linarith [Real.add_one_le_exp (-x)]
    have hexp : Real.exp x = (Real.exp (-x))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hexp]
    have hinv : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ :=
      inv_anti₀ h1 h2
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀' h1]
    have hpoly : (1 - x) * (1 + x + 2 * x ^ 2) = 1 + x ^ 2 * (1 - 2 * x) := by ring
    have hx2 : 0 ≤ 1 - 2 * x := by linarith
    nlinarith [sq_nonneg x]

lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have hsum : ∑ i ∈ Finset.range 3, (2 * x) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (2 * x) :=
    Real.sum_le_exp_of_nonneg (by positivity) 3
  have hpoly : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hs : ∑ i ∈ Finset.range 3, (2 * x) ^ i / (Nat.factorial i : ℝ) =
        1 + 2 * x + 2 * x ^ 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    linarith
  have hexp : Real.exp (-(2 * x)) = (Real.exp (2 * x))⁻¹ := Real.exp_neg (2 * x)
  rw [hexp]
  have hmul : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
    have hpoly2 : (1 - x) * (1 + 2 * x + 2 * x ^ 2) = 1 + x * (1 - 2 * x ^ 2) := by ring
    have : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  have hinv1 : (1 + 2 * x + 2 * x ^ 2)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    linarith
  exact (inv_anti₀ (by positivity) hpoly).trans hinv1

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma one_add_div_pow_le_exp {y : ℝ} (hy : 0 ≤ y) (k : ℕ) (hk : 1 ≤ k) :
    (1 + y / k) ^ k ≤ Real.exp y := by
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 : 1 + y / k ≤ Real.exp (y / k) := by
    linarith [Real.add_one_le_exp (y / k)]
  have h2 : (1 + y / k) ^ k ≤ (Real.exp (y / k)) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (Real.exp (y / k)) ^ k = Real.exp (k * (y / k)) :=
    (Real.exp_nat_mul (y / k) k).symm
  rw [h3, mul_div_cancel₀ _ hkpos.ne'] at h2
  exact h2

lemma exp_neg_half_le_two_thirds : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  calc
    (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    _ = 2 / 3 := by norm_num

def sumL {V : Type} [DecidableEq V] (q : ℕ) : List V → ((V → Fin q) → ℝ) → (V → Fin q) → ℝ
  | [], F, φ => F φ
  | v :: rest, F, φ => ∑ c : Fin q, sumL q rest F (Function.update φ v c)

noncomputable def avgL {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F : (V → Fin q) → ℝ)
    (φ : V → Fin q) : ℝ :=
  sumL q L F φ / (q : ℝ) ^ L.length

lemma sumL_add {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F G : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    sumL q L (fun ψ => F ψ + G ψ) φ = sumL q L F φ + sumL q L G φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons v rest ih =>
    simp only [sumL, ih, Finset.sum_add_distrib]

lemma sumL_sub {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F G : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    sumL q L (fun ψ => F ψ - G ψ) φ = sumL q L F φ - sumL q L G φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons v rest ih =>
    simp only [sumL, ih, Finset.sum_sub_distrib]

lemma sumL_smul {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (a : ℝ) (F : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    sumL q L (fun ψ => a * F ψ) φ = a * sumL q L F φ := by
  induction L generalizing φ with
  | nil => rfl
  | cons v rest ih =>
    simp only [sumL, ih, ← Finset.mul_sum]

lemma sumL_const {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (a : ℝ) (φ : V → Fin q) :
    sumL q L (fun _ => a) φ = a * (q : ℝ) ^ L.length := by
  induction L generalizing φ with
  | nil => simp [sumL]
  | cons v rest ih =>
    simp only [sumL, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      List.length_cons, pow_succ']
    ring

lemma sumL_le_sumL {V : Type} [DecidableEq V] (q : ℕ) (L : List V) {F G : (V → Fin q) → ℝ}
    (h : ∀ ψ, F ψ ≤ G ψ) (φ : V → Fin q) :
    sumL q L F φ ≤ sumL q L G φ := by
  induction L generalizing φ with
  | nil => exact h φ
  | cons v rest ih =>
    exact Finset.sum_le_sum fun c _ => ih (Function.update φ v c)

lemma sumL_nonneg {V : Type} [DecidableEq V] (q : ℕ) (L : List V) {F : (V → Fin q) → ℝ}
    (h : ∀ ψ, 0 ≤ F ψ) (φ : V → Fin q) :
    0 ≤ sumL q L F φ := by
  have := sumL_le_sumL q L h φ
  simpa [sumL_const] using this

lemma sumL_congr_on {V : Type} [DecidableEq V] (q : ℕ) (L : List V) {F G : (V → Fin q) → ℝ}
    (φ : V → Fin q) (h : ∀ ψ, (∀ u ∉ L, ψ u = φ u) → F ψ = G ψ) :
    sumL q L F φ = sumL q L G φ := by
  induction L generalizing φ with
  | nil => exact h φ fun u _ => rfl
  | cons v rest ih =>
    simp only [sumL]
    refine Finset.sum_congr rfl fun c _ => ih (Function.update φ v c) fun ψ hψ => ?_
    refine h ψ fun u hu => ?_
    have hu1 : u ≠ v := fun heq => hu (by simp [heq])
    have hu2 : u ∉ rest := fun hmem => hu (by simp [hmem])
    rw [hψ u hu2, Function.update_of_ne hu1]

lemma sumL_eq_of_eq_outside {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F : (V → Fin q) → ℝ)
    {φ₁ φ₂ : V → Fin q} (h : ∀ u ∉ L, φ₁ u = φ₂ u) :
    sumL q L F φ₁ = sumL q L F φ₂ := by
  induction L generalizing φ₁ φ₂ with
  | nil =>
    have heq : φ₁ = φ₂ := funext fun u => h u (by simp)
    subst heq
    rfl
  | cons v rest ih =>
    simp only [sumL]
    refine Finset.sum_congr rfl fun c _ => ih fun u hu => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [Function.update_of_ne huv, h u (by simp [hu, huv])]

lemma sumL_append {V : Type} [DecidableEq V] (q : ℕ) (L₁ L₂ : List V) (F : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    sumL q (L₁ ++ L₂) F φ = sumL q L₁ (fun ψ => sumL q L₂ F ψ) φ := by
  induction L₁ generalizing φ with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.cons_append, sumL, ih]

lemma sumL_perm {V : Type} [DecidableEq V] (q : ℕ) {L₁ L₂ : List V} (hp : L₁.Perm L₂)
    (F : (V → Fin q) → ℝ) (φ : V → Fin q) :
    sumL q L₁ F φ = sumL q L₂ F φ := by
  induction hp generalizing φ with
  | nil => rfl
  | cons x _ ih =>
    simp only [sumL]
    exact Finset.sum_congr rfl fun c _ => ih _
  | swap x y l =>
    simp only [sumL]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Function.update_comm hxy]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ φ).trans (ih₂ φ)

lemma avgL_nonneg {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q) (L : List V)
    {F : (V → Fin q) → ℝ} (h : ∀ ψ, 0 ≤ F ψ) (φ : V → Fin q) :
    0 ≤ avgL q L F φ :=
  div_nonneg (sumL_nonneg q L h φ) (by positivity)

lemma avgL_le_avgL {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q) (L : List V)
    {F G : (V → Fin q) → ℝ} (h : ∀ ψ, F ψ ≤ G ψ) (φ : V → Fin q) :
    avgL q L F φ ≤ avgL q L G φ :=
  div_le_div_of_nonneg_right (sumL_le_sumL q L h φ) (by positivity)

lemma avgL_add {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F G : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    avgL q L (fun ψ => F ψ + G ψ) φ = avgL q L F φ + avgL q L G φ := by
  simp only [avgL, sumL_add, add_div]

lemma avgL_sub {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F G : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    avgL q L (fun ψ => F ψ - G ψ) φ = avgL q L F φ - avgL q L G φ := by
  simp only [avgL, sumL_sub, sub_div]

lemma avgL_smul {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (a : ℝ) (F : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    avgL q L (fun ψ => a * F ψ) φ = a * avgL q L F φ := by
  simp only [avgL, sumL_smul, mul_div_assoc]

lemma avgL_const {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q) (L : List V) (a : ℝ)
    (φ : V → Fin q) :
    avgL q L (fun _ => a) φ = a := by
  have hpos : (q : ℝ) ^ L.length ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  simp only [avgL, sumL_const, mul_div_cancel_right₀ _ hpos]

lemma avgL_eq_of_eq_outside {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F : (V → Fin q) → ℝ)
    {φ₁ φ₂ : V → Fin q} (h : ∀ u ∉ L, φ₁ u = φ₂ u) :
    avgL q L F φ₁ = avgL q L F φ₂ := by
  simp only [avgL, sumL_eq_of_eq_outside q L F h]

lemma avgL_congr_on {V : Type} [DecidableEq V] (q : ℕ) (L : List V) {F G : (V → Fin q) → ℝ}
    (φ : V → Fin q) (h : ∀ ψ, (∀ u ∉ L, ψ u = φ u) → F ψ = G ψ) :
    avgL q L F φ = avgL q L G φ := by
  simp only [avgL, sumL_congr_on q L φ h]

lemma avgL_perm {V : Type} [DecidableEq V] (q : ℕ) {L₁ L₂ : List V} (hp : L₁.Perm L₂)
    (F : (V → Fin q) → ℝ) (φ : V → Fin q) :
    avgL q L₁ F φ = avgL q L₂ F φ := by
  simp only [avgL, sumL_perm q hp F φ, hp.length_eq]

lemma avgL_append {V : Type} [DecidableEq V] (q : ℕ) (L₁ L₂ : List V) (F : (V → Fin q) → ℝ)
    (φ : V → Fin q) :
    avgL q (L₁ ++ L₂) F φ = avgL q L₁ (fun ψ => avgL q L₂ F ψ) φ := by
  simp only [avgL, sumL_append, List.length_append, pow_add]
  have : ∀ L (G : (V → Fin q) → ℝ) (a : ℝ) ψ, sumL q L (fun x => G x * a) ψ =
      sumL q L G ψ * a := by
    intro L G a ψ
    simp_rw [mul_comm (G _) a]
    rw [sumL_smul, mul_comm]
  simp only [div_eq_mul_inv]
  rw [this L₁ (fun ψ => sumL q L₂ F ψ) ((q : ℝ) ^ L₂.length)⁻¹ φ]
  ring

lemma list_perm_filter {V : Type} (p : V → Bool) (L : List V) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons x
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hx, Bool.not_false, ↓reduceIte]
      exact (ih.cons x).trans List.perm_middle.symm

lemma sumL_invariant {V : Type} [DecidableEq V] (q : ℕ) (L : List V) (F : (V → Fin q) → ℝ)
    (h : ∀ v ∈ L, ∀ ψ c, F (Function.update ψ v c) = F ψ) (φ : V → Fin q) :
    sumL q L F φ = F φ * (q : ℝ) ^ L.length := by
  induction L generalizing φ with
  | nil => simp [sumL]
  | cons v rest ih =>
    simp only [sumL, List.length_cons, pow_succ']
    have hrest : ∀ u ∈ rest, ∀ ψ c, F (Function.update ψ u c) = F ψ :=
      fun u hu => h u (by simp [hu])
    have hv : ∀ c : Fin q, sumL q rest F (Function.update φ v c) =
        F φ * (q : ℝ) ^ rest.length := by
      intro c
      rw [ih hrest (Function.update φ v c), h v (by simp) φ c]
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

lemma avgL_invariant {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q) (L : List V)
    (F : (V → Fin q) → ℝ) (h : ∀ v ∈ L, ∀ ψ c, F (Function.update ψ v c) = F ψ)
    (φ : V → Fin q) :
    avgL q L F φ = F φ := by
  have hpos : (q : ℝ) ^ L.length ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  simp only [avgL, sumL_invariant q L F h φ, mul_div_cancel_right₀ _ hpos]

lemma avgL_split_indep {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q) (L : List V)
    (S : Finset V) (A B : (V → Fin q) → ℝ)
    (hA : ∀ v ∉ S, ∀ ψ c, A (Function.update ψ v c) = A ψ)
    (hB : ∀ v ∈ S, ∀ ψ c, B (Function.update ψ v c) = B ψ)
    (φ : V → Fin q) :
    avgL q L (fun ψ => A ψ * B ψ) φ = avgL q L A φ * avgL q L B φ := by
  let L₁ := L.filter (fun v => decide (v ∈ S))
  let L₂ := L.filter (fun v => !decide (v ∈ S))
  have hp : L.Perm (L₁ ++ L₂) := list_perm_filter (fun v => decide (v ∈ S)) L
  have hB1 : ∀ v ∈ L₁, ∀ ψ c, B (Function.update ψ v c) = B ψ := by
    intro v hv
    simp only [L₁, List.mem_filter, decide_eq_true_eq] at hv
    exact hB v hv.2
  have hA2 : ∀ v ∈ L₂, ∀ ψ c, A (Function.update ψ v c) = A ψ := by
    intro v hv
    simp only [L₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    exact hA v hv.2
  have hLHS : avgL q L (fun ψ => A ψ * B ψ) φ =
      avgL q L₁ A φ * avgL q L₂ B φ := by
    rw [avgL_perm q hp, avgL_append]
    have hinner : ∀ ψ, avgL q L₂ (fun χ => A χ * B χ) ψ = A ψ * avgL q L₂ B ψ := by
      intro ψ
      have hconst : avgL q L₂ (fun χ => A χ * B χ) ψ = avgL q L₂ (fun χ => A ψ * B χ) ψ := by
        refine avgL_congr_on q L₂ ψ fun χ hχ => ?_
        have heq : A χ = A ψ := by
          have : avgL q L₂ A χ = A χ := avgL_invariant q hq L₂ A hA2 χ
          have : avgL q L₂ A ψ = A ψ := avgL_invariant q hq L₂ A hA2 ψ
          rw [avgL_eq_of_eq_outside q L₂ A hχ] at *
          linarith
        rw [heq]
      rw [hconst, avgL_smul]
    simp_rw [hinner]
    have hBout : avgL q L₁ (fun ψ => A ψ * avgL q L₂ B ψ) φ =
        avgL q L₁ (fun ψ => A ψ * avgL q L₂ B φ) φ := by
      refine avgL_congr_on q L₁ φ fun ψ hψ => ?_
      have : avgL q L₂ B ψ = avgL q L₂ B φ := by
        have hp' : ∀ v ∈ L₁, ∀ χ c, avgL q L₂ B (Function.update χ v c) = avgL q L₂ B χ := by
          intro v hv χ c
          have hm := hB1 v hv
          simp only [avgL]
          congr 1
          induction L₂ generalizing χ with
          | nil => exact hm χ c
          | cons w ws ih =>
            simp only [sumL]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hvw : v = w
            · subst hvw
              have heq1 : Function.update (Function.update χ v c) v d = Function.update χ v d := by
                ext x; by_cases hx : x = v <;> simp [Function.update, hx]
              rw [heq1]
            · rw [Function.update_comm hvw]
              exact ih (Function.update χ w d)
        have ha1 := avgL_invariant q hq L₁ (fun χ => avgL q L₂ B χ) hp' ψ
        have ha2 := avgL_invariant q hq L₁ (fun χ => avgL q L₂ B χ) hp' φ
        rw [avgL_eq_of_eq_outside q L₁ _ hψ] at ha1
        linarith
      rw [this]
    rw [hBout]
    simp only [mul_comm (A _) (avgL q L₂ B φ), avgL_smul]
    ring
  have hAeq : avgL q L A φ = avgL q L₁ A φ := by
    rw [avgL_perm q hp, avgL_append]
    simp_rw [avgL_invariant q hq L₂ A hA2]
  have hBeq : avgL q L B φ = avgL q L₂ B φ := by
    rw [avgL_perm q hp, avgL_append]
    refine avgL_invariant q hq L₁ (fun ψ => avgL q L₂ B ψ) (fun v hv ψ c => ?_) φ
    simp only [avgL]
    congr 1
    induction L₂ generalizing ψ with
    | nil => exact hB1 v hv ψ c
    | cons w ws ih =>
      simp only [sumL]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hvw : v = w
      · subst hvw
        have heq1 : Function.update (Function.update ψ v c) v d = Function.update ψ v d := by
          ext x; by_cases hx : x = v <;> simp [Function.update, hx]
        rw [heq1]
      · rw [Function.update_comm hvw]
        exact ih (Function.update ψ w d)
  rw [hLHS, hAeq, hBeq]

lemma mcdiarmid_list {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (F : (V → Fin q) → ℝ) (c : V → ℝ)
    (hc : ∀ v ∈ L, 0 ≤ c v)
    (hlip : ∀ v ∈ L, ∀ ψ a b, |F (Function.update ψ v a) - F (Function.update ψ v b)| ≤ c v)
    (t : ℝ) (ht : ∀ v ∈ L, |t| * c v ≤ 1 / 2) (φ : V → Fin q) :
    avgL q L (fun ψ => Real.exp (t * (F ψ - avgL q L F φ))) φ ≤
      Real.exp (2 * t ^ 2 * ∑ v ∈ L.toFinset, c v ^ 2) := by
  induction L generalizing φ with
  | nil =>
    simp [avgL, sumL]
  | cons v rest ih =>
    have hnd_pair := List.nodup_cons.mp hnd
    have hv_not : v ∉ rest := hnd_pair.1
    have hnd_rest : rest.Nodup := hnd_pair.2
    have hcv : 0 ≤ c v := hc v (by simp)
    have ht_v : |t| * c v ≤ 1 / 2 := ht v (by simp)
    let G : (V → Fin q) → ℝ := fun ψ => avgL q rest F ψ
    let μ := avgL q (v :: rest) F φ
    have hμ : avgL q [v] G φ = μ := by
      simpa [μ, List.singleton_append] using (avgL_append q [v] rest F φ).symm
    have hG_lip : ∀ a b : Fin q, |G (Function.update φ v a) - G (Function.update φ v b)| ≤ c v := by
      intro a b
      have hcomm : ∀ (x : Fin q),
          G (Function.update φ v x) =
            avgL q rest (fun χ => F (Function.update χ v x)) φ := by
        intro x
        simp only [G, avgL]
        congr 1
        clear hμ μ G
        have hw : ∀ (l : List V), v ∉ l → ∀ (ξ : V → Fin q),
            sumL q l F (Function.update ξ v x) =
              sumL q l (fun χ => F (Function.update χ v x)) ξ := by
          intro l hl ξ
          induction l generalizing ξ with
          | nil => rfl
          | cons w ws ihw =>
            have hvw : v ≠ w := fun heq => hl (by simp [heq])
            have hvws : v ∉ ws := fun hmem => hl (by simp [hmem])
            simp only [sumL]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Function.update_comm hvw, ihw hvws (Function.update ξ w d)]
        exact hw rest hv_not φ
      rw [hcomm a, hcomm b, ← avgL_sub]
      calc
        |avgL q rest (fun χ => F (Function.update χ v a) - F (Function.update χ v b)) φ|
          ≤ avgL q rest (fun χ => |F (Function.update χ v a) - F (Function.update χ v b)|) φ := by
              have hle := avgL_le_avgL q hq rest
                (fun χ => le_abs_self (F (Function.update χ v a) - F (Function.update χ v b))) φ
              have hge := avgL_le_avgL q hq rest
                (fun χ => neg_le_abs (F (Function.update χ v a) - F (Function.update χ v b))) φ
              have hneg : avgL q rest
                  (fun χ => -(F (Function.update χ v a) - F (Function.update χ v b))) φ =
                  -avgL q rest
                    (fun χ => F (Function.update χ v a) - F (Function.update χ v b)) φ := by
                have hmul : (fun χ => -(F (Function.update χ v a) - F (Function.update χ v b))) =
                    (fun χ =>
                      (-1 : ℝ) * (F (Function.update χ v a) - F (Function.update χ v b))) := by
                  ext χ; ring
                rw [hmul, avgL_smul]
                ring
              rw [hneg] at hge
              exact abs_le.mpr ⟨by linarith, hle⟩
        _ ≤ avgL q rest (fun _ => c v) φ :=
              avgL_le_avgL q hq rest (fun χ => hlip v (by simp) χ a b) φ
        _ = c v := avgL_const q hq rest (c v) φ
    have hstep1 : ∀ a : Fin q,
        avgL q rest (fun ψ => Real.exp (t * (F ψ - μ))) (Function.update φ v a) ≤
          Real.exp (t * (G (Function.update φ v a) - μ)) *
            Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2) := by
      intro a
      let φa := Function.update φ v a
      have hrewrite : ∀ ψ, Real.exp (t * (F ψ - μ)) =
          Real.exp (t * (G φa - μ)) * Real.exp (t * (F ψ - G φa)) := by
        intro ψ
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hrewrite]
      rw [avgL_smul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact ih hnd_rest (fun u hu => hc u (by simp [hu]))
        (fun u hu => hlip u (by simp [hu])) (fun u hu => ht u (by simp [hu])) φa
    have hsplit : avgL q (v :: rest) (fun ψ => Real.exp (t * (F ψ - μ))) φ =
        avgL q [v] (fun χ => avgL q rest (fun ψ => Real.exp (t * (F ψ - μ))) χ) φ := by
      simpa [List.singleton_append] using
        avgL_append q [v] rest (fun ψ => Real.exp (t * (F ψ - μ))) φ
    have hstep2 : avgL q (v :: rest) (fun ψ => Real.exp (t * (F ψ - μ))) φ ≤
        avgL q [v] (fun χ => Real.exp (t * (G χ - μ))) φ *
          Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2) := by
      rw [hsplit]
      have hqpos : (q : ℝ) ^ 1 = q := pow_one _
      have hsub : avgL q [v] (fun χ => avgL q rest (fun ψ => Real.exp (t * (F ψ - μ))) χ) φ ≤
          avgL q [v] (fun χ => Real.exp (t * (G χ - μ)) *
            Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2)) φ := by
        simp only [avgL, sumL, List.length_singleton, hqpos]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hstep1 a) (by positivity)
      refine hsub.trans_eq ?_
      simp_rw [mul_comm (Real.exp (t * (G _ - μ)))
          (Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2)),
        avgL_smul, mul_comm]
    have hmean0 : avgL q [v] (fun χ => G χ - μ) φ = 0 := by
      rw [avgL_sub, avgL_const q hq, hμ, sub_self]
    have hbound_v : avgL q [v] (fun χ => Real.exp (t * (G χ - μ))) φ ≤
        Real.exp (2 * t ^ 2 * c v ^ 2) := by
      have hpt : ∀ a : Fin q,
          Real.exp (t * (G (Function.update φ v a) - μ)) ≤
            1 + t * (G (Function.update φ v a) - μ) + 2 * (t * c v) ^ 2 := by
        intro a
        have habs_diff : |G (Function.update φ v a) - μ| ≤ c v := by
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          have : G (Function.update φ v a) - μ =
              (∑ b : Fin q, (G (Function.update φ v a) - G (Function.update φ v b))) / (q : ℝ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hqne]
            congr 1
            have hmu : (∑ x : Fin q, G (Function.update φ v x)) / (q : ℝ) = μ := by
              simpa [avgL, sumL] using hμ
            exact hmu.symm
          rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q), div_le_iff₀ (by positivity)]
          calc
            |∑ b : Fin q, (G (Function.update φ v a) - G (Function.update φ v b))|
              ≤ ∑ b : Fin q, |G (Function.update φ v a) - G (Function.update φ v b)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b : Fin q, c v := Finset.sum_le_sum fun b _ => hG_lip a b
            _ = c v * q := by simp [mul_comm]
        have htx : t * (G (Function.update φ v a) - μ) ≤ 1 / 2 := by
          have h1 : |t * (G (Function.update φ v a) - μ)| ≤ |t| * c v := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left habs_diff (abs_nonneg t)
          exact (le_abs_self _).trans (h1.trans ht_v)
        have hsq : (t * (G (Function.update φ v a) - μ)) ^ 2 ≤ (t * c v) ^ 2 := by
          have : |t * (G (Function.update φ v a) - μ)| ≤ |t * c v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hcv]
            exact mul_le_mul_of_nonneg_left habs_diff (abs_nonneg t)
          exact sq_le_sq.mpr (by simpa [abs_mul, abs_of_nonneg hcv] using this)
        have hex := exp_le_one_add_two_sq htx
        nlinarith
      have havg : avgL q [v] (fun χ => Real.exp (t * (G χ - μ))) φ ≤
          avgL q [v] (fun χ => (1 + 2 * (t * c v) ^ 2) + t * (G χ - μ)) φ := by
        simp only [avgL, sumL]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        linarith [hpt a]
      rw [avgL_add, avgL_const q hq, avgL_smul, hmean0, mul_zero, add_zero] at havg
      have hex2 : 1 + 2 * (t * c v) ^ 2 ≤ Real.exp (2 * t ^ 2 * c v ^ 2) := by
        have := Real.add_one_le_exp (2 * t ^ 2 * c v ^ 2)
        linarith
      exact havg.trans hex2
    have hsum_ins : ∑ u ∈ (v :: rest).toFinset, c u ^ 2 =
        c v ^ 2 + ∑ u ∈ rest.toFinset, c u ^ 2 := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hv_not)]
    refine hstep2.trans ?_
    calc
      avgL q [v] (fun χ => Real.exp (t * (G χ - μ))) φ *
          Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2)
        ≤ Real.exp (2 * t ^ 2 * c v ^ 2) *
            Real.exp (2 * t ^ 2 * ∑ u ∈ rest.toFinset, c u ^ 2) :=
            mul_le_mul_of_nonneg_right hbound_v (Real.exp_nonneg _)
      _ = Real.exp (2 * t ^ 2 * ∑ u ∈ (v :: rest).toFinset, c u ^ 2) := by
            rw [← Real.exp_add, hsum_ins]
            ring_nf

lemma mcdiarmid_lower {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (F : (V → Fin q) → ℝ) (c : V → ℝ)
    (hc : ∀ v ∈ L, 0 ≤ c v)
    (hlip : ∀ v ∈ L, ∀ ψ a b, |F (Function.update ψ v a) - F (Function.update ψ v b)| ≤ c v)
    {s σ2 : ℝ} (hs : 0 ≤ s) (hσ2 : 0 < σ2) (hvar : ∑ v ∈ L.toFinset, c v ^ 2 ≤ σ2)
    (hstep : ∀ v ∈ L, (s / (4 * σ2)) * c v ≤ 1 / 2) (φ : V → Fin q) :
    avgL q L (fun ψ => if F ψ ≤ avgL q L F φ - s then (1 : ℝ) else 0) φ ≤
      Real.exp (-s ^ 2 / (8 * σ2)) := by
  let t := -(s / (4 * σ2))
  have htpos : 0 ≤ s / (4 * σ2) := by positivity
  have ht_abs : |t| = s / (4 * σ2) := by
    rw [abs_neg, abs_of_nonneg htpos]
  have hm := mcdiarmid_list q hq L hnd F c hc hlip t
    (fun v hv => by rw [ht_abs]; exact hstep v hv) φ
  have hind : ∀ ψ, (if F ψ ≤ avgL q L F φ - s then (1 : ℝ) else 0) ≤
      Real.exp (-(s ^ 2 / (4 * σ2))) * Real.exp (t * (F ψ - avgL q L F φ)) := by
    intro ψ
    split_ifs with hle
    · rw [← Real.exp_add]
      have harg : 0 ≤ -(s ^ 2 / (4 * σ2)) + t * (F ψ - avgL q L F φ) := by
        have hdiff : s ≤ avgL q L F φ - F ψ := by linarith
        have : s ^ 2 / (4 * σ2) ≤ (s / (4 * σ2)) * (avgL q L F φ - F ψ) := by
          have hsq : s ^ 2 / (4 * σ2) = (s / (4 * σ2)) * s := by ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_left hdiff htpos
        have ht_eq : t * (F ψ - avgL q L F φ) = (s / (4 * σ2)) * (avgL q L F φ - F ψ) := by
          simp only [t]; ring
        linarith
      exact Real.one_le_exp harg
    · positivity
  calc
    avgL q L (fun ψ => if F ψ ≤ avgL q L F φ - s then (1 : ℝ) else 0) φ
      ≤ avgL q L (fun ψ =>
          Real.exp (-(s ^ 2 / (4 * σ2))) * Real.exp (t * (F ψ - avgL q L F φ))) φ :=
          avgL_le_avgL q hq L hind φ
    _ = Real.exp (-(s ^ 2 / (4 * σ2))) *
          avgL q L (fun ψ => Real.exp (t * (F ψ - avgL q L F φ))) φ := avgL_smul _ _ _ _ _
    _ ≤ Real.exp (-(s ^ 2 / (4 * σ2))) * Real.exp (2 * t ^ 2 * ∑ v ∈ L.toFinset, c v ^ 2) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ ≤ Real.exp (-(s ^ 2 / (4 * σ2))) * Real.exp (2 * t ^ 2 * σ2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = Real.exp (-s ^ 2 / (8 * σ2)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [t]
          field_simp
          ring

lemma one_add_sum_le_prod_one_add {ι : Type} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ)
    (hx : ∀ j ∈ R, 0 ≤ x j) :
    1 + ∑ j ∈ R, x j ≤ ∏ j ∈ R, (1 + x j) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : ∀ j ∈ s, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hs0
    calc
      1 + (x a + ∑ j ∈ s, x j) = (1 + ∑ j ∈ s, x j) + x a := by ring
      _ ≤ (1 + ∑ j ∈ s, x j) + x a * (1 + ∑ j ∈ s, x j) := by
            nlinarith
      _ = (1 + x a) * (1 + ∑ j ∈ s, x j) := by ring
      _ ≤ (1 + x a) * ∏ j ∈ s, (1 + x j) :=
            mul_le_mul_of_nonneg_left hih (by linarith)

noncomputable def surv {V ι : Type} [DecidableEq V] {q : ℕ}
    (kills : V → ι → Finset (Fin q)) (L : List V) (j : ι) (φ : V → Fin q) : ℝ :=
  ∏ v ∈ L.toFinset, if φ v ∈ kills v j then (0 : ℝ) else 1

noncomputable def ohProd {V ι : Type} [DecidableEq V] {q : ℕ}
    (R : Finset ι) (u : ℝ) (α : ι → ℝ) (kills : V → ι → Finset (Fin q))
    (L : List V) (φ : V → Fin q) : ℝ :=
  ∏ j ∈ R, (1 + (u - 1) * α j * surv kills L j φ)

lemma surv_bounds {V ι : Type} [DecidableEq V] {q : ℕ}
    (kills : V → ι → Finset (Fin q)) (L : List V) (j : ι) (φ : V → Fin q) :
    0 ≤ surv kills L j φ ∧ surv kills L j φ ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun v _ => by split_ifs <;> norm_num, ?_⟩
  dsimp only [surv]
  induction L.toFinset using Finset.induction_on with
  | empty => simp
  | @insert v s hv ihs =>
    rw [Finset.prod_insert hv]
    have h1 : (if φ v ∈ kills v j then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    have h0 : 0 ≤ ∏ w ∈ s, if φ w ∈ kills w j then (0 : ℝ) else 1 :=
      Finset.prod_nonneg fun w _ => by split_ifs <;> norm_num
    calc
      (if φ v ∈ kills v j then (0 : ℝ) else 1) * ∏ w ∈ s, (if φ w ∈ kills w j then (0 : ℝ) else 1)
        ≤ 1 * ∏ w ∈ s, (if φ w ∈ kills w j then (0 : ℝ) else 1) :=
          mul_le_mul_of_nonneg_right h1 h0
      _ = ∏ w ∈ s, (if φ w ∈ kills w j then (0 : ℝ) else 1) := one_mul _
      _ ≤ 1 := ihs

lemma one_step_onehot {ι : Type} [DecidableEq ι] (q : ℕ) (hq : 0 < q) (R : Finset ι)
    (cset : ι → Finset (Fin q)) (hdisj : ∀ j₁ ∈ R, ∀ j₂ ∈ R, j₁ ≠ j₂ → Disjoint (cset j₁) (cset j₂))
    (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (α : ι → ℝ) (hα : ∀ j ∈ R, 0 ≤ α j ∧ α j ≤ 1)
    (s : ι → ℝ) (hs : ∀ j ∈ R, 0 ≤ s j ∧ s j ≤ 1) :
    (∑ c : Fin q, ∏ j ∈ R,
      (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j)) / (q : ℝ) ≤
      ∏ j ∈ R, (1 + (u - 1) * ((1 - ((cset j).card : ℝ) / q) * α j) * s j) := by
  let a : ι → ℝ := fun j => 1 + (u - 1) * α j * s j
  have ha_pos : ∀ j ∈ R, 0 < a j ∧ a j ≤ 1 := by
    intro j hj
    have hαj := hα j hj
    have hsj := hs j hj
    have hprod : 0 ≤ α j * s j ∧ α j * s j ≤ 1 := by
      refine ⟨mul_nonneg hαj.1 hsj.1, ?_⟩
      calc
        α j * s j ≤ 1 * s j := mul_le_mul_of_nonneg_right hαj.2 hsj.1
        _ = s j := one_mul _
        _ ≤ 1 := hsj.2
    constructor
    · have : (u - 1) * (α j * s j) ≥ (u - 1) * 1 := by nlinarith
      dsimp only [a]; linarith
    · have : (u - 1) * (α j * s j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod.1
      dsimp only [a]; linarith
  let P : ℝ := ∏ j ∈ R, a j
  have hP_pos : 0 < P := Finset.prod_pos fun j hj => (ha_pos j hj).1
  let U := (Finset.univ : Finset (Fin q)).filter (fun c => ∀ j ∈ R, c ∉ cset j)
  let B := R.biUnion cset
  have hpart : Disjoint U B ∧ U ∪ B = Finset.univ := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro c hcU hcB
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hcU
      simp only [B, Finset.mem_biUnion] at hcB
      rcases hcB with ⟨j, hjR, hcj⟩
      exact hcU j hjR hcj
    · ext c
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h : ∀ j ∈ R, c ∉ cset j
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩
      · right
        push Not at h
        exact Finset.mem_biUnion.mpr h
  have hsum_split :
      ∑ c : Fin q, ∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j) =
        (U.card : ℝ) * P +
          ∑ j₀ ∈ R, ((cset j₀).card : ℝ) * ∏ k ∈ R.erase j₀, a k := by
    have h1 : Finset.univ = U ∪ B := hpart.2.symm
    rw [← hpart.2, Finset.sum_union hpart.1]
    have hU : ∑ c ∈ U, ∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j) =
        (U.card : ℝ) * P := by
      have : ∀ c ∈ U,
          (∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j)) = P := by
        intro c hc
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [hc j hj, a, mul_assoc]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ c ∈ B, ∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j) =
        ∑ j₀ ∈ R, ((cset j₀).card : ℝ) * ∏ k ∈ R.erase j₀, a k := by
      have hpwise : (R : Set ι).PairwiseDisjoint cset := fun j₁ hj₁ j₂ hj₂ hne =>
        hdisj j₁ hj₁ j₂ hj₂ hne
      rw [Finset.sum_biUnion hpwise]
      refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
      have hconst : ∀ c ∈ cset j₀,
          (∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j)) =
            ∏ k ∈ R.erase j₀, a k := by
        intro c hcj₀
        rw [← Finset.mul_prod_erase R _ hj₀]
        have hself : 1 + (u - 1) * α j₀ * (if c ∈ cset j₀ then (0 : ℝ) else 1) * s j₀ = 1 := by
          simp [hcj₀]
        rw [hself, one_mul]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hkR : k ∈ R := (Finset.mem_erase.mp hk).2
        have hdis := Finset.disjoint_right.mp (hdisj k hkR j₀ hj₀ hkne) hcj₀
        simp [hdis, a, mul_assoc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hU, hB]
  have hcard_univ : (U.card : ℝ) + ∑ j ∈ R, ((cset j).card : ℝ) = q := by
    have h1 := congr_arg Finset.card hpart.2
    rw [Finset.card_union_of_disjoint hpart.1, Finset.card_univ, Fintype.card_fin] at h1
    have hpwise : (R : Set ι).PairwiseDisjoint cset := fun j₁ hj₁ j₂ hj₂ hne =>
      hdisj j₁ hj₁ j₂ hj₂ hne
    rw [Finset.card_biUnion hpwise] at h1
    exact_mod_cast h1
  let r : ι → ℝ := fun j => ((cset j).card : ℝ) / q
  have hqpos : (0 : ℝ) < q := by positivity
  have hU_ratio : (U.card : ℝ) / q = 1 - ∑ j ∈ R, r j := by
    have : (U.card : ℝ) = q - ∑ j ∈ R, ((cset j).card : ℝ) := by linarith
    rw [this, sub_div, div_self hqpos.ne']
    simp only [r, div_eq_mul_inv, ← Finset.sum_mul]
  have hPj : ∀ j₀ ∈ R, ∏ k ∈ R.erase j₀, a k = P / a j₀ := by
    intro j₀ hj₀
    have ha_ne : a j₀ ≠ 0 := (ha_pos j₀ hj₀).1.ne'
    have hmul : P = a j₀ * ∏ k ∈ R.erase j₀, a k := (Finset.mul_prod_erase R a hj₀).symm
    rw [hmul, mul_div_cancel_left₀ _ ha_ne]
  have hLHS_eq :
      (∑ c : Fin q, ∏ j ∈ R,
        (1 + (u - 1) * α j * (if c ∈ cset j then (0 : ℝ) else 1) * s j)) / (q : ℝ) =
        P * (1 + ∑ j ∈ R, r j * (1 / a j - 1)) := by
    rw [hsum_split, add_div, mul_div_right_comm, hU_ratio]
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    have hterm : ∑ j₀ ∈ R, ((cset j₀).card : ℝ) * (∏ k ∈ R.erase j₀, a k) * (q : ℝ)⁻¹ =
        ∑ j₀ ∈ R, r j₀ * (P / a j₀) := by
      refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
      rw [hPj j₀ hj₀]
      simp only [r, div_eq_mul_inv]
      ring
    rw [hterm]
    have hPsum : ∑ j₀ ∈ R, r j₀ * (P / a j₀) = P * ∑ j₀ ∈ R, r j₀ * (1 / a j₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ => by ring
    rw [hPsum]
    have hRHS_eq : P * (1 + ∑ j ∈ R, r j * (1 / a j - 1)) =
        (1 - ∑ j ∈ R, r j) * P + P * ∑ j ∈ R, r j * (1 / a j) := by
      have hsub : ∑ j ∈ R, r j * (1 / a j - 1) =
          ∑ j ∈ R, r j * (1 / a j) - ∑ j ∈ R, r j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      ring
    simp only [one_div] at hRHS_eq ⊢
    rw [← hRHS_eq]
    simp only [one_mul]
  rw [hLHS_eq]
  have hx0 : ∀ j ∈ R, 0 ≤ r j * (1 / a j - 1) := by
    intro j hj
    have hr0 : 0 ≤ r j := by dsimp [r]; positivity
    have hle1 : a j ≤ 1 := (ha_pos j hj).2
    have hpos1 : 0 < a j := (ha_pos j hj).1
    have : 1 ≤ 1 / a j := one_le_div hpos1 |>.mpr hle1
    exact mul_nonneg hr0 (by linarith)
  have hineq := one_add_sum_le_prod_one_add R (fun j => r j * (1 / a j - 1)) hx0
  have hmul : P * (1 + ∑ j ∈ R, r j * (1 / a j - 1)) ≤
      P * ∏ j ∈ R, (1 + r j * (1 / a j - 1)) :=
    mul_le_mul_of_nonneg_left hineq hP_pos.le
  refine hmul.trans_eq ?_
  dsimp only [P]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have ha_ne : a j ≠ 0 := (ha_pos j hj).1.ne'
  have hstep_alg : a j * (1 + r j * (1 / a j - 1)) = (1 - r j) * a j + r j := by
    field_simp [ha_ne]
    ring
  rw [hstep_alg]
  dsimp only [a, r]
  ring

lemma avgL_ohProd_le {V ι : Type} [DecidableEq V] [DecidableEq ι] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (R : Finset ι)
    (kills : V → ι → Finset (Fin q))
    (hdisj : ∀ v ∈ L, ∀ j₁ ∈ R, ∀ j₂ ∈ R, j₁ ≠ j₂ → Disjoint (kills v j₁) (kills v j₂))
    (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (α : ι → ℝ) (hα : ∀ j ∈ R, 0 ≤ α j ∧ α j ≤ 1)
    (φ : V → Fin q) :
    avgL q L (ohProd R u α kills L) φ ≤
      ∏ j ∈ R, (1 + (u - 1) * α j * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) := by
  induction L generalizing α φ with
  | nil =>
    simp [avgL, sumL, ohProd, surv]
  | cons v rest ih =>
    have hnd_pair := List.nodup_cons.mp hnd
    have hv_not : v ∉ rest := hnd_pair.1
    have hnd_rest : rest.Nodup := hnd_pair.2
    have hperm : (v :: rest).Perm (rest ++ [v]) :=
      List.perm_append_singleton v rest |>.symm
    have hsplit : avgL q (v :: rest) (ohProd R u α kills (v :: rest)) φ =
        avgL q rest (fun ψ => avgL q [v] (ohProd R u α kills (v :: rest)) ψ) φ := by
      rw [avgL_perm q hperm, avgL_append]
    let α' : ι → ℝ := fun j => (1 - ((kills v j).card : ℝ) / q) * α j
    have hα' : ∀ j ∈ R, 0 ≤ α' j ∧ α' j ≤ 1 := by
      intro j hj
      have hcard : (kills v j).card ≤ q := by
        simpa using Finset.card_le_univ (kills v j)
      have hqpos : (0 : ℝ) < q := by positivity
      have hfac0 : 0 ≤ 1 - ((kills v j).card : ℝ) / q := by
        have : ((kills v j).card : ℝ) / q ≤ 1 := by
          rw [div_le_one hqpos]; exact_mod_cast hcard
        linarith
      have hfac1 : 1 - ((kills v j).card : ℝ) / q ≤ 1 := by
        have : 0 ≤ ((kills v j).card : ℝ) / q := by positivity
        linarith
      refine ⟨mul_nonneg hfac0 (hα j hj).1, ?_⟩
      calc
        (1 - ((kills v j).card : ℝ) / q) * α j ≤ 1 * α j :=
          mul_le_mul_of_nonneg_right hfac1 (hα j hj).1
        _ = α j := one_mul _
        _ ≤ 1 := (hα j hj).2
    have hstep : ∀ ψ,
        avgL q [v] (ohProd R u α kills (v :: rest)) ψ ≤ ohProd R u α' kills rest ψ := by
      intro ψ
      simp only [avgL, sumL, List.length_singleton, pow_one]
      have hcongr : ∀ c : Fin q,
          ohProd R u α kills (v :: rest) (Function.update ψ v c) =
            ∏ j ∈ R, (1 + (u - 1) * α j * (if c ∈ kills v j then (0 : ℝ) else 1) *
              surv kills rest j ψ) := by
        intro c
        refine Finset.prod_congr rfl fun j _ => ?_
        have hsurv : surv kills (v :: rest) j (Function.update ψ v c) =
            (if c ∈ kills v j then (0 : ℝ) else 1) * surv kills rest j ψ := by
          simp only [surv, List.toFinset_cons]
          rw [Finset.prod_insert (by simpa using hv_not), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwn : w ≠ v := fun heq => hv_not (by simpa [heq] using hw)
          rw [Function.update_of_ne hwn]
        rw [hsurv]
        ring
      simp_rw [hcongr]
      have hsj : ∀ j ∈ R, 0 ≤ surv kills rest j ψ ∧ surv kills rest j ψ ≤ 1 :=
        fun j _ => surv_bounds kills rest j ψ
      have hone := one_step_onehot q hq R (kills v) (hdisj v (by simp)) u hu0 hu1 α hα
        (fun j => surv kills rest j ψ) hsj
      refine hone.trans_eq ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [α']
    calc
      avgL q (v :: rest) (ohProd R u α kills (v :: rest)) φ
        = avgL q rest (fun ψ => avgL q [v] (ohProd R u α kills (v :: rest)) ψ) φ := hsplit
      _ ≤ avgL q rest (ohProd R u α' kills rest) φ := avgL_le_avgL q hq rest hstep φ
      _ ≤ ∏ j ∈ R, (1 + (u - 1) * α' j *
            ∏ w ∈ rest.toFinset, (1 - ((kills w j).card : ℝ) / q)) :=
            ih hnd_rest (fun w hw => hdisj w (by simp [hw])) α' hα' φ
      _ = ∏ j ∈ R, (1 + (u - 1) * α j *
            ∏ w ∈ (v :: rest).toFinset, (1 - ((kills w j).card : ℝ) / q)) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [List.toFinset_cons, Finset.prod_insert (by simpa using hv_not)]
            dsimp only [α']
            ring

lemma onehot_chernoff {V ι : Type} [DecidableEq V] [DecidableEq ι] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (R : Finset ι)
    (kills : V → ι → Finset (Fin q))
    (hdisj : ∀ v ∈ L, ∀ j₁ ∈ R, ∀ j₂ ∈ R, j₁ ≠ j₂ → Disjoint (kills v j₁) (kills v j₂))
    {μ : ℝ} (hμ : μ ≤ ∑ j ∈ R, ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q))
    (φ : V → Fin q) :
    avgL q L (fun ψ => if ∑ j ∈ R, surv kills L j ψ < 2 then (1 : ℝ) else 0) φ ≤
      Real.exp (1 / 2 - μ / 3) := by
  let u : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hu0 : 0 < u := Real.exp_pos _
  have hu_le : u ≤ 2 / 3 := exp_neg_half_le_two_thirds
  have hu1 : u ≤ 1 := hu_le.trans (by norm_num)
  have hpow : ∀ ψ,
      (if ∑ j ∈ R, surv kills L j ψ < 2 then (1 : ℝ) else 0) ≤
        Real.exp (1 / 2 : ℝ) * ohProd R u (fun _ => 1) kills L ψ := by
    intro ψ
    have hsurv_01 : ∀ j ∈ R, surv kills L j ψ = 0 ∨ surv kills L j ψ = 1 := by
      intro j _
      dsimp only [surv]
      induction L.toFinset using Finset.induction_on with
      | empty => exact Or.inr (by simp)
      | @insert v s hv ihs =>
        rw [Finset.prod_insert hv]
        rcases ihs with h0 | h1
        · exact Or.inl (by simp [h0])
        · rw [h1, mul_one]
          by_cases hc : ψ v ∈ kills v j <;> simp [hc]
    have hoh_eq : ohProd R u (fun _ => 1) kills L ψ =
        Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ R, surv kills L j ψ) := by
      dsimp only [ohProd]
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      rcases hsurv_01 j hj with h0 | h1
      · simp [h0]
      · simp [h1, u]
    rw [hoh_eq, ← Real.exp_add]
    split_ifs with hlt
    · have hsum_le : ∑ j ∈ R, surv kills L j ψ ≤ 1 := by
        have hsame : ∑ j ∈ R, surv kills L j ψ =
            ((R.filter (fun j => surv kills L j ψ = 1)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun j hj => ?_
          rcases hsurv_01 j hj with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hsame] at hlt ⊢
        have hcard : (R.filter (fun j => surv kills L j ψ = 1)).card < 2 := by
          exact_mod_cast hlt
        have hcard1 : (R.filter (fun j => surv kills L j ψ = 1)).card ≤ 1 :=
          Nat.lt_succ_iff.mp hcard
        exact_mod_cast hcard1
      have harg : 0 ≤ (1 / 2 : ℝ) + -(1 / 2 : ℝ) * ∑ j ∈ R, surv kills L j ψ := by linarith
      exact Real.one_le_exp harg
    · positivity
  have havg_oh := avgL_ohProd_le q hq L hnd R kills hdisj u hu0 hu1 (fun _ => 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) φ
  have hprod_le :
      (∏ j ∈ R, (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q))) ≤
        Real.exp (-(1 / 3 : ℝ) *
          ∑ j ∈ R, ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    have hfactor : ∀ j ∈ R,
        0 ≤ (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ∧
          (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ≤
            Real.exp (-(1 / 3 : ℝ) * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) := by
      intro j _
      have hp_nonneg : 0 ≤ ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q) := by
        refine Finset.prod_nonneg fun v _ => ?_
        have hcard : (kills v j).card ≤ q := by simpa using Finset.card_le_univ (kills v j)
        have hqpos : (0 : ℝ) < q := by positivity
        have : ((kills v j).card : ℝ) / q ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hcard)
        linarith
      have hp_le1 : (∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ≤ 1 := by
        induction L.toFinset using Finset.induction_on with
        | empty => simp
        | @insert v s hv ihs =>
          rw [Finset.prod_insert hv]
          have hcard : (kills v j).card ≤ q := by simpa using Finset.card_le_univ (kills v j)
          have hqpos : (0 : ℝ) < q := by positivity
          have hv1 : 1 - ((kills v j).card : ℝ) / q ≤ 1 := by
            have : 0 ≤ ((kills v j).card : ℝ) / q := by positivity
            linarith
          have hs0 : 0 ≤ ∏ w ∈ s, (1 - ((kills w j).card : ℝ) / q) := by
            refine Finset.prod_nonneg fun w _ => ?_
            have hcw : (kills w j).card ≤ q := by simpa using Finset.card_le_univ (kills w j)
            have : ((kills w j).card : ℝ) / q ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hcw)
            linarith
          calc
            (1 - ((kills v j).card : ℝ) / q) * ∏ w ∈ s, (1 - ((kills w j).card : ℝ) / q)
              ≤ 1 * ∏ w ∈ s, (1 - ((kills w j).card : ℝ) / q) :=
                mul_le_mul_of_nonneg_right hv1 hs0
            _ = ∏ w ∈ s, (1 - ((kills w j).card : ℝ) / q) := one_mul _
            _ ≤ 1 := ihs
      have hu_third : u - 1 ≤ -(1 / 3 : ℝ) := by linarith
      have h0 : 0 ≤ 1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q) := by
        nlinarith
      have h1 : 1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q) ≤
          1 + -(1 / 3 : ℝ) * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q) := by
        nlinarith
      exact ⟨h0, h1.trans (by linarith [(Real.add_one_le_exp
        (-(1 / 3 : ℝ) * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)))])⟩
    have hprod_aux : ∀ S : Finset ι, (∀ j ∈ S,
        0 ≤ (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ∧
          (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ≤
            Real.exp (-(1 / 3 : ℝ) * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q))) →
        (∏ j ∈ S, (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q))) ≤
          ∏ j ∈ S, Real.exp (-(1 / 3 : ℝ) *
            ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ihs =>
        intro hS
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_bnd := hS a (Finset.mem_insert_self a s)
        have hs_bnd : ∀ j ∈ s,
            0 ≤ (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ∧
              (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) ≤
                Real.exp (-(1 / 3 : ℝ) * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) :=
          fun j hj => hS j (Finset.mem_insert_of_mem hj)
        have hs_nonneg : 0 ≤ ∏ j ∈ s,
            (1 + (u - 1) * 1 * ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) :=
          Finset.prod_nonneg fun j hj => (hs_bnd j hj).1
        exact mul_le_mul ha_bnd.2 (ihs hs_bnd) hs_nonneg (Real.exp_nonneg _)
    exact hprod_aux R hfactor
  calc
    avgL q L (fun ψ => if ∑ j ∈ R, surv kills L j ψ < 2 then (1 : ℝ) else 0) φ
      ≤ avgL q L (fun ψ => Real.exp (1 / 2 : ℝ) * ohProd R u (fun _ => 1) kills L ψ) φ :=
          avgL_le_avgL q hq L hpow φ
    _ = Real.exp (1 / 2 : ℝ) * avgL q L (ohProd R u (fun _ => 1) kills L) φ :=
          avgL_smul _ _ _ _ _
    _ ≤ Real.exp (1 / 2 : ℝ) *
          Real.exp (-(1 / 3 : ℝ) *
            ∑ j ∈ R, ∏ v ∈ L.toFinset, (1 - ((kills v j).card : ℝ) / q)) :=
          mul_le_mul_of_nonneg_left (havg_oh.trans hprod_le) (Real.exp_nonneg _)
    _ ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ) * μ) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
          linarith
    _ = Real.exp (1 / 2 - μ / 3) := by
          rw [← Real.exp_add]
          congr 1
          ring

lemma lll_symm {V ι : Type} [DecidableEq V] [DecidableEq ι] (q : ℕ) (hq : 0 < q)
    (L : List V) (events : Finset ι)
    (supp : ι → Finset V) (E : ι → (V → Fin q) → Prop) [∀ i, DecidablePred (E i)]
    (hsupp : ∀ i ∈ events, ∀ v ∉ supp i, ∀ ψ c, E i (Function.update ψ v c) ↔ E i ψ)
    (adj : ι → Finset ι)
    (hdisj : ∀ i ∈ events, ∀ j ∈ events, j ∉ insert i (adj i) → Disjoint (supp i) (supp j))
    (d : ℕ) (hdeg : ∀ i ∈ events, (adj i).card ≤ d)
    (p : ℝ) (hp0 : 0 ≤ p) (hprob : ∀ i ∈ events,
      avgL q L (fun ψ => if E i ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤ p)
    (hlll : 4 * p * (d + 1 : ℝ) ≤ 1) :
    ∃ φ : V → Fin q, ∀ i ∈ events, ¬ E i φ := by
  let φ₀ : V → Fin q := fun _ => ⟨0, hq⟩
  let good : Finset ι → (V → Fin q) → Prop := fun F ψ => ∀ j ∈ F, ¬ E j ψ
  let Pgood : Finset ι → ℝ := fun F => avgL q L (fun ψ => if good F ψ then (1 : ℝ) else 0) φ₀
  have hp2 : 2 * p ≤ 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by norm_cast; omega
    nlinarith
  have hmain : ∀ k : ℕ, ∀ F ⊆ events, F.card ≤ k →
      0 < Pgood F ∧
        ∀ i ∈ events, i ∉ F →
          avgL q L (fun ψ => if E i ψ ∧ good F ψ then (1 : ℝ) else 0) φ₀ ≤
            2 * p * Pgood F := by
    intro k
    induction k with
    | zero =>
      intro F hFsub hFk
      have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hFk)
      subst hFe
      refine ⟨?_, ?_⟩
      · simp [Pgood, good, avgL_const q hq]
      · intro i hi _
        have hcongr : (fun ψ => if E i ψ ∧ good ∅ ψ then (1 : ℝ) else 0) =
            (fun ψ => if E i ψ then (1 : ℝ) else 0) := by
          ext ψ; simp [good]
        have heq1 : Pgood ∅ = 1 := by simp [Pgood, good, avgL_const q hq]
        rw [hcongr, heq1, mul_one]
        calc
          avgL q L (fun ψ => if E i ψ then (1 : ℝ) else 0) φ₀ ≤ p := hprob i hi
          _ ≤ 2 * p := by linarith
    | succ k ih =>
      intro F hFsub hFk
      have hposF : 0 < Pgood F := by
        rcases F.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
        · simp [Pgood, good, avgL_const q hq]
        · let F' := F.erase j₀
          have hF'sub : F' ⊆ events := (Finset.erase_subset j₀ F).trans hFsub
          have hF'card : F'.card ≤ k := by
            have h1 : F'.card = F.card - 1 := Finset.card_erase_of_mem hj₀
            have h2 := Finset.card_pos.mpr ⟨j₀, hj₀⟩
            omega
          have hih := ih F' hF'sub hF'card
          have hsplit : avgL q L (fun ψ => if good F' ψ then (1 : ℝ) else 0) φ₀ =
              avgL q L (fun ψ => if good F ψ then (1 : ℝ) else 0) φ₀ +
                avgL q L (fun ψ => if E j₀ ψ ∧ good F' ψ then (1 : ℝ) else 0) φ₀ := by
            rw [← avgL_add]
            congr 1
            ext ψ
            have hiff : good F ψ ↔ ¬ E j₀ ψ ∧ good F' ψ := by
              simp only [good, F', Finset.mem_erase]
              constructor
              · intro h
                exact ⟨h j₀ hj₀, fun x hx => h x hx.2⟩
              · rintro ⟨h1, h2⟩ x hx
                by_cases hxj : x = j₀
                · subst hxj; exact h1
                · exact h2 x ⟨hxj, hx⟩
            by_cases hE : E j₀ ψ <;> by_cases hG : good F' ψ <;> simp [hiff, hE, hG]
          have hbound := hih.2 j₀ (hFsub hj₀) (Finset.notMem_erase j₀ F)
          have hge : (1 - 2 * p) * Pgood F' ≤ Pgood F := by
            dsimp only [Pgood] at hsplit hbound ⊢
            linarith
          have h12p : 0 < 1 - 2 * p := by linarith
          exact (mul_pos h12p hih.1).trans_le hge
      refine ⟨hposF, ?_⟩
      intro i hi hniF
      let F₂ := F.filter (fun j => j ∉ adj i)
      let F₁ := F.filter (fun j => j ∈ adj i)
      have hF₂sub : F₂ ⊆ F := Finset.filter_subset _ _
      have hsuppA : ∀ v ∉ supp i, ∀ ψ c,
          (if E i (Function.update ψ v c) then (1 : ℝ) else 0) =
            (if E i ψ then (1 : ℝ) else 0) := by
        intro v hv ψ c
        simp [hsupp i hi v hv ψ c]
      have hsuppB : ∀ v ∈ supp i, ∀ ψ c,
          (if good F₂ (Function.update ψ v c) then (1 : ℝ) else 0) =
            (if good F₂ ψ then (1 : ℝ) else 0) := by
        intro v hv ψ c
        have heqv : good F₂ (Function.update ψ v c) ↔ good F₂ ψ := by
          refine forall₂_congr fun j hj => ?_
          have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
          have hjnot : j ∉ adj i := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ i := fun heq => hniF (by simpa [heq] using hjF)
          have hnot_ins : j ∉ insert i (adj i) := by simp [hjne, hjnot]
          have hdj := hdisj i hi j (hFsub hjF) hnot_ins
          have hvnot : v ∉ supp j := Finset.disjoint_left.mp hdj hv
          rw [hsupp j (hFsub hjF) v hvnot ψ c]
        simp [heqv]
      have hindep :
          avgL q L (fun ψ => if E i ψ ∧ good F₂ ψ then (1 : ℝ) else 0) φ₀ =
            avgL q L (fun ψ => if E i ψ then (1 : ℝ) else 0) φ₀ * Pgood F₂ := by
        have hmul : (fun ψ => if E i ψ ∧ good F₂ ψ then (1 : ℝ) else 0) =
            (fun ψ => (if E i ψ then (1 : ℝ) else 0) * (if good F₂ ψ then (1 : ℝ) else 0)) := by
          ext ψ
          by_cases h1 : E i ψ <;> by_cases h2 : good F₂ ψ <;> simp [h1, h2]
        rw [hmul]
        exact avgL_split_indep q hq L (supp i) _ _ hsuppA hsuppB φ₀
      have hmono : avgL q L (fun ψ => if E i ψ ∧ good F ψ then (1 : ℝ) else 0) φ₀ ≤
          avgL q L (fun ψ => if E i ψ ∧ good F₂ ψ then (1 : ℝ) else 0) φ₀ := by
        refine avgL_le_avgL q hq L (fun ψ => ?_) φ₀
        by_cases h1 : E i ψ <;> by_cases h2 : good F ψ
        · have h3 : good F₂ ψ := fun j hj => h2 j (hF₂sub hj)
          simp [h1, h2, h3]
        · simp [h1, h2]; split_ifs <;> norm_num
        · simp [h1]
        · simp [h1]
      have hPF₂_le : Pgood F₂ ≤ 2 * Pgood F := by
        have hchain : ∀ (S : Finset ι), S ⊆ F₁ →
            (1 - 2 * p * S.card) * Pgood F₂ ≤ Pgood (F₂ ∪ S) := by
          intro S hSsub
          induction S using Finset.induction_on with
          | empty =>
            simp
          | @insert a T ha ihT =>
            have hTsub : T ⊆ F₁ := (Finset.subset_insert a T).trans hSsub
            have hIH := ihT hTsub
            let H := F₂ ∪ T
            have haF₁ : a ∈ F₁ := hSsub (Finset.mem_insert_self a T)
            have haF : a ∈ F := (Finset.mem_filter.mp haF₁).1
            have haadj : a ∈ adj i := (Finset.mem_filter.mp haF₁).2
            have ha_not_H : a ∉ H := by
              intro hmem
              rcases Finset.mem_union.mp hmem with hF₂ | hT
              · exact (Finset.mem_filter.mp hF₂).2 haadj
              · exact ha hT
            have hHsub : H ⊆ F := Finset.union_subset hF₂sub
              (hTsub.trans (Finset.filter_subset _ _))
            have hH_ssub : H ⊂ F := Finset.ssubset_iff_of_subset hHsub |>.mpr ⟨a, haF, ha_not_H⟩
            have hHcard : H.card ≤ k := by
              have := Finset.card_lt_card hH_ssub
              omega
            have hihH := ih H (hHsub.trans hFsub) hHcard
            have hstepH : (1 - 2 * p) * Pgood H ≤ Pgood (insert a H) := by
              have hsplitH : Pgood H = Pgood (insert a H) +
                  avgL q L (fun ψ => if E a ψ ∧ good H ψ then (1 : ℝ) else 0) φ₀ := by
                dsimp only [Pgood]
                rw [← avgL_add]
                congr 1
                ext ψ
                have hiff : good (insert a H) ψ ↔ ¬ E a ψ ∧ good H ψ := by
                  simp only [good, Finset.mem_insert]
                  constructor
                  · intro h; exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
                  · rintro ⟨h1, h2⟩ x (rfl | hx); exact h1; exact h2 x hx
                by_cases hEa : E a ψ <;> by_cases hGH : good H ψ <;> simp [hiff, hEa, hGH]
              have hbH := hihH.2 a (hFsub haF) ha_not_H
              linarith
            have hcard_ins : ((insert a T).card : ℝ) = (T.card : ℝ) + 1 := by
              rw [Finset.card_insert_of_notMem ha]; push_cast; ring
            have h12p : 0 ≤ 1 - 2 * p := by linarith
            have hPF2_pos : 0 ≤ Pgood F₂ :=
              avgL_nonneg q hq L (fun ψ => by split_ifs <;> norm_num) φ₀
            have hins_eq : F₂ ∪ insert a T = insert a H := by
              ext x; simp [H, or_comm]
            rw [hins_eq, hcard_ins]
            have hbern : 1 - 2 * p * ((T.card : ℝ) + 1) ≤ (1 - 2 * p) * (1 - 2 * p * T.card) := by
              have : (1 - 2 * p) * (1 - 2 * p * T.card) - (1 - 2 * p * ((T.card : ℝ) + 1)) =
                  4 * p ^ 2 * T.card := by ring
              nlinarith [sq_nonneg p]
            calc
              (1 - 2 * p * ((T.card : ℝ) + 1)) * Pgood F₂
                ≤ ((1 - 2 * p) * (1 - 2 * p * T.card)) * Pgood F₂ :=
                    mul_le_mul_of_nonneg_right hbern hPF2_pos
              _ = (1 - 2 * p) * ((1 - 2 * p * T.card) * Pgood F₂) := by ring
              _ ≤ (1 - 2 * p) * Pgood H := mul_le_mul_of_nonneg_left hIH h12p
              _ ≤ Pgood (insert a H) := hstepH
        have hF₂₁ : F₂ ∪ F₁ = F := by
          ext x; simp only [F₂, F₁, Finset.mem_union, Finset.mem_filter]
          tauto
        have hbound_all := hchain F₁ Subset.rfl
        rw [hF₂₁] at hbound_all
        have hF₁_card : (F₁.card : ℝ) ≤ d := by
          have : F₁ ⊆ adj i := fun x hx => (Finset.mem_filter.mp hx).2
          have hcle := (Finset.card_le_card this).trans (hdeg i hi)
          exact_mod_cast hcle
        have hhalf : 1 / 2 ≤ 1 - 2 * p * F₁.card := by
          have h1 : 2 * p * F₁.card ≤ 2 * p * d :=
            mul_le_mul_of_nonneg_left hF₁_card (by positivity)
          nlinarith
        have hPF2_nn : 0 ≤ Pgood F₂ := avgL_nonneg q hq L (fun ψ => by split_ifs <;> norm_num) φ₀
        calc
          Pgood F₂ = 2 * ((1 / 2) * Pgood F₂) := by ring
          _ ≤ 2 * ((1 - 2 * p * F₁.card) * Pgood F₂) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hhalf hPF2_nn) (by norm_num)
          _ ≤ 2 * Pgood F := by linarith
      calc
        avgL q L (fun ψ => if E i ψ ∧ good F ψ then (1 : ℝ) else 0) φ₀
          ≤ avgL q L (fun ψ => if E i ψ ∧ good F₂ ψ then (1 : ℝ) else 0) φ₀ := hmono
        _ = avgL q L (fun ψ => if E i ψ then (1 : ℝ) else 0) φ₀ * Pgood F₂ := hindep
        _ ≤ p * Pgood F₂ := by
              have hPF2_nn : 0 ≤ Pgood F₂ :=
                avgL_nonneg q hq L (fun ψ => by split_ifs <;> norm_num) φ₀
              exact mul_le_mul_of_nonneg_right (hprob i hi) hPF2_nn
        _ ≤ p * (2 * Pgood F) := mul_le_mul_of_nonneg_left hPF₂_le hp0
        _ = 2 * p * Pgood F := by ring
  have hpos_all := (hmain events.card events Subset.rfl le_rfl).1
  by_contra hnone
  push Not at hnone
  have hzero : Pgood events = 0 := by
    have : (fun ψ => if good events ψ then (1 : ℝ) else 0) = fun _ => 0 := by
      ext ψ
      rcases hnone ψ with ⟨i, hi, hEi⟩
      have : ¬ good events ψ := fun hg => hg i hi hEi
      simp [this]
    simp only [Pgood, this, avgL_const q hq]
  linarith

lemma mem_neighborFinset_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} : v ∈ G.neighborFinset u ↔ G.Adj u v :=
  SimpleGraph.mem_neighborFinset G u v

def ProperOn {V : Type} (G : SimpleGraph V) (S : Finset V) {k : ℕ} (col : V → Fin k) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

def DegenerateOrder {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : List V → Prop
  | [] => True
  | v :: rest => (G.neighborFinset v ∩ (S ∪ rest.toFinset)).card < k ∧ DegenerateOrder G k S rest

lemma greedy_extend_list {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (rem : List V)
    (hnd : rem.Nodup) (hdisj : Disjoint S rem.toFinset)
    (c₀ : V → Fin k) (hc₀ : ProperOn G S c₀) (hdeg : DegenerateOrder G k S rem) :
    ∃ col : V → Fin k, ProperOn G (S ∪ rem.toFinset) col ∧ ∀ u ∈ S, col u = c₀ u := by
  induction rem with
  | nil =>
    exact ⟨c₀, by simpa using hc₀, fun u _ => rfl⟩
  | cons v rest ih =>
    have hndp := List.nodup_cons.mp hnd
    have hv_not_rest : v ∉ rest := hndp.1
    have hnd_rest : rest.Nodup := hndp.2
    have hdisj_rest : Disjoint S rest.toFinset := by
      refine Finset.disjoint_right.mpr fun w hw => ?_
      exact Finset.disjoint_right.mp hdisj (by simp [hw])
    have hv_not_S : v ∉ S := fun hvS => Finset.disjoint_left.mp hdisj hvS (by simp)
    rcases hdeg with ⟨hcard_v, hdeg_rest⟩
    rcases ih hnd_rest hdisj_rest hdeg_rest with ⟨col₁, hprop₁, heq₁⟩
    let used := (G.neighborFinset v ∩ (S ∪ rest.toFinset)).image col₁
    have hused_card : used.card < k := (Finset.card_image_le).trans_lt hcard_v
    have hdiff : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := (Finset.card_le_card hsub)
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rcases hdiff with ⟨cv, hcv⟩
    have hcv_not_used : cv ∉ used := (Finset.mem_sdiff.mp hcv).2
    let col₂ := Function.update col₁ v cv
    refine ⟨col₂, ?_, ?_⟩
    · intro a ha b hb hadj
      have ha' : a = v ∨ a ∈ S ∪ rest.toFinset := by
        simpa [List.toFinset_cons] using ha
      have hb' : b = v ∨ b ∈ S ∪ rest.toFinset := by
        simpa [List.toFinset_cons] using hb
      have hne_v : ∀ x ∈ S ∪ rest.toFinset, x ≠ v := by
        intro x hx heq
        subst heq
        rcases Finset.mem_union.mp hx with hxS | hxR
        · exact hv_not_S hxS
        · exact hv_not_rest (by simpa using hxR)
      rcases ha' with rfl | haS <;> rcases hb' with rfl | hbS
      · exact False.elim (G.ne_of_adj hadj rfl)
      · have hbne : b ≠ a := hne_v b hbS
        dsimp only [col₂]
        rw [Function.update_self, Function.update_of_ne hbne]
        intro heqc
        apply hcv_not_used
        exact Finset.mem_image.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hbS⟩, heqc.symm⟩
      · have hane : a ≠ b := hne_v a haS
        dsimp only [col₂]
        rw [Function.update_self, Function.update_of_ne hane]
        intro heqc
        apply hcv_not_used
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj.symm, haS⟩, heqc⟩
      · dsimp only [col₂]
        rw [Function.update_of_ne (hne_v a haS), Function.update_of_ne (hne_v b hbS)]
        exact hprop₁ a haS b hbS hadj
    · intro u hu
      have hunv : u ≠ v := fun heq => hv_not_S (heq ▸ hu)
      dsimp only [col₂]
      rw [Function.update_of_ne hunv, heq₁ u hu]

lemma colorable_of_maxDegree_lt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree < k) : G.Colorable k := by
  let L := (Finset.univ : Finset V).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have hdeg : DegenerateOrder G k ∅ L := by
    have hgen : ∀ l : List V, DegenerateOrder G k ∅ l := by
      intro l
      induction l with
      | nil => trivial
      | cons v rest ih =>
        refine ⟨?_, ih⟩
        calc
          (G.neighborFinset v ∩ (∅ ∪ rest.toFinset)).card ≤ (G.neighborFinset v).card :=
            Finset.card_le_card Finset.inter_subset_left
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ G.maxDegree := G.degree_le_maxDegree v
          _ < k := hk
    exact hgen L
  rcases greedy_extend_list G k ∅ L hnd (Finset.disjoint_empty_left _) (fun _ => ⟨0, by omega⟩)
    (fun _ h => by simp at h) hdeg with ⟨col, hprop, _⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj => ?_⟩
  exact hprop u (by simp [L]) v (by simp [L]) hadj

lemma colorable_of_properOn_univ {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (col : V → Fin k) (h : ProperOn G Finset.univ col) : G.Colorable k :=
  ⟨SimpleGraph.Coloring.mk col fun {u v} hadj => h u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩

def PartialColoring {V : Type} (G : SimpleGraph V) (k : ℕ) (pcol : V → Option (Fin k)) : Prop :=
  ∀ u v, G.Adj u v → ∀ c : Fin k, pcol u = some c → pcol v = some c → False

def unconflict {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (φ : V → Fin k) (v : V) : Option (Fin k) :=
  if ∃ w ∈ G.neighborFinset v, φ w = φ v then none else some (φ v)

lemma unconflict_partial {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (φ : V → Fin k) :
    PartialColoring G k (unconflict G φ) := by
  intro u v hadj c hu hv
  by_cases h1 : ∃ w ∈ G.neighborFinset u, φ w = φ u
  · simp only [unconflict, h1, ↓reduceIte] at hu; cases hu
  · by_cases h2 : ∃ w ∈ G.neighborFinset v, φ w = φ v
    · simp only [unconflict, h2, ↓reduceIte] at hv; cases hv
    · simp only [unconflict, h1, h2, ↓reduceIte, Option.some.injEq] at hu hv
      exact h1 ⟨v, (mem_neighborFinset_iff G).mpr hadj, hv.trans hu.symm⟩

lemma unconflict_eq_none_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (φ : V → Fin k) (v : V) :
    unconflict G φ v = none ↔ ∃ w ∈ G.neighborFinset v, φ w = φ v := by
  by_cases h : ∃ w ∈ G.neighborFinset v, φ w = φ v <;>
    simp only [unconflict, h, ↓reduceIte, reduceCtorEq]

lemma unconflict_eq_some_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (φ : V → Fin k) (v : V) (c : Fin k) :
    unconflict G φ v = some c ↔ c = φ v ∧ ∀ w ∈ G.neighborFinset v, φ w ≠ φ v := by
  by_cases h : ∃ w ∈ G.neighborFinset v, φ w = φ v
  · simp only [unconflict, h, ↓reduceIte]
    constructor
    · intro h0; cases h0
    · intro hn
      obtain ⟨w, hw, heq⟩ := h
      exact absurd heq (hn.2 w hw)
  · simp only [unconflict, h, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hc
      refine ⟨hc.symm, fun w hw => ?_⟩
      push Not at h
      exact h w hw
    · rintro ⟨hc, _⟩; exact hc.symm

lemma hall_extend_clique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Finset V) (_hk : G.IsClique K) {q : ℕ}
    (f : {v : V // v ∉ K} → Fin q)
    (hf : ∀ (u v : {v : V // v ∉ K}), G.Adj u.1 v.1 → f u ≠ f v)
    (hhall : ∀ S ⊆ K, S.card ≤ (S.biUnion fun v => Finset.univ.filter fun c : Fin q =>
      ∀ w ∈ G.neighborFinset v, ∀ hw : w ∉ K, f ⟨w, hw⟩ ≠ c).card) :
    G.Colorable q := by
  let L : {v : V // v ∈ K} → Finset (Fin q) := fun v =>
    Finset.univ.filter fun c : Fin q =>
      ∀ w ∈ G.neighborFinset v.1, ∀ hw : w ∉ K, f ⟨w, hw⟩ ≠ c
  have hcond : ∀ s : Finset {v : V // v ∈ K}, s.card ≤ (s.biUnion L).card := by
    intro s
    let S := s.image Subtype.val
    have hS : S ⊆ K := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hscard : S.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
    have hbueq : s.biUnion L = S.biUnion fun v => Finset.univ.filter fun c : Fin q =>
        ∀ w ∈ G.neighborFinset v, ∀ hw : w ∉ K, f ⟨w, hw⟩ ≠ c := by
      ext c
      simp only [Finset.mem_biUnion, S, Finset.mem_image, L]
      constructor
      · rintro ⟨v, hv, hc⟩
        exact ⟨v.1, ⟨v, hv, rfl⟩, hc⟩
      · rintro ⟨v, ⟨u, hu, rfl⟩, hc⟩
        exact ⟨u, hu, hc⟩
    rw [← hscard, hbueq]
    exact hhall S hS
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hcond with ⟨g, hginj, hgmem⟩
  let col : V → Fin q := fun v => if hv : v ∈ K then g ⟨v, hv⟩ else f ⟨v, hv⟩
  refine colorable_of_properOn_univ G col fun u _ v _ hadj => ?_
  dsimp only [col]
  split_ifs with hu hv hv
  · intro heq
    have hs : (⟨u, hu⟩ : {x : V // x ∈ K}) = ⟨v, hv⟩ := hginj heq
    exact G.ne_of_adj hadj (congrArg Subtype.val hs)
  · have hmem := Finset.mem_filter.mp (hgmem ⟨u, hu⟩)
    exact (hmem.2 v ((mem_neighborFinset_iff G).mpr hadj) hv).symm
  · have hmem := Finset.mem_filter.mp (hgmem ⟨v, hv⟩)
    exact hmem.2 u ((mem_neighborFinset_iff G).mpr hadj.symm) hu
  · exact hf ⟨u, hu⟩ ⟨v, hv⟩ hadj

def addEdge {V : Type} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (a ≠ b ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with hG | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact G.ne_of_adj hG rfl
    · exact hne rfl
    · exact hne rfl⟩

instance addEdge_decRel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) : DecidableRel (addEdge G a b).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma addEdge_degree_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b x : V) :
    (addEdge G a b).degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hxab
  · have hsub : (addEdge G a b).neighborFinset x ⊆
        insert (if x = a then b else a) (G.neighborFinset x) := by
      intro y hy
      rw [mem_neighborFinset_iff] at hy
      rcases hy with hG | ⟨hne, ⟨hx, hy'⟩ | ⟨hx, hy'⟩⟩
      · exact Finset.mem_insert_of_mem ((mem_neighborFinset_iff G).mpr hG)
      · rw [hx, hy']; simp
      · rw [hx, hy']
        by_cases hba : b = a
        · exact absurd hba.symm hne
        · simp [hba]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [add_zero]
    have heq : (addEdge G a b).neighborFinset x = G.neighborFinset x := by
      ext y
      rw [mem_neighborFinset_iff, mem_neighborFinset_iff]
      dsimp only [addEdge]
      constructor
      · rintro (hG | ⟨_, ⟨hx, _⟩ | ⟨hx, _⟩⟩)
        · exact hG
        · exact absurd (Or.inl hx) hxab
        · exact absurd (Or.inr hx) hxab
      · exact Or.inl
    rw [heq]

def contractGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (S : V → Finset V) : SimpleGraph {v : V // v ∉ D} where
  Adj x y := x ≠ y ∧ ∃ a ∈ S x.1, ∃ b ∈ S y.1, G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨a, ha, b, hb, hadj⟩; exact ⟨b, hb, a, ha, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance contractGraph_decRel {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (S : V → Finset V) :
    DecidableRel (contractGraph G D S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ a ∈ _, ∃ b ∈ _, G.Adj a b))

lemma walk_tail_exit_cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (c : V) (hcA : c ∉ A)
    (hclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ insert c A)
    {y v : V} (hy : y ∈ A) (hv : v ∉ A) (q : G.Walk y v) :
    ∃ p : G.Walk c v, p.length < q.length := by
  induction q with
  | nil => exact absurd hy hv
  | @cons a b d hab q' ih =>
    by_cases hbA : b ∈ A
    · rcases ih hbA hv with ⟨p, hlen⟩
      exact ⟨p, Nat.lt_trans hlen (by simp)⟩
    · have hmem := hclosed a hy b hab
      rcases Finset.mem_insert.mp hmem with rfl | hb'
      · exact ⟨q', by simp⟩
      · exact absurd hb' hbA

lemma walk_avoid_closed_comp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (c : V) (hcA : c ∉ A)
    (hclosed : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ insert c A)
    {u v : V} (hu : u ∉ A) (hv : v ∉ A) (p : G.Walk u v) :
    (G.induce {w : V | w ∉ A}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  suffices h : ∀ n : ℕ, ∀ (x : V) (hx : x ∉ A) (q : G.Walk x v),
      q.length ≤ n → (G.induce {w : V | w ∉ A}).Reachable ⟨x, hx⟩ ⟨v, hv⟩ from
    h p.length u hu p le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx q hq
    have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero hq
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hq0
  | succ n ih =>
    intro x hx q hq
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ y _ hxy q_tail =>
      by_cases hy : y ∈ A
      · have hxc : x = c := by
          rcases Finset.mem_insert.mp (hclosed y hy x hxy.symm) with rfl | hxA
          · rfl
          · exact absurd hxA hx
        subst hxc
        rcases walk_tail_exit_cut G A x hcA hclosed hy hv q_tail with ⟨q', hq'⟩
        have hlen : q'.length ≤ n := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
        exact ih x hcA q' hlen
      · have hadj : (G.induce {w : V | w ∉ A}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
        have hlen : q_tail.length ≤ n := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
        exact (SimpleGraph.Adj.reachable hadj).trans (ih y hy q_tail hlen)

lemma induce_maxDegree_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Set V) [Fintype ↥P] [DecidableEq ↥P]
    [DecidableRel (G.induce P).Adj] :
    (G.induce P).maxDegree ≤ G.maxDegree := by
  by_cases hne : Nonempty {v : V // v ∈ P}
  · obtain ⟨v, hv⟩ := (G.induce P).exists_maximal_degree_vertex
    rw [hv]
    have hcard : ((G.induce P).neighborFinset v).card ≤ (G.neighborFinset v.1).card := by
      have hinj : ((G.induce P).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        exact (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff (G.induce P)).mp hu)
      rw [← Finset.card_image_of_injective _ Subtype.coe_injective]
      exact Finset.card_le_card hinj
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (G.degree_le_maxDegree v.1)
  · have h0 : (G.induce P).maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext ⟨u, hu⟩ ⟨v, hv⟩
      exact absurd ⟨u, hu⟩ hne
    omega

lemma induce_cliqueFree {V : Type} (G : SimpleGraph V) (P : Set V) {k : ℕ}
    (hk : G.CliqueFree k) : (G.induce P).CliqueFree k := by
  intro s hs
  classical
  have hinj : Function.Injective (Subtype.val : {v : V // v ∈ P} → V) := Subtype.coe_injective
  have hcl : G.IsNClique k (s.image Subtype.val) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have hne' : a' ≠ b' := fun heq => hab (congrArg Subtype.val heq)
      exact hs.1 ha' hb' hne'
    · rw [Finset.card_image_of_injective s hinj, hs.2]
  exact hk (s.image Subtype.val) hcl

lemma card_image_lt_of_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (heq : f a = f b) : (s.image f).card < s.card := by
  have him : s.image f = (s.erase b).image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxb : x = b
      · subst hxb; exact ⟨a, ⟨hne, ha⟩, heq⟩
      · exact ⟨x, ⟨hxb, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.2, rfl⟩
  rw [him]
  have hcard1 : ((s.erase b).image f).card ≤ (s.erase b).card := Finset.card_image_le
  have hcard2 : (s.erase b).card < s.card := Finset.card_erase_lt_of_mem hb
  omega

def bfsReach {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) : ℕ → Finset V
  | 0 => {z}
  | k + 1 => bfsReach G z k ∪ (bfsReach G z k).biUnion (fun v => G.neighborFinset v)

lemma bfsReach_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (k : ℕ) : bfsReach G z k ⊆ bfsReach G z (k + 1) := by
  simp only [bfsReach]; exact Finset.subset_union_left

lemma mem_bfsReach_zero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (k : ℕ) : z ∈ bfsReach G z k := by
  induction k with
  | zero => simp [bfsReach]
  | succ m ih => exact bfsReach_mono G z m ih

lemma mem_bfsReach_of_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (z v : V) :
    ∃ k, k ≤ Fintype.card V ∧ v ∈ bfsReach G z k := by
  have hstab : ∃ k ≤ Fintype.card V, bfsReach G z (k + 1) = bfsReach G z k := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k ≤ Fintype.card V + 1, k ≤ (bfsReach G z k).card := by
      intro k hk
      induction k with
      | zero => simp [bfsReach]
      | succ k ih =>
        have hlt_k : k ≤ Fintype.card V := by omega
        have hsub : bfsReach G z k ⊂ bfsReach G z (k + 1) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨bfsReach_mono G z k, ?_⟩
          exact fun heq => hnone k hlt_k heq.symm
        have hc := Finset.card_lt_card hsub
        have ihk := ih (by omega)
        omega
    have hc_univ := hlt (Fintype.card V + 1) le_rfl
    have hle := Finset.card_le_univ (bfsReach G z (Fintype.card V + 1))
    omega
  rcases hstab with ⟨k, hk, hfix⟩
  refine ⟨k, hk, ?_⟩
  rcases hconn z v with ⟨p⟩
  have hsub : ∀ {a b : V}, G.Walk a b → a ∈ bfsReach G z k → b ∈ bfsReach G z k := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      refine ih ?_
      rw [← hfix, bfsReach]
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, ha, (mem_neighborFinset_iff G).mpr hxy⟩)
  exact hsub p (mem_bfsReach_zero G z k)

lemma flatMap_buckets_nodup_mem {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ)
    (M : ℕ) (hf : ∀ x : α, f x < M) :
    let L := (List.range M).flatMap fun k => (Finset.univ.filter fun x : α => f x = k).toList
    L.Nodup ∧ (∀ x : α, x ∈ L) ∧ L.Pairwise (fun a b => f a ≤ f b) := by
  have hgen : ∀ n : ℕ,
      let L := (List.range n).flatMap fun k => (Finset.univ.filter fun x : α => f x = k).toList
      L.Nodup ∧ (∀ x : α, x ∈ L ↔ f x < n) ∧ L.Pairwise (fun a b => f a ≤ f b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (List.range (n + 1)).flatMap
          (fun k => (Finset.univ.filter fun x : α => f x = k).toList) =
          (List.range n).flatMap (fun k => (Finset.univ.filter fun x : α => f x = k).toList) ++
          (Finset.univ.filter fun x : α => f x = n).toList := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsplit]
      let L₁ := (List.range n).flatMap fun k => (Finset.univ.filter fun x : α => f x = k).toList
      let L₂ := (Finset.univ.filter fun x : α => f x = n).toList
      rcases ih with ⟨hnd₁, hmem₁, hpw₁⟩
      have hdisj : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := by
        intro a ha b hb heq
        subst heq
        have hxlt := (hmem₁ a).mp ha
        have hxeq : f a = n := by simpa [L₂] using (Finset.mem_toList.mp hb)
        omega
      refine ⟨List.nodup_append.mpr ⟨hnd₁, Finset.nodup_toList _, hdisj⟩, ?_, ?_⟩
      · intro x
        simp only [List.mem_append]
        constructor
        · rintro (h1 | h2)
          · exact Nat.lt_succ_of_lt ((hmem₁ x).mp h1)
          · have hxeq : f x = n := by simpa [L₂] using (Finset.mem_toList.mp h2)
            omega
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact Or.inl ((hmem₁ x).mpr h1)
          · exact Or.inr (Finset.mem_toList.mpr (by simp))
      · refine List.pairwise_append.mpr ⟨hpw₁, ?_, ?_⟩
        · rw [List.pairwise_iff_forall_sublist]
          intro a b hab
          have ha : a ∈ L₂ := hab.subset (by simp)
          have hb : b ∈ L₂ := hab.subset (by simp)
          have hfa : f a = n := by simpa [L₂] using Finset.mem_toList.mp ha
          have hfb : f b = n := by simpa [L₂] using Finset.mem_toList.mp hb
          omega
        · intro a ha b hb
          have hfa : f a < n := (hmem₁ a).mp ha
          have hfb : f b = n := by simpa [L₂] using Finset.mem_toList.mp hb
          omega
  rcases hgen M with ⟨h1, h2, h3⟩
  exact ⟨h1, fun x => (h2 x).mpr (hf x), h3⟩

lemma brooks_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) (hnotcol : ¬ G.Colorable Δ)
    (hsub : ∀ S : Finset V, S.card < Fintype.card V → (G.induce {v | v ∈ S}).Colorable Δ) :
    ∀ v : V, G.degree v = Δ := by
  intro v
  have hle : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans hmax
  by_contra hne
  have hlt : G.degree v < Δ := lt_of_le_of_ne hle hne
  let S := (Finset.univ : Finset V).erase v
  have hScard : S.card < Fintype.card V := by
    simpa [S] using Finset.card_erase_lt_of_mem (Finset.mem_univ v)
  rcases hsub S hScard with ⟨col⟩
  let used := (G.neighborFinset v).attach.image fun w =>
    col ⟨w.1, by simp [S, (G.ne_of_adj ((mem_neighborFinset_iff G).mp w.2)).symm]⟩
  have hused : used.card < Δ := by
    calc
      used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ < Δ := hlt
  have hdiff : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub_u : (Finset.univ : Finset (Fin Δ)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcle := Finset.card_le_card hsub_u
    rw [Finset.card_univ, Fintype.card_fin] at hcle
    omega
  rcases hdiff with ⟨cv, hcv⟩
  have hcv_not : cv ∉ used := (Finset.mem_sdiff.mp hcv).2
  let col' : V → Fin Δ := fun w =>
    if hw : w = v then cv else col ⟨w, by simp [S, hw]⟩
  apply hnotcol
  refine colorable_of_properOn_univ G col' fun a _ b _ hadj => ?_
  have hneab := G.ne_of_adj hadj
  dsimp only [col']
  split_ifs with ha hb hb
  · exact False.elim (hneab (ha.trans hb.symm))
  · intro heq
    apply hcv_not
    exact Finset.mem_image.mpr ⟨⟨b, (mem_neighborFinset_iff G).mpr (ha ▸ hadj)⟩,
      Finset.mem_attach _ _, heq.symm⟩
  · intro heq
    apply hcv_not
    exact Finset.mem_image.mpr ⟨⟨a, (mem_neighborFinset_iff G).mpr (hb ▸ hadj.symm)⟩,
      Finset.mem_attach _ _, heq⟩
  · exact col.valid hadj

lemma brooks_card_ge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hreg : ∀ v, G.degree v = Δ)
    (hfree : G.CliqueFree (Δ + 1)) (hnotcol : ¬ G.Colorable Δ) :
    Δ + 2 ≤ Fintype.card V := by
  by_contra hsmall
  have hle : Fintype.card V ≤ Δ + 1 := by omega
  rcases eq_or_lt_of_le hle with h1 | hlt
  · apply hfree Finset.univ
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by simp [h1]⟩
    intro a _ b _ hab
    have ha : (G.neighborFinset a).card = Δ := by
      rw [G.card_neighborFinset_eq_degree, hreg a]
    have hsub : G.neighborFinset a ⊆ (Finset.univ : Finset V).erase a := by
      intro w hw
      simp [(G.ne_of_adj ((mem_neighborFinset_iff G).mp hw)).symm]
    have hcard_er : ((Finset.univ : Finset V).erase a).card = Δ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h1]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [ha, hcard_er])
    have hbm : b ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← heq] at hbm
    exact (mem_neighborFinset_iff G).mp hbm
  · have hleΔ : Fintype.card V ≤ Δ := by omega
    exact hnotcol ((SimpleGraph.colorable_of_fintype G).mono hleΔ)

lemma brooks_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne_V : Nonempty V) {Δ : ℕ} (hnotcol : ¬ G.Colorable Δ)
    (hsub : ∀ S : Finset V, S.card < Fintype.card V → (G.induce {v | v ∈ S}).Colorable Δ) :
    G.Connected := by
  classical
  by_contra hnc
  rcases hne_V with ⟨r⟩
  let A := Finset.univ.filter fun v => G.Reachable r v
  have hrA : r ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ r, SimpleGraph.Reachable.refl r⟩
  have hAne : A.Nonempty := ⟨r, hrA⟩
  have hA_ne_univ : A ≠ Finset.univ := by
    intro heq
    apply hnc
    refine { preconnected := fun a b => ?_, nonempty := ⟨r⟩ }
    have ha : a ∈ A := by rw [heq]; exact Finset.mem_univ a
    have hb : b ∈ A := by rw [heq]; exact Finset.mem_univ b
    exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
  let B := Finset.univ \ A
  have hB_ne_univ : B ≠ Finset.univ := fun heq => hAne.ne_empty (by
    ext x
    have hx := heq ▸ Finset.mem_univ x
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    simp [hx])
  have hAcard : A.card < Fintype.card V := by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hA_ne_univ⟩)
    simpa using hlt
  have hBcard : B.card < Fintype.card V := by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, hB_ne_univ⟩)
    simpa using hlt
  rcases hsub A hAcard with ⟨colA⟩
  rcases hsub B hBcard with ⟨colB⟩
  let col : V → Fin Δ := fun v =>
    if hv : v ∈ A then colA ⟨v, hv⟩ else colB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  apply hnotcol
  refine colorable_of_properOn_univ G col fun u _ v _ hadj => ?_
  dsimp only [col]
  split_ifs with hu hv hv
  · exact colA.valid hadj
  · exact False.elim (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      (Finset.mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable hadj)⟩))
  · exact False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      (Finset.mem_filter.mp hv).2.trans (SimpleGraph.Adj.reachable hadj.symm)⟩))
  · exact colB.valid hadj

lemma brooks_two_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hcard_big : Δ + 2 ≤ Fintype.card V)
    (hnotcol : ¬ G.Colorable Δ)
    (hsub : ∀ S : Finset V, S.card < Fintype.card V → (G.induce {v | v ∈ S}).Colorable Δ) :
    ∀ c : V, (G.induce {v : V | v ≠ c}).Connected := by
  classical
  intro c
  by_contra hnc
  let Hc := G.induce {v : V | v ≠ c}
  have hne_Hc : Nonempty {v : V // v ≠ c} := Fintype.card_pos_iff.mp (by
    have : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 := by
      simp [Fintype.card_subtype_compl]
    omega)
  rcases hne_Hc with ⟨r'⟩
  let A := Finset.univ.filter fun v : V => ∃ hv : v ≠ c, Hc.Reachable r' ⟨v, hv⟩
  have hrA : r'.1 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r'.1, r'.2, SimpleGraph.Reachable.refl r'⟩
  have hBne : (Finset.univ.erase c \ A).Nonempty := by
    by_contra hemp
    have hemp' : Finset.univ.erase c \ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsub_a : Finset.univ.erase c ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp'
    apply hnc
    refine { preconnected := fun u v => ?_, nonempty := ⟨r'⟩ }
    have hu : u.1 ∈ A := hsub_a (Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩)
    have hv : v.1 ∈ A := hsub_a (Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩)
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, hru⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨_, hrv⟩
    exact hru.symm.trans hrv
  let B := Finset.univ.erase c \ A
  rcases hBne with ⟨b₀, hb₀⟩
  have hb₀_ne_c : b₀ ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb₀).1).1
  have hb₀_not_A : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
  have hcA_card : (insert c A).card < Fintype.card V := by
    have hlt : (insert c A).card ≤ (Finset.univ.erase b₀).card := by
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_erase]
      refine ⟨fun hxb => ?_, Finset.mem_univ x⟩
      subst hxb
      rcases Finset.mem_insert.mp hx with rfl | hbA
      · exact hb₀_ne_c rfl
      · exact hb₀_not_A hbA
    have hlt2 := Finset.card_erase_lt_of_mem (Finset.mem_univ b₀)
    rw [Finset.card_univ] at hlt2
    omega
  have hcB_card : (insert c B).card < Fintype.card V := by
    have hlt : (insert c B).card ≤ (Finset.univ.erase r'.1).card := by
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_erase]
      refine ⟨fun hxr => ?_, Finset.mem_univ x⟩
      subst hxr
      rcases Finset.mem_insert.mp hx with hrc | hrB
      · exact r'.2 hrc
      · exact (Finset.mem_sdiff.mp hrB).2 hrA
    have hlt2 := Finset.card_erase_lt_of_mem (Finset.mem_univ r'.1)
    rw [Finset.card_univ] at hlt2
    omega
  rcases hsub (insert c A) hcA_card with ⟨col1⟩
  rcases hsub (insert c B) hcB_card with ⟨col2⟩
  let c1 := col1 ⟨c, Finset.mem_insert_self c A⟩
  let c2 := col2 ⟨c, Finset.mem_insert_self c B⟩
  let σ := Equiv.swap c1 c2
  let col : V → Fin Δ := fun v =>
    if hv : v ∈ insert c A then col1 ⟨v, hv⟩
    else σ (col2 ⟨v, by
      have hv_ne : v ≠ c := fun hvc => hv (hvc ▸ Finset.mem_insert_self c A)
      have hv_nA : v ∉ A := fun hvA => hv (Finset.mem_insert_of_mem hvA)
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩, hv_nA⟩)⟩)
  apply hnotcol
  refine colorable_of_properOn_univ G col fun u _ v _ hadj => ?_
  dsimp only [col]
  split_ifs with hu hv hv
  · exact col1.valid hadj
  · have hvc : v ≠ c := fun hve => hv (hve ▸ Finset.mem_insert_self c A)
    have hv_nA : v ∉ A := fun hvA => hv (Finset.mem_insert_of_mem hvA)
    rcases Finset.mem_insert.mp hu with huc | huA
    · have hne : c2 ≠ col2 ⟨v, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩, hv_nA⟩)⟩ :=
        col2.valid (show G.Adj c v from huc ▸ hadj)
      intro hbad
      have hc1 : col1 ⟨u, hu⟩ = c1 := congrArg col1 (Subtype.ext huc)
      have hswap : σ c2 = col1 ⟨u, hu⟩ := by rw [hc1, Equiv.swap_apply_right]
      exact hne (σ.injective (hswap.trans hbad))
    · exfalso
      rcases (Finset.mem_filter.mp huA).2 with ⟨hu', hru⟩
      exact hv_nA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvc,
        hru.trans (SimpleGraph.Adj.reachable (show Hc.Adj ⟨u, hu'⟩ ⟨v, hvc⟩ from hadj))⟩)
  · have huc : u ≠ c := fun hue => hu (hue ▸ Finset.mem_insert_self c A)
    have hu_nA : u ∉ A := fun huA => hu (Finset.mem_insert_of_mem huA)
    rcases Finset.mem_insert.mp hv with hvc | hvA
    · have hne : col2 ⟨u, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩, hu_nA⟩)⟩ ≠ c2 :=
        col2.valid (show G.Adj u c from hvc ▸ hadj)
      intro hbad
      have hc1 : col1 ⟨v, hv⟩ = c1 := congrArg col1 (Subtype.ext hvc)
      have hswap : σ c2 = col1 ⟨v, hv⟩ := by rw [hc1, Equiv.swap_apply_right]
      exact hne (σ.injective (hbad.trans hswap.symm))
    · exfalso
      rcases (Finset.mem_filter.mp hvA).2 with ⟨hv', hrv⟩
      exact hu_nA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc,
        hrv.trans (SimpleGraph.Adj.reachable (show Hc.Adj ⟨v, hv'⟩ ⟨u, huc⟩ from hadj.symm))⟩)
  · exact σ.injective.ne (col2.valid hadj)

lemma brooks_find_triple {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hreg : ∀ v, G.degree v = Δ)
    (hcard_big : Δ + 2 ≤ Fintype.card V) (hconn : G.Connected)
    (h2conn : ∀ c : V, (G.induce {v : V | v ≠ c}).Connected) (hne_V : Nonempty V) :
    ∃ x y z : V, x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧
      (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected := by
  classical
  rcases hne_V with ⟨r⟩
  let VH := {v : V // v ≠ r}
  let H := G.induce {v : V | v ≠ r}
  have hHconn : H.Connected := h2conn r
  by_cases hH2 : ∀ c : VH, (H.induce {u : VH | u ≠ c}).Connected
  · let K := insert r (G.neighborFinset r)
    have hKcard : K.card = Δ + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self r),
        G.card_neighborFinset_eq_degree, hreg r]
    have hK_ne : K ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq
      rw [hKcard, Finset.card_univ] at this
      omega
    have hK_sdiff : (Finset.univ \ K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hK_ne ((Finset.sdiff_eq_empty_iff_subset.mp hemp).antisymm
        (Finset.subset_univ K) |>.symm)
    have hexit : ∀ {u w : V} (q : G.Walk u w), u ∈ K → w ∉ K →
        ∃ z ∈ G.neighborFinset r, ∃ y, y ∉ K ∧ G.Adj z y := by
      intro u w q
      induction q with
      | nil => intro hu hw; exact absurd hu hw
      | @cons a b d hab q' ih =>
        intro hu hd
        by_cases hbK : b ∈ K
        · exact ih hbK hd
        · have ha_ne : a ≠ r := by
            intro har
            subst har
            exact hbK (Finset.mem_insert_of_mem ((mem_neighborFinset_iff G).mpr hab))
          have haz : a ∈ G.neighborFinset r := by
            rcases Finset.mem_insert.mp hu with har | hm
            · exact absurd har ha_ne
            · exact hm
          exact ⟨a, haz, b, hbK, hab⟩
    rcases hK_sdiff with ⟨w₀, hw₀⟩
    have hw₀_not : w₀ ∉ K := (Finset.mem_sdiff.mp hw₀).2
    rcases hconn r w₀ with ⟨p⟩
    rcases hexit p (Finset.mem_insert_self r _) hw₀_not with ⟨z, hz, y, hyK, hzy⟩
    have hry : r ≠ y := fun heq => hyK (heq ▸ Finset.mem_insert_self r _)
    have hnr_adj : ¬ G.Adj r y := fun hadj =>
      hyK (Finset.mem_insert_of_mem ((mem_neighborFinset_iff G).mpr hadj))
    refine ⟨r, y, z, hry, hnr_adj, (mem_neighborFinset_iff G).mp hz, hzy, ?_⟩
    have h2y := hH2 ⟨y, hry.symm⟩
    let f : {v : V // v ≠ r ∧ v ≠ y} → {u : VH // u ≠ ⟨y, hry.symm⟩} :=
      fun v => ⟨⟨v.1, v.2.1⟩, fun heq => v.2.2 (congrArg Subtype.val heq)⟩
    refine { preconnected := fun a b => ?_,
             nonempty := ⟨⟨z, (G.ne_of_adj ((mem_neighborFinset_iff G).mp hz)).symm,
               G.ne_of_adj hzy⟩⟩ }
    rcases h2y (f a) (f b) with ⟨q⟩
    let φ : (H.induce {u : VH | u ≠ ⟨y, hry.symm⟩}) →g G.induce {v : V | v ≠ r ∧ v ≠ y} :=
      ⟨fun u => ⟨u.1.1, u.1.2, fun heq => u.2 (Subtype.ext heq)⟩, fun hadj => hadj⟩
    exact ⟨q.map φ⟩
  · push Not at hH2
    let validPair : VH × Finset VH → Prop := fun p =>
      p.2.Nonempty ∧ p.1 ∉ p.2 ∧ (Finset.univ.erase p.1 \ p.2).Nonempty ∧
        ∀ u ∈ p.2, ∀ v : VH, v ≠ p.1 → H.Adj u v → v ∈ p.2
    let pairs : Finset (VH × Finset VH) := Finset.univ.filter validPair
    have hp_ne : pairs.Nonempty := by
      rcases hH2 with ⟨c, hnc⟩
      have hne_Hc : Nonempty {u : VH // u ≠ c} := Fintype.card_pos_iff.mp (by
        have hcard_VH : Fintype.card VH = Fintype.card V - 1 := by
          simp [VH, Fintype.card_subtype_compl]
        have hcard_sub : Fintype.card {u : VH // u ≠ c} = Fintype.card VH - 1 := by
          simp [Fintype.card_subtype_compl]
        omega)
      rcases hne_Hc with ⟨r₁⟩
      let Hc := H.induce {u : VH | u ≠ c}
      let A := Finset.univ.filter fun u : VH => ∃ hu : u ≠ c, Hc.Reachable r₁ ⟨u, hu⟩
      refine ⟨(c, A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩⟩
      · exact ⟨r₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₁.2, SimpleGraph.Reachable.refl r₁⟩⟩
      · intro hcA; rcases (Finset.mem_filter.mp hcA).2 with ⟨hne, _⟩; exact hne rfl
      · by_contra hemp
        have hsub : Finset.univ.erase c ⊆ A :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
        apply hnc
        refine { preconnected := fun a b => ?_, nonempty := ⟨r₁⟩ }
        rcases (Finset.mem_filter.mp (hsub (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩))).2
          with ⟨_, hra⟩
        rcases (Finset.mem_filter.mp (hsub (Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩))).2
          with ⟨_, hrb⟩
        exact hra.symm.trans hrb
      · intro u hu v hv huv
        rcases (Finset.mem_filter.mp hu).2 with ⟨hu', hru⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv,
          hru.trans (SimpleGraph.Adj.reachable (show Hc.Adj ⟨u, hu'⟩ ⟨v, hv⟩ from huv))⟩
    obtain ⟨⟨c₁, A₁⟩, hp₁_mem, hp₁_min⟩ :=
      Finset.exists_min_image pairs (fun p => p.2.card) hp_ne
    have hp₁ : validPair (c₁, A₁) := (Finset.mem_filter.mp hp₁_mem).2
    rcases hp₁ with ⟨hA₁_ne, hc₁_not_A₁, hB₁_ne, hA₁_closed⟩
    let B₁ := Finset.univ.erase c₁ \ A₁
    let validPair2 : VH × Finset VH → Prop := fun p =>
      p.2 ⊆ B₁ ∧ p.2.Nonempty ∧ p.1 ∉ p.2 ∧ p.1 ∈ insert c₁ B₁ ∧
        ∀ u ∈ p.2, ∀ v : VH, v ≠ p.1 → H.Adj u v → v ∈ p.2
    let pairs2 : Finset (VH × Finset VH) := Finset.univ.filter validPair2
    have hp₂_ne : pairs2.Nonempty := by
      refine ⟨(c₁, B₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hB₁_ne,
        fun hcB => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcB).1).1 rfl,
        Finset.mem_insert_self _ _, ?_⟩⟩
      intro u hu v hv huv
      have hv_not_A₁ : v ∉ A₁ := fun hvA =>
        (Finset.mem_sdiff.mp hu).2
          (hA₁_closed v hvA u (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1 huv.symm)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, hv_not_A₁⟩
    obtain ⟨⟨c₂, A₂⟩, hp₂_mem, hp₂_min⟩ :=
      Finset.exists_min_image pairs2 (fun p => p.2.card) hp₂_ne
    have hp₂ : validPair2 (c₂, A₂) := (Finset.mem_filter.mp hp₂_mem).2
    rcases hp₂ with ⟨hA₂_sub_B₁, hA₂_ne, hc₂_not_A₂, hc₂_mem, hA₂_closed⟩
    have hdisj_A₁A₂ : Disjoint A₁ A₂ :=
      Finset.disjoint_left.mpr fun w hw1 hw2 => (Finset.mem_sdiff.mp (hA₂_sub_B₁ hw2)).2 hw1
    have hc₁_not_A₂ : c₁ ∉ A₂ := fun h =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hA₂_sub_B₁ h)).1).1 rfl
    have hc₂_not_A₁ : c₂ ∉ A₁ := by
      rcases Finset.mem_insert.mp hc₂_mem with rfl | hc₂B₁
      · exact hc₁_not_A₁
      · exact (Finset.mem_sdiff.mp hc₂B₁).2
    have hexists_nbr : ∀ (c : VH) (A : Finset VH),
        A.Nonempty → c ∉ A → (∀ u ∈ A, ∀ v : VH, v ≠ c → H.Adj u v → v ∈ A) →
        ∃ x ∈ A, G.Adj r x.1 := by
      intro c A hAne hcA hclosed
      by_contra hnone
      push Not at hnone
      rcases hAne with ⟨a₀, ha₀⟩
      have ha₀_ne_c : a₀.1 ≠ c.1 := fun heq => hcA (Subtype.ext heq ▸ ha₀)
      have hr_ne_c : r ≠ c.1 := c.2.symm
      rcases h2conn c.1 ⟨r, hr_ne_c⟩ ⟨a₀.1, ha₀_ne_c⟩ with ⟨q⟩
      have hnotA : ∀ {u v : {w : V // w ≠ c.1}},
          (G.induce {w : V | w ≠ c.1}).Walk u v → u.1 ∉ A.image Subtype.val →
            v.1 ∉ A.image Subtype.val := by
        intro u v q0 hu hv
        induction q0 with
        | nil => exact hu hv
        | @cons a b _ hab _ ih =>
          refine ih ?_ hv
          intro hb_in
          rcases Finset.mem_image.mp hb_in with ⟨bH, hbH, hbeq⟩
          have ha_ne_r : a.1 ≠ r := by
            intro har
            have ha : G.Adj a.1 b.1 := hab
            rw [har] at ha
            have h2 : G.Adj r bH.1 := by rw [hbeq]; exact ha
            exact hnone bH hbH h2
          let aH : VH := ⟨a.1, ha_ne_r⟩
          have hadjH : H.Adj bH aH := by
            change G.Adj bH.1 a.1
            rw [hbeq]
            exact hab.symm
          have ha_ne_c : aH ≠ c := fun heq => a.2 (congrArg Subtype.val heq)
          exact hu (Finset.mem_image.mpr ⟨aH, hclosed bH hbH aH ha_ne_c hadjH, rfl⟩)
      exact hnotA q (by
        intro hrm
        rcases Finset.mem_image.mp hrm with ⟨wH, _, hwe⟩
        exact wH.2 hwe) (Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩)
    rcases hexists_nbr c₁ A₁ hA₁_ne hc₁_not_A₁ hA₁_closed with ⟨x, hxA₁, hrx⟩
    rcases hexists_nbr c₂ A₂ hA₂_ne hc₂_not_A₂ hA₂_closed with ⟨y, hyA₂, hry⟩
    have hxy_ne : x.1 ≠ y.1 := fun heq => by
      have : x = y := Subtype.ext heq
      subst this
      exact Finset.disjoint_left.mp hdisj_A₁A₂ hxA₁ hyA₂
    have hxy_nadj : ¬ G.Adj x.1 y.1 := by
      intro hadj
      have hy_ne_c₁ : y ≠ c₁ := fun heq => hc₁_not_A₂ (heq ▸ hyA₂)
      have hyA₁ : y ∈ A₁ := hA₁_closed x hxA₁ y hy_ne_c₁ hadj
      exact Finset.disjoint_left.mp hdisj_A₁A₂ hyA₁ hyA₂
    have hreach_c₁ : ∀ (w : VH) (hwm : w ∈ insert c₁ A₁) (hw : w ≠ x),
        (H.induce {t : VH | t ∈ insert c₁ A₁ ∧ t ≠ x}).Reachable
          ⟨w, hwm, hw⟩
          ⟨c₁, Finset.mem_insert_self _ _, fun heq => hc₁_not_A₁ (heq ▸ hxA₁)⟩ := by
      intro w hwm hwx
      let G1 := H.induce {t : VH | t ∈ insert c₁ A₁ ∧ t ≠ x}
      let R := Finset.univ.filter fun t : VH =>
        ∃ ht : t ∈ insert c₁ A₁ ∧ t ≠ x, G1.Reachable ⟨w, hwm, hwx⟩ ⟨t, ht⟩
      by_cases hc₁R : c₁ ∈ R
      · rcases (Finset.mem_filter.mp hc₁R).2 with ⟨_, hrc⟩; exact hrc
      · exfalso
        have hwR : w ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hwm, hwx⟩, SimpleGraph.Reachable.refl _⟩
        have hR_sub : R ⊆ A₁.erase x := by
          intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨⟨htins, htx⟩, _⟩
          rcases Finset.mem_insert.mp htins with rfl | htA₁
          · exact absurd ht hc₁R
          · exact Finset.mem_erase.mpr ⟨htx, htA₁⟩
        have hx_not_R : x ∉ R := fun hxR => (Finset.mem_erase.mp (hR_sub hxR)).1 rfl
        have hR_closed : ∀ a ∈ R, ∀ b : VH, b ≠ x → H.Adj a b → b ∈ R := by
          intro a ha b hbx hab
          rcases (Finset.mem_filter.mp ha).2 with ⟨_, hwa⟩
          have haA₁ : a ∈ A₁ := (Finset.mem_erase.mp (hR_sub ha)).2
          have hb_ins : b ∈ insert c₁ A₁ := by
            by_cases hbc₁ : b = c₁
            · subst hbc₁; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hA₁_closed a haA₁ b hbc₁ hab)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb_ins, hbx⟩,
            hwa.trans (SimpleGraph.Adj.reachable (show G1.Adj _ ⟨b, hb_ins, hbx⟩ from hab))⟩
        have hc₁_sdiff : (Finset.univ.erase x \ R).Nonempty := ⟨c₁, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨fun heq => hc₁_not_A₁ (heq ▸ hxA₁), Finset.mem_univ _⟩, hc₁R⟩⟩
        have hR_valid : (x, R) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hwR⟩, hx_not_R, hc₁_sdiff, hR_closed⟩
        have hmin := hp₁_min (x, R) hR_valid
        dsimp only at hmin
        have hlt_card : R.card < A₁.card :=
          (Finset.card_le_card hR_sub).trans_lt (Finset.card_erase_lt_of_mem hxA₁)
        omega
    have hreach_c₂ : ∀ (w : VH) (hwm : w ∈ insert c₂ A₂) (hw : w ≠ y),
        (H.induce {t : VH | t ∈ insert c₂ A₂ ∧ t ≠ y}).Reachable
          ⟨w, hwm, hw⟩
          ⟨c₂, Finset.mem_insert_self _ _, fun heq => hc₂_not_A₂ (heq ▸ hyA₂)⟩ := by
      intro w hwm hwy
      let G2 := H.induce {t : VH | t ∈ insert c₂ A₂ ∧ t ≠ y}
      let R := Finset.univ.filter fun t : VH =>
        ∃ ht : t ∈ insert c₂ A₂ ∧ t ≠ y, G2.Reachable ⟨w, hwm, hwy⟩ ⟨t, ht⟩
      by_cases hc₂R : c₂ ∈ R
      · rcases (Finset.mem_filter.mp hc₂R).2 with ⟨_, hrc⟩; exact hrc
      · exfalso
        have hwR : w ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hwm, hwy⟩, SimpleGraph.Reachable.refl _⟩
        have hR_sub : R ⊆ A₂.erase y := by
          intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨⟨htins, hty⟩, _⟩
          rcases Finset.mem_insert.mp htins with rfl | htA₂
          · exact absurd ht hc₂R
          · exact Finset.mem_erase.mpr ⟨hty, htA₂⟩
        have hy_not_R : y ∉ R := fun hyR => (Finset.mem_erase.mp (hR_sub hyR)).1 rfl
        have hR_closed : ∀ a ∈ R, ∀ b : VH, b ≠ y → H.Adj a b → b ∈ R := by
          intro a ha b hby hab
          rcases (Finset.mem_filter.mp ha).2 with ⟨_, hwa⟩
          have haA₂ : a ∈ A₂ := (Finset.mem_erase.mp (hR_sub ha)).2
          have hb_ins : b ∈ insert c₂ A₂ := by
            by_cases hbc₂ : b = c₂
            · subst hbc₂; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hA₂_closed a haA₂ b hbc₂ hab)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb_ins, hby⟩,
            hwa.trans (SimpleGraph.Adj.reachable (show G2.Adj _ ⟨b, hb_ins, hby⟩ from hab))⟩
        have hR_sub_B₁ : R ⊆ B₁ :=
          hR_sub.trans ((Finset.erase_subset y A₂).trans hA₂_sub_B₁)
        have hy_in_ins : y ∈ insert c₁ B₁ := Finset.mem_insert_of_mem (hA₂_sub_B₁ hyA₂)
        have hR_valid2 : (y, R) ∈ pairs2 := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hR_sub_B₁, ⟨w, hwR⟩, hy_not_R, hy_in_ins, hR_closed⟩
        have hmin := hp₂_min (y, R) hR_valid2
        dsimp only at hmin
        have hlt_card : R.card < A₂.card :=
          (Finset.card_le_card hR_sub).trans_lt (Finset.card_erase_lt_of_mem hyA₂)
        omega
    refine ⟨x.1, y.1, r, hxy_ne, hxy_nadj, hrx.symm, hry, ?_⟩
    let Gxy := G.induce {v : V | v ≠ x.1 ∧ v ≠ y.1}
    let W := H.induce {t : VH | t ∉ A₁ ∪ A₂}
    have hc₁_not_un : c₁ ∉ A₁ ∪ A₂ := by simp [hc₁_not_A₁, hc₁_not_A₂]
    have hc₂_not_un : c₂ ∉ A₁ ∪ A₂ := by simp [hc₂_not_A₁, hc₂_not_A₂]
    have hWconn : W.Connected := by
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨c₁, hc₁_not_un⟩⟩ }
      have hH1 : (H.induce {t : VH | t ∉ A₁}).Connected := by
        refine { preconnected := fun u v => ?_, nonempty := ⟨⟨c₁, hc₁_not_A₁⟩⟩ }
        rcases hHconn u.1 v.1 with ⟨q⟩
        exact walk_avoid_closed_comp H A₁ c₁ hc₁_not_A₁ (fun a ha c0 hadj => by
          by_cases hc0 : c0 = c₁
          · subst hc0; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hA₁_closed a ha c0 hc0 hadj)) u.2 v.2 q
      let H1 := H.induce {t : VH | t ∉ A₁}
      let A₂' : Finset {t : VH // t ∉ A₁} := Finset.univ.filter fun t => t.1 ∈ A₂
      let c₂' : {t : VH // t ∉ A₁} := ⟨c₂, hc₂_not_A₁⟩
      have hc₂'_not : c₂' ∉ A₂' := fun hm => hc₂_not_A₂ (by simpa [A₂', c₂'] using hm)
      have ha' : a.1 ∉ A₁ := fun hm => a.2 (Finset.mem_union_left _ hm)
      have hb' : b.1 ∉ A₁ := fun hm => b.2 (Finset.mem_union_left _ hm)
      have ha'' : (⟨a.1, ha'⟩ : {t : VH // t ∉ A₁}) ∉ A₂' := by
        simp [A₂']; exact fun hm => a.2 (Finset.mem_union_right _ hm)
      have hb'' : (⟨b.1, hb'⟩ : {t : VH // t ∉ A₁}) ∉ A₂' := by
        simp [A₂']; exact fun hm => b.2 (Finset.mem_union_right _ hm)
      rcases hH1 ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ with ⟨q1⟩
      have hreach12 := walk_avoid_closed_comp H1 A₂' c₂' hc₂'_not (fun u hu v hadj => by
        have huA₂ : u.1 ∈ A₂ := (Finset.mem_filter.mp hu).2
        by_cases hvc₂ : v = c₂'
        · subst hvc₂; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          exact hA₂_closed u.1 huA₂ v.1 (fun heq => hvc₂ (Subtype.ext heq)) hadj)
        ha'' hb'' q1
      rcases hreach12 with ⟨q2⟩
      let φ : (H1.induce {t : {t : VH // t ∉ A₁} | t ∉ A₂'}) →g W :=
        ⟨fun t => ⟨t.1.1, fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact t.1.2 h1
          · exact t.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩, fun hadj => hadj⟩
      exact ⟨q2.map φ⟩
    let c1_g : {v : V // v ≠ x.1 ∧ v ≠ y.1} :=
      ⟨c₁.1, fun heq => hc₁_not_A₁ (Subtype.ext heq ▸ hxA₁),
             fun heq => hc₁_not_A₂ (Subtype.ext heq ▸ hyA₂)⟩
    have hW_to_Gxy : ∀ {u v : VH} (hu : u ∉ A₁ ∪ A₂) (hv : v ∉ A₁ ∪ A₂),
        W.Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
        Gxy.Reachable
          ⟨u.1, fun heq => hu (Finset.mem_union_left _ (Subtype.ext heq ▸ hxA₁)),
                fun heq => hu (Finset.mem_union_right _ (Subtype.ext heq ▸ hyA₂))⟩
          ⟨v.1, fun heq => hv (Finset.mem_union_left _ (Subtype.ext heq ▸ hxA₁)),
                fun heq => hv (Finset.mem_union_right _ (Subtype.ext heq ▸ hyA₂))⟩ := by
      intro u v hu hv ⟨q⟩
      let φ : W →g Gxy := ⟨fun t => ⟨t.1.1,
        fun heq => t.2 (Finset.mem_union_left _ (Subtype.ext heq ▸ hxA₁)),
        fun heq => t.2 (Finset.mem_union_right _ (Subtype.ext heq ▸ hyA₂))⟩, fun hadj => hadj⟩
      exact ⟨q.map φ⟩
    have hreach_all_c1 : ∀ v : {w : V // w ≠ x.1 ∧ w ≠ y.1}, Gxy.Reachable v c1_g := by
      have hr_reach : Gxy.Reachable
          ⟨r, fun heq => x.2 heq.symm, fun heq => y.2 heq.symm⟩ c1_g := by
        have hdeg3 : 2 < (G.neighborFinset r).card := by
          rw [G.card_neighborFinset_eq_degree, hreg r]; omega
        have he_ne : ((G.neighborFinset r).erase x.1 |>.erase y.1).Nonempty := by
          by_contra hemp
          have hle2 : (G.neighborFinset r).card ≤ 2 := by
            have hemp' := Finset.not_nonempty_iff_eq_empty.mp hemp
            have hsub : G.neighborFinset r ⊆ {x.1, y.1} := by
              intro z hz
              by_contra hzn
              have hz_mem : z ∈ ((G.neighborFinset r).erase x.1).erase y.1 :=
                Finset.mem_erase.mpr ⟨fun he => hzn (by simp [he]),
                  Finset.mem_erase.mpr ⟨fun he => hzn (by simp [he]), hz⟩⟩
              rw [hemp'] at hz_mem
              exact (Finset.notMem_empty _) hz_mem
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        rcases he_ne with ⟨w₀, hw₀⟩
        have hw₀_ny : w₀ ≠ y.1 := (Finset.mem_erase.mp hw₀).1
        have hw₀_mem1 := (Finset.mem_erase.mp hw₀).2
        have hw₀_nx : w₀ ≠ x.1 := (Finset.mem_erase.mp hw₀_mem1).1
        have hw₀_nbr := (mem_neighborFinset_iff G).mp (Finset.mem_erase.mp hw₀_mem1).2
        have hw₀_nr : w₀ ≠ r := (G.ne_of_adj hw₀_nbr).symm
        let wH : VH := ⟨w₀, hw₀_nr⟩
        have hreach_wH_c1 : Gxy.Reachable ⟨w₀, hw₀_nx, hw₀_ny⟩ c1_g := by
          by_cases hwA₁ : wH ∈ A₁
          · have h1 := hreach_c₁ wH (Finset.mem_insert_of_mem hwA₁)
              (fun heq => hw₀_nx (congrArg Subtype.val heq))
            rcases h1 with ⟨q⟩
            let φ : (H.induce {t : VH | t ∈ insert c₁ A₁ ∧ t ≠ x}) →g Gxy :=
              ⟨fun t => ⟨t.1.1, fun heq => t.2.2 (Subtype.ext heq), fun heq => by
                rcases Finset.mem_insert.mp t.2.1 with htc | htA₁
                · exact hc₁_not_A₂ ((Subtype.ext heq.symm).trans htc ▸ hyA₂)
                · exact Finset.disjoint_left.mp hdisj_A₁A₂ htA₁ (Subtype.ext heq ▸ hyA₂)⟩,
                fun hadj => hadj⟩
            exact ⟨q.map φ⟩
          · by_cases hwA₂ : wH ∈ A₂
            · have h2 := hreach_c₂ wH (Finset.mem_insert_of_mem hwA₂)
                (fun heq => hw₀_ny (congrArg Subtype.val heq))
              rcases h2 with ⟨q⟩
              let φ : (H.induce {t : VH | t ∈ insert c₂ A₂ ∧ t ≠ y}) →g Gxy :=
                ⟨fun t => ⟨t.1.1, fun heq => by
                  rcases Finset.mem_insert.mp t.2.1 with htc | htA₂
                  · exact hc₂_not_A₁ ((Subtype.ext heq.symm).trans htc ▸ hxA₁)
                  · exact Finset.disjoint_left.mp hdisj_A₁A₂ (Subtype.ext heq ▸ hxA₁) htA₂,
                  fun heq => t.2.2 (Subtype.ext heq)⟩, fun hadj => hadj⟩
              have hrc2 : Gxy.Reachable ⟨w₀, hw₀_nx, hw₀_ny⟩
                  ⟨c₂.1, fun heq => hc₂_not_A₁ (Subtype.ext heq ▸ hxA₁),
                         fun heq => hc₂_not_A₂ (Subtype.ext heq ▸ hyA₂)⟩ := ⟨q.map φ⟩
              exact hrc2.trans (hW_to_Gxy hc₂_not_un hc₁_not_un (hWconn _ _))
            · have hwnu : wH ∉ A₁ ∪ A₂ := by simp [hwA₁, hwA₂]
              exact hW_to_Gxy hwnu hc₁_not_un (hWconn ⟨wH, hwnu⟩ ⟨c₁, hc₁_not_un⟩)
        exact (SimpleGraph.Adj.reachable (show Gxy.Adj
          ⟨r, fun heq => x.2 heq.symm, fun heq => y.2 heq.symm⟩ ⟨w₀, hw₀_nx, hw₀_ny⟩
          from hw₀_nbr)).trans hreach_wH_c1
      intro v
      by_cases hvr : v.1 = r
      · have : v = ⟨r, fun heq => x.2 heq.symm, fun heq => y.2 heq.symm⟩ := Subtype.ext hvr
        rw [this]; exact hr_reach
      · let vH : VH := ⟨v.1, hvr⟩
        by_cases hvA₁ : vH ∈ A₁
        · have h1 := hreach_c₁ vH (Finset.mem_insert_of_mem hvA₁)
            (fun heq => v.2.1 (congrArg Subtype.val heq))
          rcases h1 with ⟨q⟩
          let φ : (H.induce {t : VH | t ∈ insert c₁ A₁ ∧ t ≠ x}) →g Gxy :=
            ⟨fun t => ⟨t.1.1, fun heq => t.2.2 (Subtype.ext heq), fun heq => by
              rcases Finset.mem_insert.mp t.2.1 with htc | htA₁
              · exact hc₁_not_A₂ ((Subtype.ext heq.symm).trans htc ▸ hyA₂)
              · exact Finset.disjoint_left.mp hdisj_A₁A₂ htA₁ (Subtype.ext heq ▸ hyA₂)⟩,
              fun hadj => hadj⟩
          exact ⟨q.map φ⟩
        · by_cases hvA₂ : vH ∈ A₂
          · have h2 := hreach_c₂ vH (Finset.mem_insert_of_mem hvA₂)
              (fun heq => v.2.2 (congrArg Subtype.val heq))
            rcases h2 with ⟨q⟩
            let φ : (H.induce {t : VH | t ∈ insert c₂ A₂ ∧ t ≠ y}) →g Gxy :=
              ⟨fun t => ⟨t.1.1, fun heq => by
                rcases Finset.mem_insert.mp t.2.1 with htc | htA₂
                · exact hc₂_not_A₁ ((Subtype.ext heq.symm).trans htc ▸ hxA₁)
                · exact Finset.disjoint_left.mp hdisj_A₁A₂ (Subtype.ext heq ▸ hxA₁) htA₂,
                fun heq => t.2.2 (Subtype.ext heq)⟩, fun hadj => hadj⟩
            have hrc2 : Gxy.Reachable v
                ⟨c₂.1, fun heq => hc₂_not_A₁ (Subtype.ext heq ▸ hxA₁),
                       fun heq => hc₂_not_A₂ (Subtype.ext heq ▸ hyA₂)⟩ := ⟨q.map φ⟩
            exact hrc2.trans (hW_to_Gxy hc₂_not_un hc₁_not_un (hWconn _ _))
          · have hvnu : vH ∉ A₁ ∪ A₂ := by simp [hvA₁, hvA₂]
            exact hW_to_Gxy hvnu hc₁_not_un (hWconn ⟨vH, hvnu⟩ ⟨c₁, hc₁_not_un⟩)
    refine { preconnected := fun u v => (hreach_all_c1 u).trans (hreach_all_c1 v).symm,
             nonempty := ⟨c1_g⟩ }

lemma brooks_bfs_color {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hreg : ∀ v, G.degree v = Δ)
    {x y z : V} (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y)
    (hGxy_conn : (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected) : G.Colorable Δ := by
  let V' := {v : V // v ≠ x ∧ v ≠ y}
  let G' := G.induce {v : V | v ≠ x ∧ v ≠ y}
  let z' : V' := ⟨z, (G.ne_of_adj hxz).symm, G.ne_of_adj hzy⟩
  let dist : V' → ℕ := fun v =>
    @Nat.find (fun k => k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) _
      (mem_bfsReach_of_connected G' hGxy_conn z' v)
  have hdist_bnd : ∀ v : V', dist v < Fintype.card V' + 1 := fun v => by
    have hm := @Nat.find_spec (fun k => k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) _
      (mem_bfsReach_of_connected G' hGxy_conn z' v)
    exact Nat.lt_succ_of_le hm.1
  have hdist_z' : dist z' = 0 := by
    have h0 : (0 : ℕ) ≤ Fintype.card V' ∧ z' ∈ bfsReach G' z' 0 :=
      ⟨Nat.zero_le _, by simp [bfsReach]⟩
    have hle : dist z' ≤ 0 := @Nat.find_min' _ _ _ _ h0
    omega
  have hdist_zero_iff : ∀ v : V', dist v = 0 ↔ v = z' := by
    intro v
    constructor
    · intro hv0
      have hs := @Nat.find_spec (fun k => k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) _
        (mem_bfsReach_of_connected G' hGxy_conn z' v)
      dsimp only [dist] at hv0
      rw [hv0] at hs
      simpa [bfsReach] using hs.2
    · rintro rfl; exact hdist_z'
  have hdist_pred : ∀ v : V', 0 < dist v → ∃ w ∈ G'.neighborFinset v, dist w < dist v := by
    intro v hvpos
    have hm := @Nat.find_spec (fun k => k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) _
      (mem_bfsReach_of_connected G' hGxy_conn z' v)
    rcases Nat.exists_eq_succ_of_ne_zero hvpos.ne' with ⟨k, hk⟩
    have hk' : @Nat.find (fun k => k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) _
        (mem_bfsReach_of_connected G' hGxy_conn z' v) = k.succ := hk
    have hnk : ¬ (k ≤ Fintype.card V' ∧ v ∈ bfsReach G' z' k) :=
      @Nat.find_min _ _ _ k (by rw [hk']; exact Nat.lt_succ_self k)
    have hv_k : v ∉ bfsReach G' z' k := fun hmem => hnk ⟨by omega, hmem⟩
    have hv_s : v ∈ bfsReach G' z' k.succ := by rw [← hk']; exact hm.2
    simp only [bfsReach, Finset.mem_union, Finset.mem_biUnion] at hv_s
    rcases hv_s with hmem | ⟨w, hw, hadjwv⟩
    · exact absurd hmem hv_k
    · refine ⟨w, (mem_neighborFinset_iff G').mpr ((mem_neighborFinset_iff G').mp hadjwv).symm, ?_⟩
      have hwk : dist w ≤ k := @Nat.find_min' _ _ _ k ⟨by omega, hw⟩
      omega
  obtain ⟨hL_nd, hL_mem, hL_pw⟩ :=
    flatMap_buckets_nodup_mem dist (Fintype.card V' + 1) hdist_bnd
  let L' := (List.range (Fintype.card V' + 1)).flatMap fun k =>
    (Finset.univ.filter fun v : V' => dist v = k).toList
  change L'.Nodup at hL_nd
  change ∀ x, x ∈ L' at hL_mem
  change List.Pairwise (fun a b => dist a ≤ dist b) L' at hL_pw
  have hL'_split : L' = z' :: L'.tail := by
    have hflt0 : (Finset.univ.filter fun v : V' => dist v = 0) = {z'} := by
      ext v; simp [hdist_zero_iff]
    have hL'_eq : L' = z' :: ((List.range (Fintype.card V')).map Nat.succ).flatMap
        (fun k => (Finset.univ.filter fun v : V' => dist v = k).toList) := by
      change (List.range (Fintype.card V' + 1)).flatMap _ = _
      rw [List.range_succ_eq_map, List.flatMap_cons, hflt0, Finset.toList_singleton,
        List.singleton_append]
    rw [hL'_eq]
    rfl
  let rest' := L'.tail
  let rest := rest'.map Subtype.val
  have hz_not_rest : z' ∉ rest' := by
    have : (z' :: rest').Nodup := hL'_split ▸ hL_nd
    exact (List.nodup_cons.mp this).1
  have hrest_nd : rest.Nodup := by
    have hnd' : rest'.Nodup := (List.nodup_cons.mp (hL'_split ▸ hL_nd)).2
    exact List.Nodup.map Subtype.coe_injective hnd'
  have hdisj_xy : Disjoint ({x, y} : Finset V) rest.toFinset := by
    refine Finset.disjoint_left.mpr fun a ha hr => ?_
    have : a ∈ rest := by simpa using hr
    rcases List.mem_map.mp this with ⟨a', _, rfl⟩
    rcases Finset.mem_insert.mp ha with hax | hya
    · exact a'.2.1 hax
    · have hya' : a'.1 = y := by simpa using hya
      exact a'.2.2 hya'
  have hdeg_ord : DegenerateOrder G Δ ({x, y} : Finset V) rest := by
    have hgen : ∀ l₁ l₂ : List V', rest' = l₁ ++ l₂ →
        DegenerateOrder G Δ ({x, y} : Finset V) (l₂.map Subtype.val) := by
      intro l₁ l₂
      induction l₂ generalizing l₁ with
      | nil => intro _; simp [DegenerateOrder]
      | cons v' vs' ih =>
        intro hsplit
        simp only [List.map_cons, DegenerateOrder]
        refine ⟨?_, ih (l₁ ++ [v']) (by simpa [List.append_assoc] using hsplit)⟩
        have hv_pos : 0 < dist v' := by
          by_contra hz0
          have hv0 : dist v' = 0 := by omega
          have hvz := (hdist_zero_iff v').mp hv0
          subst hvz
          apply hz_not_rest
          rw [hsplit]
          exact List.mem_append_right _ List.mem_cons_self
        rcases hdist_pred v' hv_pos with ⟨w', hw'_nbr, hw'_lt⟩
        have hw'_not_xy : w'.1 ∉ ({x, y} : Finset V) := by
          intro hm
          rcases Finset.mem_insert.mp hm with hwx | hm2
          · exact w'.2.1 hwx
          · have hwy : w'.1 = y := by simpa using hm2
            exact w'.2.2 hwy
        have hw'_not_vs' : w'.1 ∉ (vs'.map Subtype.val).toFinset := by
          intro hm
          have hm' : w'.1 ∈ vs'.map Subtype.val := by simpa using hm
          rcases List.mem_map.mp hm' with ⟨w'', hw''_vs, heq⟩
          have hweq : w'' = w' := Subtype.ext heq
          subst hweq
          have hpw' := (List.pairwise_cons.mp (hL'_split ▸ hL_pw)).2
          change List.Pairwise (fun a b => dist a ≤ dist b) rest' at hpw'
          rw [hsplit, List.pairwise_append] at hpw'
          have hle := List.rel_of_pairwise_cons hpw'.2.1 hw''_vs
          omega
        have hsub_er : G.neighborFinset v'.1 ∩ ({x, y} ∪ (vs'.map Subtype.val).toFinset) ⊆
            (G.neighborFinset v'.1).erase w'.1 := by
          intro t ht
          rcases Finset.mem_inter.mp ht with ⟨htnbr, htu⟩
          refine Finset.mem_erase.mpr ⟨fun htw => ?_, htnbr⟩
          subst htw
          rcases Finset.mem_union.mp htu with hxy | hvs
          · exact hw'_not_xy hxy
          · exact hw'_not_vs' hvs
        have hw'_in_nbr : w'.1 ∈ G.neighborFinset v'.1 :=
          (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G').mp hw'_nbr)
        have her_card := Finset.card_erase_lt_of_mem hw'_in_nbr
        have hcle := (Finset.card_le_card hsub_er).trans_lt her_card
        rw [G.card_neighborFinset_eq_degree, hreg v'.1] at hcle
        exact hcle
    exact hgen [] rest' rfl
  let c₀ : V → Fin Δ := fun _ => ⟨0, by omega⟩
  have hc₀ : ProperOn G ({x, y} : Finset V) c₀ := by
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
      rcases Finset.mem_insert.mp hv with rfl | hv2
    · exact False.elim (G.ne_of_adj hadj rfl)
    · have : v = y := by simpa using hv2
      subst this; exact absurd hadj hxy_nadj
    · have : u = y := by simpa using hu2
      subst this; exact absurd hadj.symm hxy_nadj
    · have h1 : u = y := by simpa using hu2
      have h2 : v = y := by simpa using hv2
      subst h1; subst h2; exact False.elim (G.ne_of_adj hadj rfl)
  rcases greedy_extend_list G Δ {x, y} rest hrest_nd hdisj_xy c₀ hc₀ hdeg_ord
    with ⟨col₁, hprop₁, heq₁⟩
  let S_all := ({x, y} : Finset V) ∪ rest.toFinset
  have hS_cov : ∀ v : V, v ≠ z → v ∈ S_all := by
    intro v hvz
    by_cases hvx : v = x
    · subst hvx; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · by_cases hvy : v = y
      · subst hvy; exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine Finset.mem_union_right _ ?_
        have hvL : (⟨v, hvx, hvy⟩ : V') ∈ L' := hL_mem ⟨v, hvx, hvy⟩
        rw [hL'_split] at hvL
        rcases List.mem_cons.mp hvL with hzeq | hvrest
        · exfalso; exact hvz (congrArg Subtype.val hzeq)
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨v, hvx, hvy⟩, hvrest, rfl⟩)
  let used_z := (G.neighborFinset z).image col₁
  have hx_nbr : x ∈ G.neighborFinset z := (mem_neighborFinset_iff G).mpr hxz.symm
  have hy_nbr : y ∈ G.neighborFinset z := (mem_neighborFinset_iff G).mpr hzy
  have heq_xy_col : col₁ x = col₁ y := by
    rw [heq₁ x (Finset.mem_insert_self _ _),
      heq₁ y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))]
  have hused_z : used_z.card < Δ := by
    have hlt := card_image_lt_of_eq (G.neighborFinset z) col₁ hx_nbr hy_nbr hxy_ne heq_xy_col
    rw [G.card_neighborFinset_eq_degree, hreg z] at hlt
    exact hlt
  have hcz_ex : (Finset.univ \ used_z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin Δ)) ⊆ used_z :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcle
    omega
  rcases hcz_ex with ⟨cz, hcz⟩
  have hcz_not : cz ∉ used_z := (Finset.mem_sdiff.mp hcz).2
  let col_final := Function.update col₁ z cz
  refine colorable_of_properOn_univ G col_final fun u _ v _ hadj => ?_
  by_cases hu : u = z <;> by_cases hv : v = z
  · exact False.elim (G.ne_of_adj hadj (hu.trans hv.symm))
  · subst hu
    dsimp only [col_final]
    rw [Function.update_self, Function.update_of_ne (fun h => hv h)]
    intro heq
    exact hcz_not (Finset.mem_image.mpr ⟨v, (mem_neighborFinset_iff G).mpr hadj, heq.symm⟩)
  · subst hv
    dsimp only [col_final]
    rw [Function.update_self, Function.update_of_ne (fun h => hu h)]
    intro heq
    exact hcz_not (Finset.mem_image.mpr ⟨u, (mem_neighborFinset_iff G).mpr hadj.symm, heq⟩)
  · dsimp only [col_final]
    rw [Function.update_of_ne hu, Function.update_of_ne hv]
    exact hprop₁ u (hS_cov u hu) v (hS_cov v hv) hadj

lemma brooks_by_card (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = n → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ Δ → G.CliqueFree (Δ + 1) → G.Colorable Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hcard G _ hmax hfree
    by_contra hnotcol
    have hsub : ∀ S : Finset V, S.card < Fintype.card V →
        (G.induce {v : V | v ∈ S}).Colorable Δ := by
      intro S hScard
      let decS : DecidablePred (fun v : V => v ∈ ({v : V | v ∈ S} : Set V)) :=
        fun v => inferInstanceAs (Decidable (v ∈ S))
      let instF : Fintype ↥({v : V | v ∈ S} : Set V) := @Subtype.fintype V _ decS _
      let instD : DecidableEq ↥({v : V | v ∈ S} : Set V) := Subtype.instDecidableEq
      let instR : DecidableRel (G.induce {v : V | v ∈ S}).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
      have hcard_S : @Fintype.card ↥({v : V | v ∈ S} : Set V) instF = S.card := by
        simp [instF, Fintype.card_coe]
      have hmax_S : @SimpleGraph.maxDegree ↥({v : V | v ∈ S} : Set V)
          (G.induce {v : V | v ∈ S}) instF instR ≤ Δ :=
        (@induce_maxDegree_le V _ _ G _ {v : V | v ∈ S} instF instD instR).trans hmax
      have hfree_S : (G.induce {v : V | v ∈ S}).CliqueFree (Δ + 1) :=
        induce_cliqueFree G {v : V | v ∈ S} hfree
      exact @ih S.card (by omega) ↥({v : V | v ∈ S} : Set V) instF instD hcard_S
        (G.induce {v : V | v ∈ S}) instR hmax_S hfree_S
    have hreg := brooks_regular G hmax hnotcol hsub
    have hcard_big := brooks_card_ge G hreg hfree hnotcol
    have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hconn := brooks_connected G hne_V hnotcol hsub
    have h2conn := brooks_two_connected G hcard_big hnotcol hsub
    rcases brooks_find_triple G hΔ hreg hcard_big hconn h2conn hne_V with
      ⟨x, y, z, hxy_ne, hxy_nadj, hxz, hzy, hGxy_conn⟩
    exact hnotcol (brooks_bfs_color G hΔ hreg hxy_ne hxy_nadj hxz hzy hGxy_conn)

theorem brooks_theorem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 3 ≤ G.maxDegree) (hfree : G.CliqueFree (G.maxDegree + 1)) :
    G.Colorable G.maxDegree :=
  brooks_by_card G.maxDegree hΔ (Fintype.card V) V rfl G le_rfl hfree

lemma card_image_le_sub_two_of_disj {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) {a₁ b₁ a₂ b₂ : α}
    (ha₁ : a₁ ∈ s) (hb₁ : b₁ ∈ s) (ha₂ : a₂ ∈ s) (hb₂ : b₂ ∈ s)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hb_ne : b₁ ≠ b₂)
    (hb1a2 : b₁ ≠ a₂) (hb2a1 : b₂ ≠ a₁)
    (hf₁ : f a₁ = f b₁) (hf₂ : f a₂ = f b₂) :
    (s.image f).card ≤ s.card - 2 := by
  have him : s.image f = ((s.erase b₁).erase b₂).image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hx1 : x = b₁
      · subst hx1
        exact ⟨a₁, ⟨hb2a1.symm, hab₁, ha₁⟩, hf₁⟩
      · by_cases hx2 : x = b₂
        · subst hx2
          exact ⟨a₂, ⟨hab₂, hb1a2.symm, ha₂⟩, hf₂⟩
        · exact ⟨x, ⟨hx2, hx1, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.2.2, rfl⟩
  rw [him]
  have hcard_er : ((s.erase b₁).erase b₂).card ≤ s.card - 2 := by
    have hb₂' : b₂ ∈ s.erase b₁ := Finset.mem_erase.mpr ⟨hb_ne.symm, hb₂⟩
    rw [Finset.card_erase_of_mem hb₂', Finset.card_erase_of_mem hb₁]
    omega
  exact Finset.card_image_le.trans hcard_er

lemma card_image_le_sub_two_of_ne_colors {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) {a₁ b₁ a₂ b₂ : α}
    (ha₁ : a₁ ∈ s) (hb₁ : b₁ ∈ s) (ha₂ : a₂ ∈ s) (hb₂ : b₂ ∈ s)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hf₁ : f a₁ = f b₁) (hf₂ : f a₂ = f b₂) (hc : f a₁ ≠ f a₂) :
    (s.image f).card ≤ s.card - 2 := by
  refine card_image_le_sub_two_of_disj s f ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ ?_ ?_ ?_ hf₁ hf₂
  · intro heq; apply hc; rw [hf₁, hf₂, heq]
  · intro heq; apply hc; rw [hf₁, heq]
  · intro heq; apply hc; rw [hf₂, heq]

lemma properOn_update_avail {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (S : Finset V) (col : V → Fin q)
    (hprop : ProperOn G S col) {v : V}
    (hlt : ((G.neighborFinset v ∩ S).image col).card < q) :
    ∃ c : Fin q, ProperOn G (insert v S) (Function.update col v c) := by
  have hdiff : (Finset.univ \ (G.neighborFinset v ∩ S).image col).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : (G.neighborFinset v ∩ S).image col ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    omega
  rcases hdiff with ⟨c, hc⟩
  have hc_not : c ∉ (G.neighborFinset v ∩ S).image col := (Finset.mem_sdiff.mp hc).2
  refine ⟨c, ?_⟩
  intro x hx y hy hadj
  rcases Finset.mem_insert.mp hx with rfl | hxS <;>
    rcases Finset.mem_insert.mp hy with rfl | hyS
  · exact absurd rfl (G.ne_of_adj hadj)
  · have hne : y ≠ x := (G.ne_of_adj hadj).symm
    rw [Function.update_self, Function.update_of_ne hne]
    intro heq
    exact hc_not (Finset.mem_image.mpr
      ⟨y, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hyS⟩, heq.symm⟩)
  · have hne : x ≠ y := G.ne_of_adj hadj
    rw [Function.update_self, Function.update_of_ne hne]
    intro heq
    exact hc_not (Finset.mem_image.mpr
      ⟨x, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj.symm, hxS⟩, heq⟩)
  · by_cases hxv : x = v
    · subst hxv
      have hne : y ≠ x := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hne]
      intro heq
      exact hc_not (Finset.mem_image.mpr
        ⟨y, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hyS⟩, heq.symm⟩)
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        intro heq
        exact hc_not (Finset.mem_image.mpr
          ⟨x, Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj.symm, hxS⟩, heq⟩)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hprop x hxS y hyS hadj

lemma greedy_color_avoiding_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) (S_base U R : Finset V)
    (hdisj_RU : Disjoint R U) (hdisj_RS : Disjoint R S_base)
    (h2 : ∀ u ∈ U, 2 ≤ (G.neighborFinset u ∩ R).card) (col : V → Fin (Δ - 1))
    (hprop : ProperOn G S_base col) :
    ∃ col' : V → Fin (Δ - 1),
      ProperOn G (S_base ∪ U) col' ∧ ∀ v ∈ S_base, col' v = col v := by
  induction U using Finset.induction_on with
  | empty => exact ⟨col, by simpa using hprop, fun _ _ => rfl⟩
  | @insert u U' hu ih =>
    have hdisj_RU' : Disjoint R U' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert u U') hdisj_RU
    have h2' : ∀ w ∈ U', 2 ≤ (G.neighborFinset w ∩ R).card :=
      fun w hw => h2 w (Finset.mem_insert_of_mem hw)
    rcases ih hdisj_RU' h2' with ⟨col₁, hprop₁, heq₁⟩
    by_cases huS : u ∈ S_base
    · refine ⟨col₁, ?_, heq₁⟩
      have heq_set : S_base ∪ insert u U' = S_base ∪ U' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro (h | rfl | h); exacts [Or.inl h, Or.inl huS, Or.inr h],
          fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))⟩
      rw [heq_set]; exact hprop₁
    · have hsub_disj : G.neighborFinset u ∩ (S_base ∪ U') ⊆
          G.neighborFinset u \ (G.neighborFinset u ∩ R) := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwn, hwsu⟩
        refine Finset.mem_sdiff.mpr ⟨hwn, fun hwR => ?_⟩
        have hwR' : w ∈ R := (Finset.mem_inter.mp hwR).2
        rcases Finset.mem_union.mp hwsu with hwS | hwU'
        · exact Finset.disjoint_left.mp hdisj_RS hwR' hwS
        · exact Finset.disjoint_left.mp hdisj_RU' hwR' hwU'
      have h2u := h2 u (Finset.mem_insert_self u U')
      have hdeg_u := (G.degree_le_maxDegree u).trans hmax
      rw [← G.card_neighborFinset_eq_degree] at hdeg_u
      have hbr : (G.neighborFinset u ∩ R).card ≤ (G.neighborFinset u).card :=
        Finset.card_le_card Finset.inter_subset_left
      have hcard_lt : ((G.neighborFinset u ∩ (S_base ∪ U')).image col₁).card < Δ - 1 := by
        refine Finset.card_image_le.trans_lt ?_
        have hle := Finset.card_le_card hsub_disj
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left] at hle
        omega
      rcases properOn_update_avail G (S_base ∪ U') col₁ hprop₁ hcard_lt with ⟨c, hpc⟩
      have heq_set : S_base ∪ insert u U' = insert u (S_base ∪ U') := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨Function.update col₁ u c, heq_set ▸ hpc, fun v hv => ?_⟩
      have hvu : v ≠ u := fun heq => huS (heq ▸ hv)
      rw [Function.update_of_ne hvu]
      exact heq₁ v hv

lemma greedy_color_repeated {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) (S_base U : Finset V)
    (col : V → Fin (Δ - 1))
    (hrep : ∀ u ∈ U, ∃ a₁ b₁ a₂ b₂,
      a₁ ∈ G.neighborFinset u ∩ S_base ∧ b₁ ∈ G.neighborFinset u ∩ S_base ∧
      a₂ ∈ G.neighborFinset u ∩ S_base ∧ b₂ ∈ G.neighborFinset u ∩ S_base ∧
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ col a₁ = col b₁ ∧ col a₂ = col b₂ ∧ col a₁ ≠ col a₂)
    (hprop : ProperOn G S_base col) :
    ∃ col' : V → Fin (Δ - 1),
      ProperOn G (S_base ∪ U) col' ∧ ∀ v ∈ S_base, col' v = col v := by
  induction U using Finset.induction_on with
  | empty => exact ⟨col, by simpa using hprop, fun _ _ => rfl⟩
  | @insert u U' hu ih =>
    have hrep' : ∀ w ∈ U', ∃ a₁ b₁ a₂ b₂,
        a₁ ∈ G.neighborFinset w ∩ S_base ∧ b₁ ∈ G.neighborFinset w ∩ S_base ∧
        a₂ ∈ G.neighborFinset w ∩ S_base ∧ b₂ ∈ G.neighborFinset w ∩ S_base ∧
        a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ col a₁ = col b₁ ∧ col a₂ = col b₂ ∧ col a₁ ≠ col a₂ :=
      fun w hw => hrep w (Finset.mem_insert_of_mem hw)
    rcases ih hrep' with ⟨col₁, hprop₁, heq₁⟩
    by_cases huS : u ∈ S_base
    · refine ⟨col₁, ?_, heq₁⟩
      have heq_set : S_base ∪ insert u U' = S_base ∪ U' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro (h | rfl | h); exacts [Or.inl h, Or.inl huS, Or.inr h],
          fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))⟩
      rw [heq_set]; exact hprop₁
    · rcases hrep u (Finset.mem_insert_self u U') with
        ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hab₁, hab₂, h1, h2, hne⟩
      have hsub : G.neighborFinset u ∩ S_base ⊆ G.neighborFinset u ∩ (S_base ∪ U') :=
        Finset.inter_subset_inter_left Finset.subset_union_left
      have ha₁' := hsub ha₁
      have hb₁' := hsub hb₁
      have ha₂' := hsub ha₂
      have hb₂' := hsub hb₂
      have ha₁_eq := heq₁ a₁ (Finset.mem_inter.mp ha₁).2
      have hb₁_eq := heq₁ b₁ (Finset.mem_inter.mp hb₁).2
      have ha₂_eq := heq₁ a₂ (Finset.mem_inter.mp ha₂).2
      have hb₂_eq := heq₁ b₂ (Finset.mem_inter.mp hb₂).2
      have hlt2 := card_image_le_sub_two_of_ne_colors (G.neighborFinset u ∩ (S_base ∪ U')) col₁
        ha₁' hb₁' ha₂' hb₂' hab₁ hab₂ (by rw [ha₁_eq, hb₁_eq, h1])
        (by rw [ha₂_eq, hb₂_eq, h2]) (by rw [ha₁_eq, ha₂_eq]; exact hne)
      have hcard_le : (G.neighborFinset u ∩ (S_base ∪ U')).card ≤ Δ := by
        have hd := G.degree_le_maxDegree u
        rw [← G.card_neighborFinset_eq_degree] at hd
        exact (Finset.card_le_card Finset.inter_subset_left).trans (hd.trans hmax)
      have hdeg_pos : 2 ≤ (G.neighborFinset u ∩ (S_base ∪ U')).card := by
        by_contra hlt2'
        have hlt2'' : (G.neighborFinset u ∩ (S_base ∪ U')).card ≤ 1 := by omega
        rcases Finset.card_le_one.mp hlt2'' a₁ ha₁' b₁ hb₁' with rfl
        exact hab₁ rfl
      have hcard_lt : ((G.neighborFinset u ∩ (S_base ∪ U')).image col₁).card < Δ - 1 := by omega
      rcases properOn_update_avail G (S_base ∪ U') col₁ hprop₁ hcard_lt with ⟨c, hpc⟩
      have heq_set : S_base ∪ insert u U' = insert u (S_base ∪ U') := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨Function.update col₁ u c, heq_set ▸ hpc, fun v hv => ?_⟩
      have hvu : v ≠ u := fun heq => huS (heq ▸ hv)
      rw [Function.update_of_ne hvu]
      exact heq₁ v hv

def deleteGraph {V : Type} (G : SimpleGraph V) (D : Finset V) : SimpleGraph {v : V // v ∉ D} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

instance deleteGraph_decRel {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    DecidableRel (deleteGraph G D).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

lemma deleteGraph_maxDegree_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : (deleteGraph G D).maxDegree ≤ G.maxDegree := by
  by_cases hne : Nonempty {v : V // v ∉ D}
  · obtain ⟨v, hv⟩ := (deleteGraph G D).exists_maximal_degree_vertex
    rw [hv]
    have hcard : ((deleteGraph G D).neighborFinset v).card ≤ (G.neighborFinset v.1).card := by
      have hinj : ((deleteGraph G D).neighborFinset v).image Subtype.val ⊆
          G.neighborFinset v.1 := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        exact (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff (deleteGraph G D)).mp hu)
      rw [← Finset.card_image_of_injective _ Subtype.coe_injective]
      exact Finset.card_le_card hinj
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard.trans (G.degree_le_maxDegree v.1)
  · have h0 : (deleteGraph G D).maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext ⟨u, hu⟩ ⟨v, hv⟩
      exact absurd ⟨u, hu⟩ hne
    omega

lemma deleteGraph_cliqueFree {V : Type} (G : SimpleGraph V) (D : Finset V) {k : ℕ}
    (hk : G.CliqueFree k) : (deleteGraph G D).CliqueFree k := by
  intro s hs
  classical
  have hcl : G.IsNClique k (s.image Subtype.val) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun heq => hab (congrArg Subtype.val heq))
    · rw [Finset.card_image_of_injective s Subtype.coe_injective, hs.2]
  exact hk (s.image Subtype.val) hcl

lemma contractGraph_cliqueFree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (S : V → Finset V) {Δ : ℕ} (hfree : G.CliqueFree Δ)
    (hlow : ∀ u : {v : V // v ∉ D}, S u.1 ≠ {u.1} → (contractGraph G D S).degree u < Δ - 1) :
    (contractGraph G D S).CliqueFree Δ := by
  intro s hs
  have hsingleton : ∀ x ∈ s, S x.1 = {x.1} := by
    intro x hx
    by_contra hne
    have hdeg_ge : Δ - 1 ≤ (contractGraph G D S).degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : s.erase x ⊆ (contractGraph G D S).neighborFinset x := by
        intro y hy
        rw [Finset.mem_erase] at hy
        exact (mem_neighborFinset_iff _).mpr (hs.1 hx hy.2 hy.1.symm)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx, hs.2] at hc
      exact hc
    exact absurd hdeg_ge (not_le_of_gt (hlow x hne))
  have hcl : G.IsNClique Δ (s.image Subtype.val) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have hadj := hs.1 ha' hb' (fun heq => hab (congrArg Subtype.val heq))
      rcases hadj.2 with ⟨x, hx, y, hy, hxy⟩
      rw [hsingleton a' ha', Finset.mem_singleton] at hx
      rw [hsingleton b' hb', Finset.mem_singleton] at hy
      subst hx; subst hy; exact hxy
    · rw [Finset.card_image_of_injective s Subtype.coe_injective, hs.2]
  exact hfree (s.image Subtype.val) hcl

lemma contractGraph_degree_le_inj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (S : V → Finset V) (x : {v : V // v ∉ D})
    (ψ : {v : V // v ∉ D} → V)
    (hmap : ∀ y ∈ (contractGraph G D S).neighborFinset x, ψ y ∈ G.neighborFinset x.1)
    (hinj : ∀ y₁ ∈ (contractGraph G D S).neighborFinset x,
      ∀ y₂ ∈ (contractGraph G D S).neighborFinset x, ψ y₁ = ψ y₂ → y₁ = y₂) :
    (contractGraph G D S).degree x ≤ G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun z hz => ?_
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  exact hmap y hy

structure MinCE (Δ : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  (hΔ : 10 ^ 14 ≤ Δ)
  (hmax : G.maxDegree ≤ Δ)
  (hfree : G.CliqueFree Δ)
  (hnot : ¬ G.Colorable (Δ - 1))
  (hmin : ∀ (V' : Type) [Fintype V'] [DecidableEq V'],
    Fintype.card V' < Fintype.card V →
    ∀ (G' : SimpleGraph V') [DecidableRel G'.Adj],
    G'.maxDegree ≤ Δ → G'.CliqueFree Δ → G'.Colorable (Δ - 1))

lemma maxDegree_le_of_forall {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (h : ∀ v : V, G.degree v ≤ d) : G.maxDegree ≤ d := by
  by_cases hne : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]; exact h v
  · rw [not_nonempty_iff] at hne
    have h0 : G.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext u v; exact False.elim (hne.false u)
    omega

lemma card_compl_lt_of_nonempty {V : Type} [Fintype V] [DecidableEq V] (D : Finset V)
    (hD : D.Nonempty) : Fintype.card {v : V // v ∉ D} < Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : D.card ≤ Fintype.card V := Finset.card_le_univ D
  have hpos : 0 < D.card := hD.card_pos
  omega

lemma mince_color_delete {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (D : Finset V) (hD : D.Nonempty) :
    (deleteGraph G D).Colorable (Δ - 1) :=
  M.hmin {v : V // v ∉ D} (card_compl_lt_of_nonempty D hD) (deleteGraph G D)
    ((deleteGraph_maxDegree_le G D).trans M.hmax) (deleteGraph_cliqueFree G D M.hfree)

lemma mince_color_contract {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (D : Finset V) (hD : D.Nonempty) (S : V → Finset V)
    (hmax' : (contractGraph G D S).maxDegree ≤ Δ)
    (hfree' : (contractGraph G D S).CliqueFree Δ) :
    (contractGraph G D S).Colorable (Δ - 1) :=
  M.hmin {v : V // v ∉ D} (card_compl_lt_of_nonempty D hD) (contractGraph G D S) hmax' hfree'

lemma mince_color_addEdge_delete {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (D : Finset V) (hD : D.Nonempty)
    (a b : {v : V // v ∉ D})
    (hmax' : (addEdge (deleteGraph G D) a b).maxDegree ≤ Δ)
    (hfree' : (addEdge (deleteGraph G D) a b).CliqueFree Δ) :
    (addEdge (deleteGraph G D) a b).Colorable (Δ - 1) :=
  M.hmin {v : V // v ∉ D} (card_compl_lt_of_nonempty D hD)
    (addEdge (deleteGraph G D) a b) hmax' hfree'

lemma mince_min_degree {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) : ∀ v : V, Δ - 1 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hle : G.degree v ≤ Δ - 2 := by omega
  rcases mince_color_delete M {v} (Finset.singleton_nonempty v) with ⟨col⟩
  let col0 : V → Fin (Δ - 1) := fun w =>
    if hw : w = v then ⟨0, by have := M.hΔ; omega⟩
    else col ⟨w, by simpa using hw⟩
  have hprop0 : ProperOn G (Finset.univ.erase v) col0 := by
    intro a ha b hb hadj
    have ha_ne : a ≠ v := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ v := (Finset.mem_erase.mp hb).1
    dsimp only [col0]
    simp only [ha_ne, hb_ne, ↓reduceDIte]
    exact col.valid hadj
  have hcard_lt : ((G.neighborFinset v ∩ Finset.univ.erase v).image col0).card < Δ - 1 := by
    refine Finset.card_image_le.trans_lt ?_
    refine (Finset.card_le_card Finset.inter_subset_left).trans_lt ?_
    rw [G.card_neighborFinset_eq_degree]
    have := M.hΔ; omega
  rcases properOn_update_avail G (Finset.univ.erase v) col0 hprop0 hcard_lt with ⟨c, hpc⟩
  apply M.hnot
  refine colorable_of_properOn_univ G (Function.update col0 v c) fun a _ b _ hadj => ?_
  have ha : a ∈ insert v (Finset.univ.erase v) := by simp
  have hb : b ∈ insert v (Finset.univ.erase v) := by simp
  exact hpc a ha b hb hadj

lemma mince_max_degree {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) : G.maxDegree = Δ := by
  by_contra hne
  have hlt : G.maxDegree ≤ Δ - 1 := by have := M.hmax; omega
  by_cases hlt2 : G.maxDegree < Δ - 1
  · exact M.hnot (colorable_of_maxDegree_lt G hlt2)
  · have heq : G.maxDegree = Δ - 1 := by omega
    have hΔ3 : 3 ≤ G.maxDegree := by have := M.hΔ; omega
    have hfree' : G.CliqueFree (G.maxDegree + 1) := by
      have : G.maxDegree + 1 = Δ := by have := M.hΔ; omega
      rw [this]; exact M.hfree
    have hcol := brooks_theorem G hΔ3 hfree'
    rw [heq] at hcol
    exact M.hnot hcol

def badNbrs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Finset V) (Δ : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v \ K).filter fun u => Δ - K.card + 4 ≤ (G.neighborFinset u ∩ K).card

lemma mince_extend_clique_xv {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (S_base : Finset V) (hcov : Finset.univ \ K ⊆ S_base) (col0 : V → Fin (Δ - 1))
    (hprop0 : ProperOn G S_base col0) {x v : V} (hxK : x ∈ K) (hv : v ∈ K) (hxv : x ≠ v)
    (hx_not : x ∉ S_base) (hv_not : v ∉ S_base)
    {ax bx : V} (hax : ax ∈ G.neighborFinset x ∩ S_base) (hbx : bx ∈ G.neighborFinset x ∩ S_base)
    (habx : ax ≠ bx) (hcolx : col0 ax = col0 bx)
    (hv_lt : ∀ col : V → Fin (Δ - 1),
      (∀ z ∈ S_base, col z = col0 z) →
      ((G.neighborFinset v ∩ Finset.univ.erase v).image col).card < Δ - 1) :
    False := by
  let U := ((K \ S_base).erase x).erase v
  let R := ({x, v} : Finset V)
  have hdisj_RU : Disjoint R U := by
    refine Finset.disjoint_left.mpr fun z hz hu => ?_
    rcases Finset.mem_insert.mp hz with hzx | hzv
    · rw [hzx] at hu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl
    · rw [show z = v from by simpa using hzv] at hu
      exact (Finset.mem_erase.mp hu).1 rfl
  have hdisj_RS : Disjoint R S_base := by
    refine Finset.disjoint_left.mpr fun z hz hs => ?_
    rcases Finset.mem_insert.mp hz with hzx | hzv
    · exact hx_not (hzx ▸ hs)
    · exact hv_not ((by simpa using hzv : z = v) ▸ hs)
  have h2U : ∀ u ∈ U, 2 ≤ (G.neighborFinset u ∩ R).card := by
    intro u hu
    have hu_nv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hu_nx : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huK : u ∈ K := (Finset.mem_sdiff.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).1
    have hsubR : R ⊆ G.neighborFinset u ∩ R := by
      intro t ht
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr ?_, ht⟩
      rcases Finset.mem_insert.mp ht with rfl | htv
      · exact hK_cl huK hxK hu_nx
      · rw [show t = v from by simpa using htv]; exact hK_cl huK hv hu_nv
    have hcardR : R.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simpa using hxv
    exact hcardR ▸ Finset.card_le_card hsubR
  rcases greedy_color_avoiding_two G M.hmax S_base U R hdisj_RU hdisj_RS h2U col0 hprop0 with
    ⟨col₁, hprop₁, heq₁⟩
  have hS1_eq : S_base ∪ U = Finset.univ \ R := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      U, R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hzS | ⟨hzv, hzx, hzK, _⟩)
      · rintro (rfl | rfl)
        · exact hx_not hzS
        · exact hv_not hzS
      · rintro (rfl | rfl) <;> contradiction
    · intro hzR
      have hzx : z ≠ x := fun h => hzR (Or.inl h)
      have hzv : z ≠ v := fun h => hzR (Or.inr h)
      by_cases hzS : z ∈ S_base
      · exact Or.inl hzS
      · have hzK : z ∈ K := by
          by_contra hznK
          exact hzS (hcov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hznK⟩))
        exact Or.inr ⟨hzv, hzx, hzK, hzS⟩
  rw [hS1_eq] at hprop₁
  have hx_lt : ((G.neighborFinset x ∩ (Finset.univ \ R)).image col₁).card < Δ - 1 := by
    have hsubS : S_base ⊆ Finset.univ \ R := by
      intro z hzS; rw [← hS1_eq]; exact Finset.mem_union_left _ hzS
    have hax' : ax ∈ G.neighborFinset x ∩ (Finset.univ \ R) :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hax).1, hsubS (Finset.mem_inter.mp hax).2⟩
    have hbx' : bx ∈ G.neighborFinset x ∩ (Finset.univ \ R) :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hbx).1, hsubS (Finset.mem_inter.mp hbx).2⟩
    have heq_ab : col₁ ax = col₁ bx := by
      rw [heq₁ ax (Finset.mem_inter.mp hax).2, heq₁ bx (Finset.mem_inter.mp hbx).2, hcolx]
    have hlt := card_image_lt_of_eq (G.neighborFinset x ∩ (Finset.univ \ R)) col₁
      hax' hbx' habx heq_ab
    have hsub_er : G.neighborFinset x ∩ (Finset.univ \ R) ⊆ (G.neighborFinset x).erase v := by
      intro t ht
      refine Finset.mem_erase.mpr ⟨fun htv => ?_, (Finset.mem_inter.mp ht).1⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ht).2).2
        (htv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hv_nbr : v ∈ G.neighborFinset x :=
      (mem_neighborFinset_iff G).mpr (hK_cl hxK hv hxv)
    have hc_le := Finset.card_le_card hsub_er
    rw [Finset.card_erase_of_mem hv_nbr, G.card_neighborFinset_eq_degree] at hc_le
    have := (G.degree_le_maxDegree x).trans M.hmax
    have := M.hΔ
    omega
  rcases properOn_update_avail G (Finset.univ \ R) col₁ hprop₁ hx_lt with ⟨cx, hprop₂⟩
  let col₂ := Function.update col₁ x cx
  have heq₂ : ∀ z ∈ S_base, col₂ z = col0 z := fun z hz => by
    have hzx : z ≠ x := fun h => hx_not (h ▸ hz)
    dsimp only [col₂]
    rw [Function.update_of_ne hzx]
    exact heq₁ z hz
  have hS2_eq : insert x (Finset.univ \ R) = Finset.univ.erase v := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase, R, Finset.mem_singleton]
    constructor
    · rintro (rfl | hn)
      · exact ⟨hxv, trivial⟩
      · exact ⟨fun h => hn (Or.inr h), trivial⟩
    · rintro ⟨hzv, _⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · refine Or.inr ?_; rintro (h1 | h2) <;> contradiction
  rw [hS2_eq] at hprop₂
  rcases properOn_update_avail G (Finset.univ.erase v) col₂ hprop₂ (hv_lt col₂ heq₂) with
    ⟨cv, hprop₃⟩
  apply M.hnot
  refine colorable_of_properOn_univ G (Function.update col₂ v cv) fun a _ b _ hadj => ?_
  have huniv : ∀ t : V, t ∈ insert v (Finset.univ.erase v) := fun t => by simp
  exact hprop₃ a (huniv a) b (huniv b) hadj

lemma lemma_2_5_deg_lt {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_size : 4 * Δ / 5 + 1 ≤ K.card) (hK_le : K.card ≤ Δ - 1)
    (hmax_K : ∀ u ∉ K, ¬ (K ⊆ G.neighborFinset u)) {v : V} (hv : v ∈ K)
    (hdegv : G.degree v = Δ - 1) :
    (badNbrs G K Δ v).card = 0 := by
  classical
  rw [Finset.card_eq_zero]
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨u₁, hu₁⟩
  simp only [badNbrs, Finset.mem_filter, Finset.mem_sdiff] at hu₁
  rcases hu₁ with ⟨⟨hu₁_nbr, hu₁_not⟩, hu₁_cnt⟩
  have hvu₁ : G.Adj v u₁ := (mem_neighborFinset_iff G).mp hu₁_nbr
  have hw₁_ex : (K \ G.neighborFinset u₁).Nonempty := by
    by_contra hemp
    exact hmax_K u₁ hu₁_not (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hemp))
  rcases hw₁_ex with ⟨w₁, hw₁_mem⟩
  have hw₁ : w₁ ∈ K := (Finset.mem_sdiff.mp hw₁_mem).1
  have hw₁_nadj : ¬ G.Adj u₁ w₁ := fun hadj =>
    (Finset.mem_sdiff.mp hw₁_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
  have hw₁_ne_v : w₁ ≠ v := fun heq => hw₁_nadj (heq ▸ hvu₁.symm)
  have hx_ex : ((G.neighborFinset u₁ ∩ K).erase v).Nonempty := by
    rw [← Finset.card_pos]
    have hcard_er : (G.neighborFinset u₁ ∩ K).card - 1 ≤
        ((G.neighborFinset u₁ ∩ K).erase v).card := Finset.pred_card_le_card_erase
    omega
  rcases hx_ex with ⟨x, hx_mem⟩
  have hx_nv : x ≠ v := (Finset.mem_erase.mp hx_mem).1
  have hx_u₁ : G.Adj u₁ x := (mem_neighborFinset_iff G).mp
    (Finset.mem_inter.mp (Finset.mem_erase.mp hx_mem).2).1
  have hxK : x ∈ K := (Finset.mem_inter.mp (Finset.mem_erase.mp hx_mem).2).2
  have hx_ne_w₁ : x ≠ w₁ := fun heq => hw₁_nadj (heq ▸ hx_u₁)
  let S : V → Finset V := fun z => if z = u₁ then {u₁, w₁} else {z}
  let G' := contractGraph G K S
  let u₁' : {z : V // z ∉ K} := ⟨u₁, hu₁_not⟩
  have hu₁_deg : G'.degree u₁' < Δ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset u₁').image Subtype.val ⊆
        (G.neighborFinset u₁ \ K) ∪ (G.neighborFinset w₁ \ K) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      have hadj := (mem_neighborFinset_iff G').mp hy'
      rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
      have hy_ne : y'.1 ≠ u₁ := fun h => hadj.1 (Subtype.ext h.symm)
      have hb_eq : b = y'.1 := by simpa [S, hy_ne] using hb
      subst hb_eq
      simp only [S, u₁', ite_true, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y'.2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y'.2⟩)
    have hc_im : (G'.neighborFinset u₁').card =
        ((G'.neighborFinset u₁').image Subtype.val).card :=
      (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
    rw [hc_im]
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_u₁ := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) K
    have hd_u₁ := (G.degree_le_maxDegree u₁).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd_u₁
    have hK_er : K.erase w₁ ⊆ G.neighborFinset w₁ ∩ K := fun t ht =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
        (hK_cl hw₁ (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
        (Finset.mem_erase.mp ht).2⟩
    have hs_w₁ := Finset.card_sdiff_add_card_inter (G.neighborFinset w₁) K
    have hd_w₁ := (G.degree_le_maxDegree w₁).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd_w₁
    have hce := Finset.card_le_card hK_er
    rw [Finset.card_erase_of_mem hw₁] at hce
    omega
  have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall G' fun z => by
    by_cases hzu : z.1 = u₁
    · rw [show z = u₁' from Subtype.ext hzu]; exact hu₁_deg.le.trans (Nat.sub_le Δ 1)
    · let ψ : {t : V // t ∉ K} → V := fun y =>
        if y.1 = u₁ ∧ ¬ G.Adj z.1 u₁ then w₁ else y.1
      refine (contractGraph_degree_le_inj G K S z ψ ?_ ?_).trans
        ((G.degree_le_maxDegree z.1).trans M.hmax)
      · intro y hy
        have hadj := (mem_neighborFinset_iff G').mp hy
        rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
        have ha_eq : a = z.1 := by simpa [S, hzu] using ha
        subst ha_eq
        by_cases hyu : y.1 = u₁
        · simp only [S, hyu, ite_true, Finset.mem_insert, Finset.mem_singleton] at hb
          by_cases hzu_adj : G.Adj z.1 u₁
          · dsimp only [ψ]; simp only [hyu, hzu_adj, not_true_eq_false, and_false, ↓reduceIte]
            exact (mem_neighborFinset_iff G).mpr (hyu ▸ hzu_adj)
          · dsimp only [ψ]; simp only [hyu, hzu_adj, not_false_eq_true, and_self, ↓reduceIte]
            rcases hb with rfl | rfl
            · exact absurd hab hzu_adj
            · exact (mem_neighborFinset_iff G).mpr hab
        · have hb_eq : b = y.1 := by simpa [S, hyu] using hb
          subst hb_eq
          dsimp only [ψ]; simp only [hyu, false_and, ↓reduceIte]
          exact (mem_neighborFinset_iff G).mpr hab
      · intro y₁ _ y₂ _ heq
        dsimp only [ψ] at heq
        split_ifs at heq with h1 h2 h2
        · exact Subtype.ext (h1.1.trans h2.1.symm)
        · exact absurd heq (fun h => y₂.2 (h ▸ hw₁))
        · exact absurd heq (fun h => y₁.2 (h.symm ▸ hw₁))
        · exact Subtype.ext heq
  have hfree' : G'.CliqueFree Δ := contractGraph_cliqueFree G K S M.hfree fun u hu => by
    have hu_eq : u.1 = u₁ := by by_contra hne; apply hu; simp [S, hne]
    rw [show u = u₁' from Subtype.ext hu_eq]; exact hu₁_deg
  rcases mince_color_contract M K ⟨v, hv⟩ S hmax' hfree' with ⟨f'⟩
  let S_base := insert w₁ (Finset.univ \ K)
  let col0 : V → Fin (Δ - 1) := fun z =>
    if hz : z ∈ K then f' u₁' else f' ⟨z, hz⟩
  have hcol_w₁ : col0 w₁ = f' u₁' := by simp only [col0, hw₁, ↓reduceDIte]
  have hcol_out : ∀ z (hz : z ∉ K), col0 z = f' ⟨z, hz⟩ := fun z hz => by
    simp only [col0, hz, ↓reduceDIte]
  have hprop0 : ProperOn G S_base col0 := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with haw | ha_not <;>
      rcases Finset.mem_insert.mp hb with hbw | hb_not
    · exact absurd (haw.trans hbw.symm) (G.ne_of_adj hadj)
    · have hb_out : b ∉ K := (Finset.mem_sdiff.mp hb_not).2
      have hadjw : G.Adj w₁ b := haw ▸ hadj
      have hbu : b ≠ u₁ := fun heq => hw₁_nadj (heq ▸ hadjw.symm)
      rw [haw, hcol_w₁, hcol_out b hb_out]
      have hadj' : G'.Adj u₁' ⟨b, hb_out⟩ := by
        refine ⟨fun heq => hbu (congrArg Subtype.val heq).symm, w₁, ?_, b, ?_, hadjw⟩
        · simp [S, u₁']
        · simp [S, hbu]
      exact f'.valid hadj'
    · have ha_out : a ∉ K := (Finset.mem_sdiff.mp ha_not).2
      have hadjw : G.Adj a w₁ := hbw ▸ hadj
      have hau : a ≠ u₁ := fun heq => hw₁_nadj (heq ▸ hadjw)
      rw [hbw, hcol_w₁, hcol_out a ha_out]
      have hadj' : G'.Adj ⟨a, ha_out⟩ u₁' := by
        refine ⟨fun heq => hau (congrArg Subtype.val heq), a, ?_, w₁, ?_, hadjw⟩
        · simp [S, hau]
        · simp [S, u₁']
      exact f'.valid hadj'
    · have ha_out : a ∉ K := (Finset.mem_sdiff.mp ha_not).2
      have hb_out : b ∉ K := (Finset.mem_sdiff.mp hb_not).2
      rw [hcol_out a ha_out, hcol_out b hb_out]
      have hadj' : G'.Adj ⟨a, ha_out⟩ ⟨b, hb_out⟩ := by
        have hmem_S : ∀ z, z ∈ S z := fun z => by
          dsimp only [S]; split_ifs with h <;> simp [h]
        refine ⟨fun heq => G.ne_of_adj hadj (congrArg Subtype.val heq),
          a, hmem_S a, b, hmem_S b, hadj⟩
      exact f'.valid hadj'
  refine mince_extend_clique_xv M K hK_cl S_base (Finset.subset_insert w₁ (Finset.univ \ K))
    col0 hprop0 hxK hv hx_nv ?_ ?_ ?_ ?_ (fun h : u₁ = w₁ => hu₁_not (h ▸ hw₁)) ?_ ?_
  · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
    rintro (h1 | ⟨_, h2⟩)
    · exact hx_ne_w₁ h1
    · exact h2 hxK
  · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
    rintro (h1 | ⟨_, h2⟩)
    · exact hw₁_ne_v h1.symm
    · exact h2 hv
  · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hx_u₁.symm,
      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)⟩
  · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hxK hw₁ hx_ne_w₁),
      Finset.mem_insert_self w₁ _⟩
  · rw [hcol_out u₁ hu₁_not, hcol_w₁]
  · intro col heq_col
    have hu₁_in : u₁ ∈ G.neighborFinset v ∩ Finset.univ.erase v :=
      Finset.mem_inter.mpr ⟨hu₁_nbr, Finset.mem_erase.mpr
        ⟨fun h => hu₁_not (h ▸ hv), Finset.mem_univ _⟩⟩
    have hw₁_in : w₁ ∈ G.neighborFinset v ∩ Finset.univ.erase v :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hv hw₁ hw₁_ne_v.symm),
        Finset.mem_erase.mpr ⟨hw₁_ne_v, Finset.mem_univ _⟩⟩
    have heq_uw : col u₁ = col w₁ := by
      rw [heq_col u₁ (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)),
        heq_col w₁ (Finset.mem_insert_self w₁ _), hcol_out u₁ hu₁_not, hcol_w₁]
    have hlt := card_image_lt_of_eq (G.neighborFinset v ∩ Finset.univ.erase v) col
      hu₁_in hw₁_in (fun h => hu₁_not (h ▸ hw₁)) heq_uw
    have hle : (G.neighborFinset v ∩ Finset.univ.erase v).card ≤ Δ - 1 := by
      refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
      rw [G.card_neighborFinset_eq_degree, hdegv]
    omega

lemma lemma_2_5 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_size : 4 * Δ / 5 + 1 ≤ K.card) (hK_le : K.card ≤ Δ - 1)
    (hmax_K : ∀ u ∉ K, ¬ (K ⊆ G.neighborFinset u))
    (hno_ext2 : ∀ u₁ u₂ : V, u₁ ∉ K → u₂ ∉ K → u₁ ≠ u₂ → G.Adj u₁ u₂ →
      ¬ (∃ w ∈ K, K.erase w ⊆ G.neighborFinset u₁ ∧ K.erase w ⊆ G.neighborFinset u₂))
    {v : V} (hv : v ∈ K) :
    (badNbrs G K Δ v).card ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 1 < (badNbrs G K Δ v).card := by omega
  rcases Finset.one_lt_card.mp h2 with ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩
  simp only [badNbrs, Finset.mem_filter, Finset.mem_sdiff] at hu₁ hu₂
  rcases hu₁ with ⟨⟨hu₁_nbr, hu₁_not⟩, hu₁_cnt⟩
  rcases hu₂ with ⟨⟨hu₂_nbr, hu₂_not⟩, hu₂_cnt⟩
  have hvu₁ : G.Adj v u₁ := (mem_neighborFinset_iff G).mp hu₁_nbr
  have hvu₂ : G.Adj v u₂ := (mem_neighborFinset_iff G).mp hu₂_nbr
  let M₁ := K \ G.neighborFinset u₁
  let M₂ := K \ G.neighborFinset u₂
  have hM₁_ne : M₁.Nonempty := by
    by_contra hemp
    exact hmax_K u₁ hu₁_not (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hemp))
  have hM₂_ne : M₂.Nonempty := by
    by_contra hemp
    exact hmax_K u₂ hu₂_not (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hemp))
  by_cases hdiff : ∃ w₁ ∈ M₁, ∃ w₂ ∈ M₂, w₁ ≠ w₂
  · rcases hdiff with ⟨w₁, hw₁_mem, w₂, hw₂_mem, hw₁₂⟩
    have hw₁ : w₁ ∈ K := (Finset.mem_sdiff.mp hw₁_mem).1
    have hw₂ : w₂ ∈ K := (Finset.mem_sdiff.mp hw₂_mem).1
    have hw₁_nadj : ¬ G.Adj u₁ w₁ := fun hadj =>
      (Finset.mem_sdiff.mp hw₁_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
    have hw₂_nadj : ¬ G.Adj u₂ w₂ := fun hadj =>
      (Finset.mem_sdiff.mp hw₂_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
    have hw₁_nv : w₁ ≠ v := fun heq => hw₁_nadj (heq ▸ hvu₁.symm)
    have hw₂_nv : w₂ ≠ v := fun heq => hw₂_nadj (heq ▸ hvu₂.symm)
    have hx_ex : (((G.neighborFinset u₁ ∩ K).erase v).erase w₂).Nonempty := by
      rw [← Finset.card_pos]
      have hc1 : (G.neighborFinset u₁ ∩ K).card - 1 ≤
          ((G.neighborFinset u₁ ∩ K).erase v).card := Finset.pred_card_le_card_erase
      have hc2 : ((G.neighborFinset u₁ ∩ K).erase v).card - 1 ≤
          (((G.neighborFinset u₁ ∩ K).erase v).erase w₂).card := Finset.pred_card_le_card_erase
      omega
    rcases hx_ex with ⟨x, hx_mem⟩
    have hx_nw₂ : x ≠ w₂ := (Finset.mem_erase.mp hx_mem).1
    have hx_nv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
    have hx_in := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
    have hx_u₁ : G.Adj u₁ x := (mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hx_in).1
    have hxK : x ∈ K := (Finset.mem_inter.mp hx_in).2
    have hx_nw₁ : x ≠ w₁ := fun heq => hw₁_nadj (heq ▸ hx_u₁)
    let S : V → Finset V := fun z =>
      if z = u₁ then {u₁, w₁} else if z = u₂ then {u₂, w₂} else {z}
    let G' := contractGraph G K S
    let u₁' : {z : V // z ∉ K} := ⟨u₁, hu₁_not⟩
    let u₂' : {z : V // z ∉ K} := ⟨u₂, hu₂_not⟩
    have hu_deg_bnd : ∀ (ui wi : V) (hui_not : ui ∉ K) (hwi : wi ∈ K)
        (hui_cnt : Δ - K.card + 4 ≤ (G.neighborFinset ui ∩ K).card)
        (hsubS : ∀ y : {z : V // z ∉ K}, y.1 ≠ ui →
          (∃ b ∈ S y.1, ∃ a ∈ S ui, G.Adj a b) →
          y.1 ∈ insert (if ui = u₁ then u₂ else u₁)
            ((G.neighborFinset ui \ K) ∪ (G.neighborFinset wi \ K))),
        G'.degree ⟨ui, hui_not⟩ < Δ - 1 := by
      intro ui wi hui_not hwi hui_cnt hsubS
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hc_im : (G'.neighborFinset ⟨ui, hui_not⟩).card =
          ((G'.neighborFinset ⟨ui, hui_not⟩).image Subtype.val).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
      rw [hc_im]
      have hsub : (G'.neighborFinset ⟨ui, hui_not⟩).image Subtype.val ⊆
          insert (if ui = u₁ then u₂ else u₁)
            ((G.neighborFinset ui \ K) ∪ (G.neighborFinset wi \ K)) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        have hadj := (mem_neighborFinset_iff G').mp hy'
        rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
        exact hsubS y' (fun h => hadj.1 (Subtype.ext h.symm)) ⟨b, hb, a, ha, hab⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hc2 := Finset.card_union_le (G.neighborFinset ui \ K) (G.neighborFinset wi \ K)
      have hs_ui := Finset.card_sdiff_add_card_inter (G.neighborFinset ui) K
      have hd_ui := (G.degree_le_maxDegree ui).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd_ui
      have hK_er : K.erase wi ⊆ G.neighborFinset wi ∩ K := fun t ht =>
        Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
          (hK_cl hwi (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
          (Finset.mem_erase.mp ht).2⟩
      have hs_wi := Finset.card_sdiff_add_card_inter (G.neighborFinset wi) K
      have hd_wi := (G.degree_le_maxDegree wi).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd_wi
      have hce := Finset.card_le_card hK_er
      rw [Finset.card_erase_of_mem hwi] at hce
      omega
    have hu₁_deg : G'.degree u₁' < Δ - 1 := by
      refine hu_deg_bnd u₁ w₁ hu₁_not hw₁ hu₁_cnt fun y hy ⟨b, hb, a, ha, hab⟩ => ?_
      have ha' : a = u₁ ∨ a = w₁ := by simpa [S] using ha
      by_cases hyu₂ : y.1 = u₂
      · exact Finset.mem_insert.mpr (Or.inl (by simp [hyu₂]))
      · have hbe : b = y.1 := by simpa [S, hy, hyu₂] using hb
        subst hbe
        refine Finset.mem_insert_of_mem ?_
        rcases ha' with rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y.2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y.2⟩)
    have hu₂_deg : G'.degree u₂' < Δ - 1 := by
      refine hu_deg_bnd u₂ w₂ hu₂_not hw₂ hu₂_cnt fun y hy ⟨b, hb, a, ha, hab⟩ => ?_
      have ha' : a = u₂ ∨ a = w₂ := by simpa [S, hu₁₂.symm] using ha
      by_cases hyu₁ : y.1 = u₁
      · exact Finset.mem_insert.mpr (Or.inl (by simp [hu₁₂.symm, hyu₁]))
      · have hbe : b = y.1 := by simpa [S, hy, hyu₁] using hb
        subst hbe
        refine Finset.mem_insert_of_mem ?_
        rcases ha' with rfl | rfl
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y.2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, y.2⟩)
    have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall G' fun z => by
      by_cases hzu₁ : z.1 = u₁
      · rw [show z = u₁' from Subtype.ext hzu₁]; exact hu₁_deg.le.trans (Nat.sub_le Δ 1)
      · by_cases hzu₂ : z.1 = u₂
        · rw [show z = u₂' from Subtype.ext hzu₂]; exact hu₂_deg.le.trans (Nat.sub_le Δ 1)
        · let ψ : {t : V // t ∉ K} → V := fun y =>
            if y.1 = u₁ ∧ ¬ G.Adj z.1 u₁ then w₁
            else if y.1 = u₂ ∧ ¬ G.Adj z.1 u₂ then w₂ else y.1
          refine (contractGraph_degree_le_inj G K S z ψ ?_ ?_).trans
            ((G.degree_le_maxDegree z.1).trans M.hmax)
          · intro y hy
            have hadj := (mem_neighborFinset_iff G').mp hy
            rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
            have ha_eq : a = z.1 := by simpa [S, hzu₁, hzu₂] using ha
            subst ha_eq
            by_cases hyu₁ : y.1 = u₁
            · rw [hyu₁] at hb
              simp only [S, ite_true, Finset.mem_insert, Finset.mem_singleton] at hb
              by_cases hz_adj : G.Adj z.1 u₁
              · have hψ : ψ y = y.1 := by
                  dsimp only [ψ]
                  split_ifs with h1 h2
                  · exact absurd hz_adj h1.2
                  · exact absurd (hyu₁.symm.trans h2.1) hu₁₂
                  · rfl
                rw [hψ]
                exact (mem_neighborFinset_iff G).mpr (hyu₁ ▸ hz_adj)
              · have hψ : ψ y = w₁ := by
                  dsimp only [ψ]
                  split_ifs with h1
                  · rfl
                  · exact absurd ⟨hyu₁, hz_adj⟩ h1
                  · exact absurd ⟨hyu₁, hz_adj⟩ h1
                rw [hψ]
                rcases hb with rfl | rfl
                · exact absurd hab hz_adj
                · exact (mem_neighborFinset_iff G).mpr hab
            · by_cases hyu₂ : y.1 = u₂
              · rw [hyu₂] at hb
                simp only [S, hu₁₂.symm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hb
                by_cases hz_adj : G.Adj z.1 u₂
                · have hψ : ψ y = y.1 := by
                    dsimp only [ψ]
                    split_ifs with h1 h2
                    · exact absurd h1.1 hyu₁
                    · exact absurd hz_adj h2.2
                    · rfl
                  rw [hψ]
                  exact (mem_neighborFinset_iff G).mpr (hyu₂ ▸ hz_adj)
                · have hψ : ψ y = w₂ := by
                    dsimp only [ψ]
                    split_ifs with h1 h2
                    · exact absurd h1.1 hyu₁
                    · rfl
                    · exact absurd ⟨hyu₂, hz_adj⟩ h2
                  rw [hψ]
                  rcases hb with rfl | rfl
                  · exact absurd hab hz_adj
                  · exact (mem_neighborFinset_iff G).mpr hab
              · have hb_eq : b = y.1 := by simpa [S, hyu₁, hyu₂] using hb
                subst hb_eq
                have hψ : ψ y = y.1 := by
                  dsimp only [ψ]
                  split_ifs with h1 h2
                  · exact absurd h1.1 hyu₁
                  · exact absurd h2.1 hyu₂
                  · rfl
                rw [hψ]
                exact (mem_neighborFinset_iff G).mpr hab
          · intro y₁ _ y₂ _ heq
            dsimp only [ψ] at heq
            split_ifs at heq with h1 h2 h3 h4 h5 h6
            · exact Subtype.ext (h1.1.trans h2.1.symm)
            · exact absurd heq hw₁₂
            · exact absurd heq (fun h => y₂.2 (h ▸ hw₁))
            · exact absurd heq hw₁₂.symm
            · exact Subtype.ext (h4.1.trans h6.1.symm)
            · exact absurd heq (fun h => y₂.2 (h ▸ hw₂))
            · exact absurd heq (fun h => y₁.2 (h.symm ▸ hw₁))
            · exact absurd heq (fun h => y₁.2 (h.symm ▸ hw₂))
            · exact Subtype.ext heq
    have hfree' : G'.CliqueFree Δ := contractGraph_cliqueFree G K S M.hfree fun u hu => by
      by_cases hzu₁ : u.1 = u₁
      · rw [show u = u₁' from Subtype.ext hzu₁]; exact hu₁_deg
      · by_cases hzu₂ : u.1 = u₂
        · rw [show u = u₂' from Subtype.ext hzu₂]; exact hu₂_deg
        · exact absurd (by simp [S, hzu₁, hzu₂]) hu
    rcases mince_color_contract M K ⟨v, hv⟩ S hmax' hfree' with ⟨f'⟩
    have hcol_ne : f' u₁' ≠ f' u₂' := by
      have hadj' : G'.Adj u₁' u₂' := by
        refine ⟨fun h => hu₁₂ (congrArg Subtype.val h), w₁, ?_, w₂, ?_, hK_cl hw₁ hw₂ hw₁₂⟩
        · simp [S, u₁']
        · simp [S, u₂', hu₁₂.symm]
      exact f'.valid hadj'
    let S_base := insert w₁ (insert w₂ (Finset.univ \ K))
    let col0 : V → Fin (Δ - 1) := fun z =>
      if z = w₁ then f' u₁'
      else if z = w₂ then f' u₂'
      else if hz : z ∈ K then f' u₁'
      else f' ⟨z, hz⟩
    have hcol_w₁ : col0 w₁ = f' u₁' := by simp only [col0, ↓reduceIte]
    have hcol_w₂ : col0 w₂ = f' u₂' := by
      simp only [col0, hw₁₂.symm, ↓reduceIte]
    have hcol_out : ∀ z (hz : z ∉ K), col0 z = f' ⟨z, hz⟩ := fun z hz => by
      have hz1 : z ≠ w₁ := fun h => hz (h ▸ hw₁)
      have hz2 : z ≠ w₂ := fun h => hz (h ▸ hw₂)
      simp only [col0, hz1, hz2, hz, ↓reduceIte, ↓reduceDIte]
    have hprop0 : ProperOn G S_base col0 := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with haw1 | ha1 <;>
        rcases Finset.mem_insert.mp hb with hbw1 | hb1
      · exact absurd (haw1.trans hbw1.symm) (G.ne_of_adj hadj)
      · rcases Finset.mem_insert.mp hb1 with hbw2 | hb_out
        · rw [haw1, hbw2, hcol_w₁, hcol_w₂]; exact hcol_ne
        · have hb_not := (Finset.mem_sdiff.mp hb_out).2
          have hadjw : G.Adj w₁ b := haw1 ▸ hadj
          have hbu₁ : b ≠ u₁ := fun h => hw₁_nadj (h ▸ hadjw.symm)
          rw [haw1, hcol_w₁, hcol_out b hb_not]
          by_cases hbu₂ : b = u₂
          · subst hbu₂; exact hcol_ne
          · have hadj' : G'.Adj u₁' ⟨b, hb_not⟩ := by
              refine ⟨fun h => hbu₁ (congrArg Subtype.val h).symm, w₁, ?_, b, ?_, hadjw⟩
              · simp [S, u₁']
              · simp [S, hbu₁, hbu₂]
            exact f'.valid hadj'
      · rcases Finset.mem_insert.mp ha1 with haw2 | ha_out
        · rw [hbw1, haw2, hcol_w₂, hcol_w₁]; exact hcol_ne.symm
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hadjw : G.Adj a w₁ := hbw1 ▸ hadj
          have hau₁ : a ≠ u₁ := fun h => hw₁_nadj (h ▸ hadjw)
          rw [hbw1, hcol_w₁, hcol_out a ha_not]
          by_cases hau₂ : a = u₂
          · subst hau₂; exact hcol_ne.symm
          · have hadj' : G'.Adj ⟨a, ha_not⟩ u₁' := by
              refine ⟨fun h => hau₁ (congrArg Subtype.val h), a, ?_, w₁, ?_, hadjw⟩
              · simp [S, hau₁, hau₂]
              · simp [S, u₁']
            exact f'.valid hadj'
      · rcases Finset.mem_insert.mp ha1 with haw2 | ha_out <;>
          rcases Finset.mem_insert.mp hb1 with hbw2 | hb_out
        · exact absurd (haw2.trans hbw2.symm) (G.ne_of_adj hadj)
        · have hb_not := (Finset.mem_sdiff.mp hb_out).2
          have hadjw : G.Adj w₂ b := haw2 ▸ hadj
          have hbu₂ : b ≠ u₂ := fun h => hw₂_nadj (h ▸ hadjw.symm)
          rw [haw2, hcol_w₂, hcol_out b hb_not]
          by_cases hbu₁ : b = u₁
          · subst hbu₁; exact hcol_ne.symm
          · have hadj' : G'.Adj u₂' ⟨b, hb_not⟩ := by
              refine ⟨fun h => hbu₂ (congrArg Subtype.val h).symm, w₂, ?_, b, ?_, hadjw⟩
              · simp [S, u₂', hu₁₂.symm]
              · simp [S, hbu₁, hbu₂]
            exact f'.valid hadj'
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hadjw : G.Adj a w₂ := hbw2 ▸ hadj
          have hau₂ : a ≠ u₂ := fun h => hw₂_nadj (h ▸ hadjw)
          rw [hbw2, hcol_w₂, hcol_out a ha_not]
          by_cases hau₁ : a = u₁
          · subst hau₁; exact hcol_ne
          · have hadj' : G'.Adj ⟨a, ha_not⟩ u₂' := by
              refine ⟨fun h => hau₂ (congrArg Subtype.val h), a, ?_, w₂, ?_, hadjw⟩
              · simp [S, hau₁, hau₂]
              · simp [S, u₂', hu₁₂.symm]
            exact f'.valid hadj'
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hb_not := (Finset.mem_sdiff.mp hb_out).2
          rw [hcol_out a ha_not, hcol_out b hb_not]
          have hadj' : G'.Adj ⟨a, ha_not⟩ ⟨b, hb_not⟩ := by
            have hmem_S : ∀ z, z ∈ S z := fun z => by
              dsimp only [S]; split_ifs with h1 <;> simp [*]
            refine ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h),
              a, hmem_S a, b, hmem_S b, hadj⟩
          exact f'.valid hadj'
    have hcov0 : Finset.univ \ K ⊆ S_base :=
      fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    refine mince_extend_clique_xv M K hK_cl S_base hcov0 col0 hprop0 hxK hv hx_nv ?_ ?_ ?_ ?_
      (fun h : u₁ = w₁ => hu₁_not (h ▸ hw₁)) ?_ ?_
    · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
      rintro (h | h | ⟨_, hK⟩)
      · exact hx_nw₁ h
      · exact hx_nw₂ h
      · exact hK hxK
    · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
      rintro (h | h | ⟨_, hK⟩)
      · exact hw₁_nv h.symm
      · exact hw₂_nv h.symm
      · exact hK hv
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hx_u₁.symm,
        hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)⟩
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hxK hw₁ hx_nw₁),
        Finset.mem_insert_self _ _⟩
    · rw [hcol_out u₁ hu₁_not, hcol_w₁]
    · intro col heq_col
      have heq_u₁w₁ : col u₁ = col w₁ := by
        rw [heq_col u₁ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)),
          heq_col w₁ (Finset.mem_insert_self _ _), hcol_out u₁ hu₁_not, hcol_w₁]
      have heq_u₂w₂ : col u₂ = col w₂ := by
        rw [heq_col u₂ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂_not⟩)),
          heq_col w₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          hcol_out u₂ hu₂_not, hcol_w₂]
      have hne_c : col u₁ ≠ col u₂ := by
        rw [heq_col u₁ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)),
          heq_col u₂ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₂_not⟩)),
          hcol_out u₁ hu₁_not, hcol_out u₂ hu₂_not]
        exact hcol_ne
      have hlt2 := card_image_le_sub_two_of_ne_colors (G.neighborFinset v ∩ Finset.univ.erase v) col
        (Finset.mem_inter.mpr ⟨hu₁_nbr, Finset.mem_erase.mpr
          ⟨fun h => hu₁_not (h ▸ hv), Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hv hw₁ hw₁_nv.symm),
          Finset.mem_erase.mpr ⟨hw₁_nv, Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨hu₂_nbr, Finset.mem_erase.mpr
          ⟨fun h => hu₂_not (h ▸ hv), Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hv hw₂ hw₂_nv.symm),
          Finset.mem_erase.mpr ⟨hw₂_nv, Finset.mem_univ _⟩⟩)
        (fun h => hu₁_not (h ▸ hw₁)) (fun h => hu₂_not (h ▸ hw₂)) heq_u₁w₁ heq_u₂w₂ hne_c
      have hcard_le : (G.neighborFinset v ∩ Finset.univ.erase v).card ≤ Δ := by
        have hd := (G.degree_le_maxDegree v).trans M.hmax
        rw [← G.card_neighborFinset_eq_degree] at hd
        exact (Finset.card_le_card Finset.inter_subset_left).trans hd
      have := M.hΔ
      omega
  · push Not at hdiff
    rcases hM₁_ne with ⟨w, hw₁_mem⟩
    rcases hM₂_ne with ⟨w', hw₂_mem⟩
    have hweq : w = w' := hdiff w hw₁_mem w' hw₂_mem
    subst hweq
    have hwK : w ∈ K := (Finset.mem_sdiff.mp hw₁_mem).1
    have hw_nadj₁ : ¬ G.Adj u₁ w := fun hadj =>
      (Finset.mem_sdiff.mp hw₁_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
    have hw_nadj₂ : ¬ G.Adj u₂ w := fun hadj =>
      (Finset.mem_sdiff.mp hw₂_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
    have hsub₁ : K.erase w ⊆ G.neighborFinset u₁ := fun t ht => by
      by_contra htn
      have htM₁ : t ∈ M₁ := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp ht).2, htn⟩
      exact (Finset.mem_erase.mp ht).1 (hdiff t htM₁ w hw₂_mem)
    have hsub₂ : K.erase w ⊆ G.neighborFinset u₂ := fun t ht => by
      by_contra htn
      have htM₂ : t ∈ M₂ := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp ht).2, htn⟩
      exact (Finset.mem_erase.mp ht).1 (hdiff w hw₁_mem t htM₂).symm
    have hnadj₁₂ : ¬ G.Adj u₁ u₂ := fun hadj =>
      hno_ext2 u₁ u₂ hu₁_not hu₂_not hu₁₂ hadj ⟨w, hwK, hsub₁, hsub₂⟩
    have hw_nv : w ≠ v := fun h => hw_nadj₁ (h ▸ hvu₁.symm)
    have hx_ex : ((K.erase w).erase v).Nonempty := by
      rw [← Finset.card_pos]
      have hc1 : K.card - 1 ≤ (K.erase w).card := Finset.pred_card_le_card_erase
      have hc2 : (K.erase w).card - 1 ≤ ((K.erase w).erase v).card := Finset.pred_card_le_card_erase
      have := M.hΔ; omega
    rcases hx_ex with ⟨x, hx_mem⟩
    have hx_nv : x ≠ v := (Finset.mem_erase.mp hx_mem).1
    have hx_erw := (Finset.mem_erase.mp hx_mem).2
    have hx_nw : x ≠ w := (Finset.mem_erase.mp hx_erw).1
    have hxK : x ∈ K := (Finset.mem_erase.mp hx_erw).2
    have hx_u₁ : G.Adj u₁ x := (mem_neighborFinset_iff G).mp (hsub₁ hx_erw)
    let D := insert u₂ K
    let S : V → Finset V := fun z => if z = u₁ then {u₁, u₂, w} else {z}
    let G' := contractGraph G D S
    have hu₁_not_D : u₁ ∉ D := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hu₁₂ h1
      · exact hu₁_not h2
    let u₁' : {z : V // z ∉ D} := ⟨u₁, hu₁_not_D⟩
    have hu₁_deg : G'.degree u₁' < Δ - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hc_im : (G'.neighborFinset u₁').card =
          ((G'.neighborFinset u₁').image Subtype.val).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
      rw [hc_im]
      have hsub : (G'.neighborFinset u₁').image Subtype.val ⊆
          (G.neighborFinset u₁ \ K) ∪ (G.neighborFinset u₂ \ K) ∪
          (G.neighborFinset w \ K) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        have hadj := (mem_neighborFinset_iff G').mp hy'
        rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
        have hy_ne_u₁ : y'.1 ≠ u₁ := fun h => hadj.1 (Subtype.ext h.symm)
        have hb_eq : b = y'.1 := by simpa [S, hy_ne_u₁] using hb
        subst hb_eq
        have hy_not_K : y'.1 ∉ K := fun h => y'.2 (Finset.mem_insert_of_mem h)
        simp only [S, u₁', ite_true, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, hy_not_K⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, hy_not_K⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, hy_not_K⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc2 := Finset.card_union_le (G.neighborFinset u₁ \ K) (G.neighborFinset u₂ \ K)
      have hbnd : ∀ z, K.erase w ⊆ G.neighborFinset z ∩ K →
          (G.neighborFinset z \ K).card ≤ Δ - K.card + 1 := fun z hzsub => by
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset z) K
        have hd := (G.degree_le_maxDegree z).trans M.hmax
        rw [← G.card_neighborFinset_eq_degree] at hd
        have hce := Finset.card_le_card hzsub
        rw [Finset.card_erase_of_mem hwK] at hce
        omega
      have hc_u₁ := hbnd u₁
        (fun t ht => Finset.mem_inter.mpr ⟨hsub₁ ht, (Finset.mem_erase.mp ht).2⟩)
      have hc_u₂ := hbnd u₂
        (fun t ht => Finset.mem_inter.mpr ⟨hsub₂ ht, (Finset.mem_erase.mp ht).2⟩)
      have hc_w := hbnd w (fun t ht => Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
        (hK_cl hwK (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
        (Finset.mem_erase.mp ht).2⟩)
      have := M.hΔ
      omega
    have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall G' fun z => by
      by_cases hzu : z.1 = u₁
      · rw [show z = u₁' from Subtype.ext hzu]; exact hu₁_deg.le.trans (Nat.sub_le Δ 1)
      · let ψ : {t : V // t ∉ D} → V := fun y =>
          if y.1 = u₁ then
            if G.Adj z.1 u₁ then u₁ else if G.Adj z.1 u₂ then u₂ else w
          else y.1
        refine (contractGraph_degree_le_inj G D S z ψ ?_ ?_).trans
          ((G.degree_le_maxDegree z.1).trans M.hmax)
        · intro y hy
          have hadj := (mem_neighborFinset_iff G').mp hy
          rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
          have ha_eq : a = z.1 := by simpa [S, hzu] using ha
          subst ha_eq
          by_cases hyu : y.1 = u₁
          · rw [hyu] at hb
            simp only [S, ite_true, Finset.mem_insert, Finset.mem_singleton] at hb
            dsimp only [ψ]
            simp only [hyu, ↓reduceIte]
            split_ifs with h1 h2
            · exact (mem_neighborFinset_iff G).mpr h1
            · exact (mem_neighborFinset_iff G).mpr h2
            · rcases hb with rfl | rfl | rfl
              · exact absurd hab h1
              · exact absurd hab h2
              · exact (mem_neighborFinset_iff G).mpr hab
          · have hb_eq : b = y.1 := by simpa [S, hyu] using hb
            subst hb_eq
            dsimp only [ψ]; simp only [hyu, ↓reduceIte]
            exact (mem_neighborFinset_iff G).mpr hab
        · intro y₁ _ y₂ _ heq
          dsimp only [ψ] at heq
          by_cases h1 : y₁.1 = u₁ <;> by_cases h2 : y₂.1 = u₁
          · exact Subtype.ext (h1.trans h2.symm)
          · exfalso
            simp only [h1, h2, ↓reduceIte] at heq
            apply y₂.2
            split_ifs at heq
            · exact absurd heq.symm h2
            · exact heq ▸ Finset.mem_insert_self u₂ K
            · exact heq ▸ Finset.mem_insert_of_mem hwK
          · exfalso
            simp only [h1, h2, ↓reduceIte] at heq
            apply y₁.2
            split_ifs at heq
            · exact absurd heq h1
            · exact heq.symm ▸ Finset.mem_insert_self u₂ K
            · exact heq.symm ▸ Finset.mem_insert_of_mem hwK
          · simp only [h1, h2, ↓reduceIte] at heq
            exact Subtype.ext heq
    have hfree' : G'.CliqueFree Δ := contractGraph_cliqueFree G D S M.hfree fun u hu => by
      have hu_eq : u.1 = u₁ := by by_contra hne; apply hu; simp [S, hne]
      rw [show u = u₁' from Subtype.ext hu_eq]; exact hu₁_deg
    rcases mince_color_contract M D ⟨v, Finset.mem_insert_of_mem hv⟩ S hmax' hfree' with ⟨f'⟩
    let S_base := insert u₂ (insert w (Finset.univ \ D))
    let col0 : V → Fin (Δ - 1) := fun z =>
      if hz : z ∈ D then f' u₁' else f' ⟨z, hz⟩
    have hcol_u₂ : col0 u₂ = f' u₁' := by
      simp only [col0, D, Finset.mem_insert_self, ↓reduceDIte]
    have hcol_w : col0 w = f' u₁' := by
      simp only [col0, D, Finset.mem_insert_of_mem hwK, ↓reduceDIte]
    have hcol_out : ∀ z (hz : z ∉ D), col0 z = f' ⟨z, hz⟩ := fun z hz => by
      simp only [col0, hz, ↓reduceDIte]
    have hu₂_ne_w : u₂ ≠ w := fun h => hu₂_not (h ▸ hwK)
    have hprop0 : ProperOn G S_base col0 := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with hau₂ | ha1 <;>
        rcases Finset.mem_insert.mp hb with hbu₂ | hb1
      · exact absurd (hau₂.trans hbu₂.symm) (G.ne_of_adj hadj)
      · rcases Finset.mem_insert.mp hb1 with hbw | hb_out
        · exact absurd (hau₂ ▸ hbw ▸ hadj) hw_nadj₂
        · have hb_not := (Finset.mem_sdiff.mp hb_out).2
          have hadjw : G.Adj u₂ b := hau₂ ▸ hadj
          have hbu₁ : b ≠ u₁ := fun h => hnadj₁₂ (h ▸ hadjw.symm)
          rw [hau₂, hcol_u₂, hcol_out b hb_not]
          have hadj' : G'.Adj u₁' ⟨b, hb_not⟩ := by
            refine ⟨fun h => hbu₁ (congrArg Subtype.val h).symm, u₂, ?_, b, ?_, hadjw⟩
            · simp [S, u₁']
            · simp [S, hbu₁]
          exact f'.valid hadj'
      · rcases Finset.mem_insert.mp ha1 with haw | ha_out
        · exact absurd (hbu₂ ▸ haw ▸ hadj.symm) hw_nadj₂
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hadjw : G.Adj a u₂ := hbu₂ ▸ hadj
          have hau₁ : a ≠ u₁ := fun h => hnadj₁₂ (h ▸ hadjw)
          rw [hbu₂, hcol_u₂, hcol_out a ha_not]
          have hadj' : G'.Adj ⟨a, ha_not⟩ u₁' := by
            refine ⟨fun h => hau₁ (congrArg Subtype.val h), a, ?_, u₂, ?_, hadjw⟩
            · simp [S, hau₁]
            · simp [S, u₁']
          exact f'.valid hadj'
      · rcases Finset.mem_insert.mp ha1 with haw | ha_out <;>
          rcases Finset.mem_insert.mp hb1 with hbw | hb_out
        · exact absurd (haw.trans hbw.symm) (G.ne_of_adj hadj)
        · have hb_not := (Finset.mem_sdiff.mp hb_out).2
          have hadjw : G.Adj w b := haw ▸ hadj
          have hbu₁ : b ≠ u₁ := fun h => hw_nadj₁ (h ▸ hadjw.symm)
          rw [haw, hcol_w, hcol_out b hb_not]
          have hadj' : G'.Adj u₁' ⟨b, hb_not⟩ := by
            refine ⟨fun h => hbu₁ (congrArg Subtype.val h).symm, w, ?_, b, ?_, hadjw⟩
            · simp [S, u₁']
            · simp [S, hbu₁]
          exact f'.valid hadj'
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hadjw : G.Adj a w := hbw ▸ hadj
          have hau₁ : a ≠ u₁ := fun h => hw_nadj₁ (h ▸ hadjw)
          rw [hbw, hcol_w, hcol_out a ha_not]
          have hadj' : G'.Adj ⟨a, ha_not⟩ u₁' := by
            refine ⟨fun h => hau₁ (congrArg Subtype.val h), a, ?_, w, ?_, hadjw⟩
            · simp [S, hau₁]
            · simp [S, u₁']
          exact f'.valid hadj'
        · have ha_not := (Finset.mem_sdiff.mp ha_out).2
          have hb_not := (Finset.mem_sdiff.mp hb_out).2
          rw [hcol_out a ha_not, hcol_out b hb_not]
          have hadj' : G'.Adj ⟨a, ha_not⟩ ⟨b, hb_not⟩ := by
            have hmem_S : ∀ z, z ∈ S z := fun z => by
              dsimp only [S]; split_ifs with h1 <;> simp [*]
            refine ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h),
              a, hmem_S a, b, hmem_S b, hadj⟩
          exact f'.valid hadj'
    have hcov0 : Finset.univ \ K ⊆ S_base := fun z hz => by
      have hz_notK := (Finset.mem_sdiff.mp hz).2
      by_cases hzu₂ : z = u₂
      · exact hzu₂ ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hD => ?_⟩
        rcases Finset.mem_insert.mp hD with h1 | h2
        · exact hzu₂ h1
        · exact hz_notK h2
    refine mince_extend_clique_xv M K hK_cl S_base hcov0 col0 hprop0 hxK hv hx_nv ?_ ?_ ?_ ?_
      (fun h : u₁ = w => hu₁_not (h ▸ hwK)) ?_ ?_
    · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
      rintro (h | h | ⟨_, hD⟩)
      · exact hu₂_not (h ▸ hxK)
      · exact hx_nw h
      · exact hD (Finset.mem_insert_of_mem hxK)
    · simp only [S_base, Finset.mem_insert, Finset.mem_sdiff]
      rintro (h | h | ⟨_, hD⟩)
      · exact hu₂_not (h ▸ hv)
      · exact hw_nv h.symm
      · exact hD (Finset.mem_insert_of_mem hv)
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hx_u₁.symm,
        hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)⟩
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hxK hwK hx_nw),
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · rw [hcol_out u₁ hu₁_not_D, hcol_w]
    · intro col heq_col
      have heq_u₁u₂ : col u₁ = col u₂ := by
        rw [heq_col u₁ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)),
          heq_col u₂ (Finset.mem_insert_self _ _), hcol_out u₁ hu₁_not_D, hcol_u₂]
      have heq_u₁w : col u₁ = col w := by
        rw [heq_col u₁ (hcov0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₁_not⟩)),
          heq_col w (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          hcol_out u₁ hu₁_not_D, hcol_w]
      have hlt2 := card_image_le_sub_two_of_disj (G.neighborFinset v ∩ Finset.univ.erase v) col
        (Finset.mem_inter.mpr ⟨hu₁_nbr, Finset.mem_erase.mpr
          ⟨fun h => hu₁_not (h ▸ hv), Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨hu₂_nbr, Finset.mem_erase.mpr
          ⟨fun h => hu₂_not (h ▸ hv), Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨hu₁_nbr, Finset.mem_erase.mpr
          ⟨fun h => hu₁_not (h ▸ hv), Finset.mem_univ _⟩⟩)
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hK_cl hv hwK hw_nv.symm),
          Finset.mem_erase.mpr ⟨hw_nv, Finset.mem_univ _⟩⟩)
        hu₁₂ (fun h => hu₁_not (h ▸ hwK)) hu₂_ne_w hu₁₂.symm (fun h => hu₁_not (h.symm ▸ hwK))
        heq_u₁u₂ heq_u₁w
      have hcard_le : (G.neighborFinset v ∩ Finset.univ.erase v).card ≤ Δ := by
        have hd := (G.degree_le_maxDegree v).trans M.hmax
        rw [← G.card_neighborFinset_eq_degree] at hd
        exact (Finset.card_le_card Finset.inter_subset_left).trans hd
      have := M.hΔ
      omega

def availList {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Finset V) {q : ℕ} (f : {v : V // v ∉ K} → Fin q)
    (v : V) : Finset (Fin q) :=
  Finset.univ.filter fun c : Fin q =>
    ∀ w ∈ G.neighborFinset v, ∀ hw : w ∉ K, f ⟨w, hw⟩ ≠ c

lemma card_availList_ge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Finset V) {q : ℕ} (f : {v : V // v ∉ K} → Fin q)
    (v : V) {d : ℕ} (hd : (G.neighborFinset v \ K).card ≤ d) :
    q - d ≤ (availList G K f v).card := by
  classical
  let used : Finset (Fin q) :=
    (G.neighborFinset v \ K).attach.image fun w => f ⟨w.1, (Finset.mem_sdiff.mp w.2).2⟩
  have hsub : Finset.univ \ used ⊆ availList G K f v := by
    intro c hc
    have hcu := (Finset.mem_sdiff.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun w hwn hw heq => ?_⟩
    exact hcu (Finset.mem_image.mpr ⟨⟨w, Finset.mem_sdiff.mpr ⟨hwn, hw⟩⟩,
      Finset.mem_attach _ _, heq⟩)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_sdiff_add_card_inter Finset.univ used
  have hc3 : used.card ≤ d :=
    Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hd)
  have hc4 : (Finset.univ ∩ used).card = used.card := by simp
  rw [Finset.card_univ, Fintype.card_fin] at hc2
  omega

lemma hall_extend_clique_er {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G)
    (K : Finset V) (z : V) (c_z : Fin (Δ - 1))
    (f : {v : V // v ∉ K} → Fin (Δ - 1))
    (hf : ∀ (u v : {v : V // v ∉ K}), G.Adj u.1 v.1 → f u ≠ f v)
    (hzm : ∀ w ∈ G.neighborFinset z, ∀ hw : w ∉ K, f ⟨w, hw⟩ ≠ c_z)
    (hhall : ∀ S ⊆ K.erase z,
      S.card ≤ (S.biUnion fun v => (availList G K f v).erase c_z).card) :
    False := by
  let K' := K.erase z
  let L : {v : V // v ∈ K'} → Finset (Fin (Δ - 1)) := fun v => (availList G K f v.1).erase c_z
  have hcond : ∀ s : Finset {v : V // v ∈ K'}, s.card ≤ (s.biUnion L).card := by
    intro s
    let S := s.image Subtype.val
    have hS : S ⊆ K' := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hscard : S.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
    have hbueq : s.biUnion L = S.biUnion fun v => (availList G K f v).erase c_z := by
      ext c
      simp only [Finset.mem_biUnion, S, Finset.mem_image, L]
      constructor
      · rintro ⟨v, hv, hc⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, hc⟩
      · rintro ⟨v, ⟨u, hu, rfl⟩, hc⟩; exact ⟨u, hu, hc⟩
    rw [← hscard, hbueq]
    exact hhall S hS
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hcond with ⟨g, hginj, hgmem⟩
  let col : V → Fin (Δ - 1) := fun v =>
    if hv : v ∈ K' then g ⟨v, hv⟩
    else if hvz : v = z then c_z
    else f ⟨v, fun h => hv (Finset.mem_erase.mpr ⟨hvz, h⟩)⟩
  apply M.hnot
  refine colorable_of_properOn_univ G col fun u _ v _ hadj => ?_
  by_cases hu' : u ∈ K' <;> by_cases hv' : v ∈ K'
  · dsimp only [col]
    simp only [hu', hv', ↓reduceDIte]
    intro heq
    exact G.ne_of_adj hadj (congrArg Subtype.val (hginj heq))
  · have hmem := Finset.mem_erase.mp (hgmem ⟨u, hu'⟩)
    dsimp only [col]
    simp only [hu', hv', ↓reduceDIte]
    by_cases hvz : v = z
    · simp only [hvz, ↓reduceDIte]; exact hmem.1
    · have hvK : v ∉ K := fun h => hv' (Finset.mem_erase.mpr ⟨hvz, h⟩)
      simp only [hvz, ↓reduceDIte]
      exact ((Finset.mem_filter.mp hmem.2).2 v ((mem_neighborFinset_iff G).mpr hadj) hvK).symm
  · have hmem := Finset.mem_erase.mp (hgmem ⟨v, hv'⟩)
    dsimp only [col]
    simp only [hu', hv', ↓reduceDIte]
    by_cases huz : u = z
    · simp only [huz, ↓reduceDIte]; exact hmem.1.symm
    · have huK : u ∉ K := fun h => hu' (Finset.mem_erase.mpr ⟨huz, h⟩)
      simp only [huz, ↓reduceDIte]
      exact (Finset.mem_filter.mp hmem.2).2 u ((mem_neighborFinset_iff G).mpr hadj.symm) huK
  · dsimp only [col]
    simp only [hu', hv', ↓reduceDIte]
    by_cases huz : u = z <;> by_cases hvz : v = z
    · exact absurd (huz.trans hvz.symm) (G.ne_of_adj hadj)
    · have hvK : v ∉ K := fun h => hv' (Finset.mem_erase.mpr ⟨hvz, h⟩)
      simp only [huz, hvz, ↓reduceDIte]
      exact (hzm v ((mem_neighborFinset_iff G).mpr (huz ▸ hadj)) hvK).symm
    · have huK : u ∉ K := fun h => hu' (Finset.mem_erase.mpr ⟨huz, h⟩)
      simp only [huz, hvz, ↓reduceDIte]
      exact hzm u ((mem_neighborFinset_iff G).mpr (hvz ▸ hadj.symm)) huK
    · have huK : u ∉ K := fun h => hu' (Finset.mem_erase.mpr ⟨huz, h⟩)
      have hvK : v ∉ K := fun h => hv' (Finset.mem_erase.mpr ⟨hvz, h⟩)
      simp only [huz, hvz, ↓reduceDIte]
      exact hf ⟨u, huK⟩ ⟨v, hvK⟩ hadj

lemma clique_ext_card_le_two {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_card : K.card = Δ - 1) {v : V} (hv : v ∈ K) :
    (G.neighborFinset v \ K).card ≤ 2 := by
  have hK_er : K.erase v ⊆ G.neighborFinset v ∩ K := fun t ht =>
    Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
      (hK_cl hv (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
      (Finset.mem_erase.mp ht).2⟩
  have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K
  have hd := (G.degree_le_maxDegree v).trans M.hmax
  rw [← G.card_neighborFinset_eq_degree] at hd
  have hce := Finset.card_le_card hK_er
  rw [Finset.card_erase_of_mem hv] at hce
  omega

lemma not_all_nbrs_in_kclique {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_card : K.card = Δ - 1) {u : V} (hu : u ∉ K) :
    (K \ G.neighborFinset u).Nonempty := by
  by_contra hemp
  have hsub : K ⊆ G.neighborFinset u :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
  have hcl : G.IsNClique Δ (insert u K) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haK <;>
        rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact absurd rfl hab
      · exact (mem_neighborFinset_iff G).mp (hsub hbK)
      · exact ((mem_neighborFinset_iff G).mp (hsub haK)).symm
      · exact hK_cl haK hbK hab
    · rw [Finset.card_insert_of_notMem hu, hK_card]
      have := M.hΔ; omega
  exact M.hfree (insert u K) hcl

lemma common_clique_tri_deg_gt {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V)
    {y₁ y₂ y₃ : V}
    (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃)
    (hn12 : ¬ G.Adj y₁ y₂) (hn13 : ¬ G.Adj y₁ y₃) (hn23 : ¬ G.Adj y₂ y₃)
    (C₁₂ C₁₃ : Finset V) (hC12_cl : G.IsClique C₁₂) (hC13_cl : G.IsClique C₁₃)
    (hC12_card : C₁₂.card = Δ - 2) (hC13_card : C₁₃.card = Δ - 2)
    (hC12_sub : C₁₂ ⊆ (G.neighborFinset y₁ \ K) ∩ (G.neighborFinset y₂ \ K))
    (hC13_sub : C₁₃ ⊆ (G.neighborFinset y₁ \ K) ∩ (G.neighborFinset y₃ \ K))
    (hy1_nbrK : (G.neighborFinset y₁ ∩ K).Nonempty) : False := by
  classical
  have hy1_sdiff_le : (G.neighborFinset y₁ \ K).card ≤ Δ - 1 := by
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y₁) K
    have hd := (G.degree_le_maxDegree y₁).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd
    have hpos := hy1_nbrK.card_pos
    omega
  by_cases heqC : C₁₂ = C₁₃
  · subst heqC
    let C := C₁₂
    have hy1_C : C ⊆ G.neighborFinset y₁ :=
      fun t ht => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub ht)).1).1
    have hy2_C : C ⊆ G.neighborFinset y₂ :=
      fun t ht => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub ht)).2).1
    have hy3_C : C ⊆ G.neighborFinset y₃ :=
      fun t ht => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC13_sub ht)).2).1
    have hy1_nC : y₁ ∉ C := fun h => G.loopless.irrefl y₁ ((mem_neighborFinset_iff G).mp (hy1_C h))
    have hy2_nC : y₂ ∉ C := fun h => G.loopless.irrefl y₂ ((mem_neighborFinset_iff G).mp (hy2_C h))
    have hy3_nC : y₃ ∉ C := fun h => G.loopless.irrefl y₃ ((mem_neighborFinset_iff G).mp (hy3_C h))
    have hC_nbrs : ∀ c ∈ C, G.neighborFinset c ⊆ insert y₁ (insert y₂ (insert y₃ C)) := by
      intro c hc
      have hsub_c : insert y₁ (insert y₂ (insert y₃ (C.erase c))) ⊆ G.neighborFinset c := by
        intro t ht
        refine (mem_neighborFinset_iff G).mpr ?_
        rcases Finset.mem_insert.mp ht with rfl | ht1
        · exact ((mem_neighborFinset_iff G).mp (hy1_C hc)).symm
        · rcases Finset.mem_insert.mp ht1 with rfl | ht2
          · exact ((mem_neighborFinset_iff G).mp (hy2_C hc)).symm
          · rcases Finset.mem_insert.mp ht2 with rfl | htC
            · exact ((mem_neighborFinset_iff G).mp (hy3_C hc)).symm
            · exact hC12_cl hc (Finset.mem_erase.mp htC).2 (Finset.mem_erase.mp htC).1.symm
      have hc_sub_card : (insert y₁ (insert y₂ (insert y₃ (C.erase c)))).card = Δ := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_erase_of_mem hc, hC12_card]
        · have := M.hΔ; omega
        · intro h; exact hy3_nC (Finset.mem_erase.mp h).2
        · intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hy₂₃ h1
          · exact hy2_nC (Finset.mem_erase.mp h2).2
        · intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hy₁₂ h1
          · rcases Finset.mem_insert.mp h2 with h21 | h22
            · exact hy₁₃ h21
            · exact hy1_nC (Finset.mem_erase.mp h22).2
      have hd_c := (G.degree_le_maxDegree c).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd_c
      have heq_sub := Finset.eq_of_subset_of_card_le hsub_c (by omega)
      intro t ht
      rw [← heq_sub] at ht
      rcases Finset.mem_insert.mp ht with h1 | ht1
      · exact h1 ▸ Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp ht1 with h2 | ht2
        · exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp ht2 with h3 | htC
          · exact h3 ▸
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mp htC).2))
    let D := insert y₁ (insert y₂ (insert y₃ C))
    rcases mince_color_delete M D ⟨y₁, Finset.mem_insert_self _ _⟩ with ⟨f⟩
    let forbid : Finset (Fin (Δ - 1)) :=
      ((G.neighborFinset y₁ \ D) ∪ (G.neighborFinset y₂ \ D) ∪
        (G.neighborFinset y₃ \ D)).attach.image fun w =>
          f ⟨w.1, by
            rcases Finset.mem_union.mp w.2 with h1 | h3
            · rcases Finset.mem_union.mp h1 with h11 | h12
              · exact (Finset.mem_sdiff.mp h11).2
              · exact (Finset.mem_sdiff.mp h12).2
            · exact (Finset.mem_sdiff.mp h3).2⟩
    have hyi_sdiff_le : ∀ y, C ⊆ G.neighborFinset y → (G.neighborFinset y \ D).card ≤ 2 :=
      fun y hyC => by
        have hsub_C : C ⊆ G.neighborFinset y ∩ D := fun t ht =>
          Finset.mem_inter.mpr ⟨hyC ht,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))⟩
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y) D
        have hd := (G.degree_le_maxDegree y).trans M.hmax
        rw [← G.card_neighborFinset_eq_degree] at hd
        have hc := Finset.card_le_card hsub_C
        rw [hC12_card] at hc
        omega
    have hforb_card : forbid.card ≤ 6 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      have hc1 := Finset.card_union_le
        ((G.neighborFinset y₁ \ D) ∪ (G.neighborFinset y₂ \ D)) (G.neighborFinset y₃ \ D)
      have hc2 := Finset.card_union_le (G.neighborFinset y₁ \ D) (G.neighborFinset y₂ \ D)
      have h1 := hyi_sdiff_le y₁ hy1_C
      have h2 := hyi_sdiff_le y₂ hy2_C
      have h3 := hyi_sdiff_le y₃ hy3_C
      omega
    have hfree_c : (Finset.univ \ forbid).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have := M.hΔ; omega
    rcases hfree_c with ⟨c_star, hc_mem⟩
    have hc_not : c_star ∉ forbid := (Finset.mem_sdiff.mp hc_mem).2
    let rem : Finset (Fin (Δ - 1)) := Finset.univ.erase c_star
    have hcard_bij : C.card = rem.card := by
      rw [hC12_card, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      have := M.hΔ; omega
    let eC := Finset.equivOfCardEq hcard_bij
    let col : V → Fin (Δ - 1) := fun v =>
      if hy : v = y₁ ∨ v = y₂ ∨ v = y₃ then c_star
      else if hvC : v ∈ C then (eC ⟨v, hvC⟩).1
      else f ⟨v, fun h => by
        rcases Finset.mem_insert.mp h with h1 | hrest
        · exact hy (Or.inl h1)
        · rcases Finset.mem_insert.mp hrest with h2 | hrest2
          · exact hy (Or.inr (Or.inl h2))
          · rcases Finset.mem_insert.mp hrest2 with h3 | hC
            · exact hy (Or.inr (Or.inr h3))
            · exact hvC hC⟩
    apply M.hnot
    refine colorable_of_properOn_univ G col fun a _ b _ hadj => ?_
    have hn_y_col : ∀ yi ∈ ({y₁, y₂, y₃} : Finset V), ∀ w (hwD : w ∉ D),
        (yi = y₁ ∧ C ⊆ G.neighborFinset y₁) ∨ (yi = y₂ ∧ C ⊆ G.neighborFinset y₂) ∨
        (yi = y₃ ∧ C ⊆ G.neighborFinset y₃) → G.Adj yi w → f ⟨w, hwD⟩ ≠ c_star := by
      intro yi _ w hwD hinfo hadj_yw heq
      apply hc_not
      have hmem_sdiff : w ∈ G.neighborFinset yi \ D :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hadj_yw, hwD⟩
      have hmem_u : w ∈ (G.neighborFinset y₁ \ D) ∪ (G.neighborFinset y₂ \ D) ∪
          (G.neighborFinset y₃ \ D) := by
        rcases hinfo with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem_sdiff)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem_sdiff)
        · exact Finset.mem_union_right _ hmem_sdiff
      exact Finset.mem_image.mpr ⟨⟨w, hmem_u⟩, Finset.mem_attach _ _, heq⟩
    by_cases haY : a = y₁ ∨ a = y₂ ∨ a = y₃ <;> by_cases hbY : b = y₁ ∨ b = y₂ ∨ b = y₃
    · exfalso
      rcases haY with rfl | rfl | rfl <;> rcases hbY with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hn12 hadj
      · exact hn13 hadj
      · exact hn12 hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hn23 hadj
      · exact hn13 hadj.symm
      · exact hn23 hadj.symm
      · exact G.loopless.irrefl _ hadj
    · dsimp only [col]
      simp only [haY, hbY, ↓reduceDIte]
      by_cases hbC : b ∈ C
      · simp only [hbC, ↓reduceDIte]
        have hne_c : (eC ⟨b, hbC⟩).1 ≠ c_star := (Finset.mem_erase.mp (eC ⟨b, hbC⟩).2).1
        exact hne_c.symm
      · simp only [hbC, ↓reduceDIte]
        have hbD : b ∉ D := fun h => by
          rcases Finset.mem_insert.mp h with h1 | hr1
          · exact hbY (Or.inl h1)
          · rcases Finset.mem_insert.mp hr1 with h2 | hr2
            · exact hbY (Or.inr (Or.inl h2))
            · rcases Finset.mem_insert.mp hr2 with h3 | hC
              · exact hbY (Or.inr (Or.inr h3))
              · exact hbC hC
        have hne := hn_y_col a (by simpa using haY) b hbD (by
          rcases haY with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, hy1_C⟩
          · exact Or.inr (Or.inl ⟨rfl, hy2_C⟩)
          · exact Or.inr (Or.inr ⟨rfl, hy3_C⟩)) hadj
        exact hne.symm
    · dsimp only [col]
      simp only [haY, hbY, ↓reduceDIte]
      by_cases haC : a ∈ C
      · simp only [haC, ↓reduceDIte]
        exact (Finset.mem_erase.mp (eC ⟨a, haC⟩).2).1
      · simp only [haC, ↓reduceDIte]
        have haD : a ∉ D := fun h => by
          rcases Finset.mem_insert.mp h with h1 | hr1
          · exact haY (Or.inl h1)
          · rcases Finset.mem_insert.mp hr1 with h2 | hr2
            · exact haY (Or.inr (Or.inl h2))
            · rcases Finset.mem_insert.mp hr2 with h3 | hC
              · exact haY (Or.inr (Or.inr h3))
              · exact haC hC
        exact hn_y_col b (by simpa using hbY) a haD (by
          rcases hbY with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, hy1_C⟩
          · exact Or.inr (Or.inl ⟨rfl, hy2_C⟩)
          · exact Or.inr (Or.inr ⟨rfl, hy3_C⟩)) hadj.symm
    · by_cases haC : a ∈ C
      · have hbin := hC_nbrs a haC ((mem_neighborFinset_iff G).mpr hadj)
        have hbC : b ∈ C := by
          rcases Finset.mem_insert.mp hbin with h1 | hr1
          · exact absurd (Or.inl h1) hbY
          · rcases Finset.mem_insert.mp hr1 with h2 | hr2
            · exact absurd (Or.inr (Or.inl h2)) hbY
            · rcases Finset.mem_insert.mp hr2 with h3 | hC
              · exact absurd (Or.inr (Or.inr h3)) hbY
              · exact hC
        dsimp only [col]
        simp only [haY, hbY, haC, hbC, ↓reduceDIte]
        intro heq
        have heq' : (⟨a, haC⟩ : {t // t ∈ C}) = ⟨b, hbC⟩ := eC.injective (Subtype.ext heq)
        exact G.ne_of_adj hadj (congrArg Subtype.val heq')
      · by_cases hbC : b ∈ C
        · have hain := hC_nbrs b hbC ((mem_neighborFinset_iff G).mpr hadj.symm)
          exfalso
          rcases Finset.mem_insert.mp hain with h1 | hr1
          · exact haY (Or.inl h1)
          · rcases Finset.mem_insert.mp hr1 with h2 | hr2
            · exact haY (Or.inr (Or.inl h2))
            · rcases Finset.mem_insert.mp hr2 with h3 | hC
              · exact haY (Or.inr (Or.inr h3))
              · exact haC hC
        · dsimp only [col]
          simp only [haY, hbY, haC, hbC, ↓reduceDIte]
          exact f.valid hadj
  · have hdiff_ab : (C₁₂ \ C₁₃).Nonempty ∧ (C₁₃ \ C₁₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty]
      constructor
      · intro hemp
        apply heqC
        exact Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          (by rw [hC12_card, hC13_card])
      · intro hemp
        apply heqC
        exact (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          (by rw [hC12_card, hC13_card])).symm
    rcases hdiff_ab with ⟨⟨a, ha12⟩, ⟨b, hb13⟩⟩
    have ha_in12 : a ∈ C₁₂ := (Finset.mem_sdiff.mp ha12).1
    have ha_not13 : a ∉ C₁₃ := (Finset.mem_sdiff.mp ha12).2
    have hb_in13 : b ∈ C₁₃ := (Finset.mem_sdiff.mp hb13).1
    have hb_not12 : b ∉ C₁₂ := (Finset.mem_sdiff.mp hb13).2
    have hab : a ≠ b := fun h => hb_not12 (h ▸ ha_in12)
    have hsub_u : C₁₂ ∪ C₁₃ ⊆ G.neighborFinset y₁ \ K := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht1 | ht2
      · exact (Finset.mem_inter.mp (hC12_sub ht1)).1
      · exact (Finset.mem_inter.mp (hC13_sub ht2)).1
    have hc_inter : Δ - 3 ≤ (C₁₂ ∩ C₁₃).card := by
      have hc := Finset.card_union_add_card_inter C₁₂ C₁₃
      have hcu := Finset.card_le_card hsub_u
      omega
    have hc_ne : (C₁₂ ∩ C₁₃).Nonempty := by
      rw [← Finset.card_pos]
      have := M.hΔ; omega
    rcases hc_ne with ⟨c, hc⟩
    have hc12 : c ∈ C₁₂ := (Finset.mem_inter.mp hc).1
    have hc13 : c ∈ C₁₃ := (Finset.mem_inter.mp hc).2
    have hca : c ≠ a := fun h => ha_not13 (h ▸ hc13)
    have hcb : c ≠ b := fun h => hb_not12 (h ▸ hc12)
    have hy1_C12 : ∀ t ∈ C₁₂, t ≠ y₁ ∧ t ≠ y₂ ∧ t ≠ y₃ := fun t ht => by
      have ht1 := (mem_neighborFinset_iff G).mp
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub ht)).1).1
      have ht2 := (mem_neighborFinset_iff G).mp
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub ht)).2).1
      refine ⟨(G.ne_of_adj ht1).symm, (G.ne_of_adj ht2).symm, fun h => hn13 (h ▸ ht1)⟩
    have hy1_C13 : ∀ t ∈ C₁₃, t ≠ y₁ ∧ t ≠ y₂ ∧ t ≠ y₃ := fun t ht => by
      have ht1 := (mem_neighborFinset_iff G).mp
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC13_sub ht)).1).1
      have ht3 := (mem_neighborFinset_iff G).mp
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC13_sub ht)).2).1
      refine ⟨(G.ne_of_adj ht1).symm, fun h => hn12 (h ▸ ht1), (G.ne_of_adj ht3).symm⟩
    let extr := insert a (insert b (insert y₁ (insert y₂ (insert y₃ ((C₁₂ ∩ C₁₃).erase c)))))
    have hextr_sub : extr ⊆ G.neighborFinset c := by
      intro t ht
      refine (mem_neighborFinset_iff G).mpr ?_
      rcases Finset.mem_insert.mp ht with rfl | h1
      · exact hC12_cl hc12 ha_in12 hca
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hC13_cl hc13 hb_in13 hcb
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact ((mem_neighborFinset_iff G).mp
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub hc12)).1).1).symm
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · exact ((mem_neighborFinset_iff G).mp
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC12_sub hc12)).2).1).symm
            · rcases Finset.mem_insert.mp h4 with rfl | h5
              · exact ((mem_neighborFinset_iff G).mp
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC13_sub hc13)).2).1).symm
              · exact hC12_cl hc12 (Finset.mem_inter.mp (Finset.mem_erase.mp h5).2).1
                  (Finset.mem_erase.mp h5).1.symm
    have hcard_extr : Δ + 1 ≤ extr.card := by
      have ha_n : a ∉ insert b (insert y₁ (insert y₂ (insert y₃ ((C₁₂ ∩ C₁₃).erase c)))) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_inter]
        have haY := hy1_C12 a ha_in12
        rintro (h | h | h | h | ⟨_, _, h13⟩)
        · exact hab h
        · exact haY.1 h
        · exact haY.2.1 h
        · exact haY.2.2 h
        · exact ha_not13 h13
      have hb_n : b ∉ insert y₁ (insert y₂ (insert y₃ ((C₁₂ ∩ C₁₃).erase c))) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_inter]
        have hbY := hy1_C13 b hb_in13
        rintro (h | h | h | ⟨_, h12, _⟩)
        · exact hbY.1 h
        · exact hbY.2.1 h
        · exact hbY.2.2 h
        · exact hb_not12 h12
      have hy1_n : y₁ ∉ insert y₂ (insert y₃ ((C₁₂ ∩ C₁₃).erase c)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_inter]
        rintro (h | h | ⟨_, h12, _⟩)
        · exact hy₁₂ h
        · exact hy₁₃ h
        · exact (hy1_C12 y₁ h12).1 rfl
      have hy2_n : y₂ ∉ insert y₃ ((C₁₂ ∩ C₁₃).erase c) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_inter]
        rintro (h | ⟨_, h12, _⟩)
        · exact hy₂₃ h
        · exact (hy1_C12 y₂ h12).2.1 rfl
      have hy3_n : y₃ ∉ (C₁₂ ∩ C₁₃).erase c := by
        simp only [Finset.mem_erase, Finset.mem_inter]
        rintro ⟨_, _, h13⟩
        exact (hy1_C13 y₃ h13).2.2 rfl
      dsimp only [extr]
      rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hb_n,
        Finset.card_insert_of_notMem hy1_n, Finset.card_insert_of_notMem hy2_n,
        Finset.card_insert_of_notMem hy3_n, Finset.card_erase_of_mem hc]
      omega
    have hc_deg := (G.degree_le_maxDegree c).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hc_deg
    have := Finset.card_le_card hextr_sub
    omega

lemma lemma_2_1_part1 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_card : K.card = Δ - 1) :
    ∀ u ∉ K, (G.neighborFinset u ∩ K).card ≤ 4 := by
  classical
  intro u hu_not
  by_contra hgt
  let M₀ := G.neighborFinset u ∩ K
  have hM₀_ge : 5 ≤ M₀.card := by dsimp only [M₀]; omega
  have hK_diff_ne : (K \ M₀).Nonempty := by
    rcases not_all_nbrs_in_kclique M K hK_cl hK_card hu_not with ⟨z, hz⟩
    have hzK := (Finset.mem_sdiff.mp hz).1
    have hzn := (Finset.mem_sdiff.mp hz).2
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzK, fun hM => hzn (Finset.mem_inter.mp hM).1⟩⟩
  by_cases hcaseA : ∃ w ∈ M₀, G.neighborFinset w \ K = {u}
  · rcases hcaseA with ⟨w, hwM₀, hw_ext⟩
    have hwK : w ∈ K := (Finset.mem_inter.mp hwM₀).2
    rcases hK_diff_ne with ⟨z, hz_diff⟩
    have hzK : z ∈ K := (Finset.mem_sdiff.mp hz_diff).1
    have hz_nM₀ : z ∉ M₀ := (Finset.mem_sdiff.mp hz_diff).2
    have hz_nu : ¬ G.Adj u z := fun hadj =>
      hz_nM₀ (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hzK⟩)
    rcases mince_color_delete M K ⟨w, hwK⟩ with ⟨f⟩
    let forb_u : Finset (Fin (Δ - 1)) :=
      (G.neighborFinset u \ K).attach.image fun t => f ⟨t.1, (Finset.mem_sdiff.mp t.2).2⟩
    let forb_z : Finset (Fin (Δ - 1)) :=
      (G.neighborFinset z \ K).attach.image fun t => f ⟨t.1, (Finset.mem_sdiff.mp t.2).2⟩
    have hfu_card : forb_u.card ≤ Δ - 5 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) K
      have hd := (G.degree_le_maxDegree u).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd
      omega
    have hfz_card : forb_z.card ≤ 2 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      exact clique_ext_card_le_two M K hK_cl hK_card hzK
    have hc_star_ex : (Finset.univ \ (forb_u ∪ forb_z)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have := Finset.card_union_le forb_u forb_z
      have := M.hΔ; omega
    rcases hc_star_ex with ⟨c_star, hc_mem⟩
    have hc_nu : c_star ∉ forb_u := fun h =>
      (Finset.mem_sdiff.mp hc_mem).2 (Finset.mem_union_left _ h)
    have hc_nz : c_star ∉ forb_z := fun h =>
      (Finset.mem_sdiff.mp hc_mem).2 (Finset.mem_union_right _ h)
    let u' : {v : V // v ∉ K} := ⟨u, hu_not⟩
    let f' : {v : V // v ∉ K} → Fin (Δ - 1) := Function.update f u' c_star
    have hf' : ∀ (a b : {v : V // v ∉ K}), G.Adj a.1 b.1 → f' a ≠ f' b := by
      intro a b hadj
      by_cases hau : a = u' <;> by_cases hbu : b = u'
      · exact absurd (congrArg Subtype.val (hau.trans hbu.symm)) (G.ne_of_adj hadj)
      · subst hau
        dsimp only [f']
        rw [Function.update_self, Function.update_of_ne hbu]
        intro heq
        apply hc_nu
        refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset_iff G).mpr hadj, b.2⟩⟩, Finset.mem_attach _ _, heq.symm⟩
      · subst hbu
        dsimp only [f']
        rw [Function.update_self, Function.update_of_ne hau]
        intro heq
        apply hc_nu
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset_iff G).mpr hadj.symm, a.2⟩⟩, Finset.mem_attach _ _, heq⟩
      · dsimp only [f']
        rw [Function.update_of_ne hau, Function.update_of_ne hbu]
        exact f.valid hadj
    refine M.hnot (hall_extend_clique G K hK_cl f' hf' fun S hS => ?_)
    · change S.card ≤ (S.biUnion (availList G K f')).card
      by_cases hS0 : S.card = 0
      · omega
      · by_cases hS_small : S.card ≤ Δ - 3
        · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
          have hge := card_availList_ge G K f' v₀
            (clique_ext_card_le_two M K hK_cl hK_card (hS hv₀))
          exact hS_small.trans (hge.trans (Finset.card_le_card
            (Finset.subset_biUnion_of_mem _ hv₀)))
        · have hc_in_z : c_star ∈ availList G K f' z := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩
            by_cases htu : t = u
            · exact hz_nu (htu ▸ (mem_neighborFinset_iff G).mp htn).symm
            · apply hc_nz
              refine Finset.mem_image.mpr ⟨⟨t, Finset.mem_sdiff.mpr ⟨htn, ht⟩⟩,
                Finset.mem_attach _ _, ?_⟩
              dsimp only [f'] at heq
              rw [Function.update_of_ne (fun h => htu (congrArg Subtype.val h))] at heq
              exact heq
          have hw_ge : Δ - 2 ≤ (availList G K f' w).card := by
            have := card_availList_ge G K f' w (d := 1) (by rw [hw_ext, Finset.card_singleton])
            omega
          by_cases hS_full : S.card = Δ - 1
          · have hSeq : S = K := Finset.eq_of_subset_of_card_le hS (by omega)
            have hzS : z ∈ S := hSeq ▸ hzK
            have hwS : w ∈ S := hSeq ▸ hwK
            have hc_notin_w : c_star ∉ availList G K f' w := by
              intro hmem
              have hwa : u ∈ G.neighborFinset w := by
                have := hw_ext ▸ Finset.mem_singleton_self u
                exact (Finset.mem_sdiff.mp this).1
              have hbad := (Finset.mem_filter.mp hmem).2 u hwa hu_not
              apply hbad
              dsimp only [f']; exact Function.update_self _ _ _
            have hsub_u : insert c_star (availList G K f' w) ⊆
                S.biUnion (availList G K f') := by
              intro c hc
              rcases Finset.mem_insert.mp hc with rfl | hcw
              · exact Finset.mem_biUnion.mpr ⟨z, hzS, hc_in_z⟩
              · exact Finset.mem_biUnion.mpr ⟨w, hwS, hcw⟩
            have hci := Finset.card_le_card hsub_u
            rw [Finset.card_insert_of_notMem hc_notin_w] at hci
            omega
          · have hS_card : S.card = Δ - 2 := by
              have := Finset.card_le_card hS
              omega
            by_cases hwS : w ∈ S
            · exact hS_card ▸ hw_ge.trans (Finset.card_le_card
                (Finset.subset_biUnion_of_mem _ hwS))
            · have hzS : z ∈ S := by
                by_contra hz_nS
                have hsub_er : S ⊆ (K.erase w).erase z := fun t ht =>
                  Finset.mem_erase.mpr ⟨fun h => hz_nS (h ▸ ht),
                    Finset.mem_erase.mpr ⟨fun h => hwS (h ▸ ht), hS ht⟩⟩
                have hc_er := Finset.card_le_card hsub_er
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
                  ⟨fun h : z = w => hz_nM₀ (h.symm ▸ hwM₀), hzK⟩),
                  Finset.card_erase_of_mem hwK] at hc_er
                omega
              have hy_ex : ((M₀.erase w) ∩ S).Nonempty := by
                rw [← Finset.card_pos]
                have hsub_er : M₀.erase w ⊆ K :=
                  (Finset.erase_subset w M₀).trans Finset.inter_subset_right
                have hc_er := Finset.card_union_add_card_inter (M₀.erase w) S
                have hc_u : (M₀.erase w ∪ S).card ≤ K.card :=
                  Finset.card_le_card (Finset.union_subset hsub_er hS)
                have hcw : (M₀.erase w).card = M₀.card - 1 := by
                  rw [Finset.card_erase_of_mem hwM₀]
                omega
              rcases hy_ex with ⟨y, hy⟩
              have hyM₀ : y ∈ M₀ := (Finset.mem_erase.mp (Finset.mem_inter.mp hy).1).2
              have hyS : y ∈ S := (Finset.mem_inter.mp hy).2
              have hyK : y ∈ K := (Finset.mem_inter.mp hyM₀).2
              have hc_notin_y : c_star ∉ availList G K f' y := by
                intro hmem
                have huy : u ∈ G.neighborFinset y :=
                  (mem_neighborFinset_iff G).mpr
                    ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hyM₀).1).symm
                have hya := (Finset.mem_filter.mp hmem).2 u huy hu_not
                apply hya; dsimp only [f']; exact Function.update_self _ _ _
              have hge_y := card_availList_ge G K f' y
                (clique_ext_card_le_two M K hK_cl hK_card hyK)
              have hsub_u : insert c_star (availList G K f' y) ⊆
                  S.biUnion (availList G K f') := by
                intro c hc
                rcases Finset.mem_insert.mp hc with rfl | hcy
                · exact Finset.mem_biUnion.mpr ⟨z, hzS, hc_in_z⟩
                · exact Finset.mem_biUnion.mpr ⟨y, hyS, hcy⟩
              have hci := Finset.card_le_card hsub_u
              rw [Finset.card_insert_of_notMem hc_notin_y] at hci
              omega
  · push Not at hcaseA
    have he_ex : ∀ w ∈ M₀, ∃ y ∈ G.neighborFinset w \ K, y ≠ u := fun w hwM₀ => by
      have hwK : w ∈ K := (Finset.mem_inter.mp hwM₀).2
      have huw : u ∈ G.neighborFinset w \ K :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr
          ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hwM₀).1).symm, hu_not⟩
      by_contra hnone
      push Not at hnone
      apply hcaseA w hwM₀
      ext t
      constructor
      · intro ht
        by_cases htu : t = u
        · exact htu ▸ Finset.mem_singleton_self u
        · exact absurd (hnone t ht) htu
      · intro ht
        have : t = u := by simpa using ht
        exact this ▸ huw
    let e : V → V := fun w => if hw : w ∈ M₀ then Classical.choose (he_ex w hw) else w
    have he_prop : ∀ w ∈ M₀,
        e w ∉ K ∧ e w ≠ u ∧ G.Adj w (e w) ∧ G.neighborFinset w \ K = {u, e w} := by
      intro w hwM₀
      have hs := Classical.choose_spec (he_ex w hwM₀)
      have he_eq : e w = Classical.choose (he_ex w hwM₀) := by simp only [e, hwM₀, ↓reduceDIte]
      rw [he_eq]
      have he_notK := (Finset.mem_sdiff.mp hs.1).2
      have he_adj := (mem_neighborFinset_iff G).mp (Finset.mem_sdiff.mp hs.1).1
      refine ⟨he_notK, hs.2, he_adj, ?_⟩
      have hsub : {u, Classical.choose (he_ex w hwM₀)} ⊆ G.neighborFinset w \ K := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr
            ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hwM₀).1).symm, hu_not⟩
        · have : t = Classical.choose (he_ex w hwM₀) := by simpa using ht2
          exact this ▸ hs.1
      have hcard_le := clique_ext_card_le_two M K hK_cl hK_card (Finset.mem_inter.mp hwM₀).2
      have hc2 : ({u, Classical.choose (he_ex w hwM₀)} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        simpa using hs.2.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let Y₀ := M₀.image e
    by_cases hY_one : Y₀.card = 1
    · rcases Finset.card_eq_one.mp hY_one with ⟨y₀, hY_eq⟩
      have hy₀_mem : y₀ ∈ Y₀ := hY_eq ▸ Finset.mem_singleton_self y₀
      rcases Finset.mem_image.mp hy₀_mem with ⟨w₀, hw₀M₀, hw₀_e⟩
      have hy₀_notK : y₀ ∉ K := hw₀_e ▸ (he_prop w₀ hw₀M₀).1
      have hy₀_ne_u : y₀ ≠ u := hw₀_e ▸ (he_prop w₀ hw₀M₀).2.1
      have hM₀_sub_y₀ : M₀ ⊆ G.neighborFinset y₀ ∩ K := fun w hwM₀ => by
        have hew : e w ∈ Y₀ := Finset.mem_image.mpr ⟨w, hwM₀, rfl⟩
        rw [hY_eq, Finset.mem_singleton] at hew
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
          (hew ▸ (he_prop w hwM₀).2.2.1).symm, (Finset.mem_inter.mp hwM₀).2⟩
      rcases not_all_nbrs_in_kclique M K hK_cl hK_card hy₀_notK with ⟨z₁, hz₁_mem⟩
      have hz₁K : z₁ ∈ K := (Finset.mem_sdiff.mp hz₁_mem).1
      have hz₁_ny₀ : ¬ G.Adj y₀ z₁ := fun hadj =>
        (Finset.mem_sdiff.mp hz₁_mem).2 ((mem_neighborFinset_iff G).mpr hadj)
      have hz₁_nM₀ : z₁ ∉ M₀ := fun h =>
        hz₁_ny₀ ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp (hM₀_sub_y₀ h)).1)
      have hz₁_nu : ¬ G.Adj u z₁ := fun hadj =>
        hz₁_nM₀ (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hz₁K⟩)
      by_cases hKM_one : (K \ M₀).card = 1
      · have hK_er : K.erase z₁ = M₀ := by
          have hKM_eq : K \ M₀ = {z₁} := Finset.eq_of_subset_of_card_le
            (fun t ht => by
              rcases Finset.card_eq_one.mp hKM_one with ⟨a, ha⟩
              rw [ha, Finset.mem_singleton] at ht
              have hz_in : z₁ ∈ K \ M₀ := Finset.mem_sdiff.mpr ⟨hz₁K, hz₁_nM₀⟩
              rw [ha, Finset.mem_singleton] at hz_in
              rw [ht, ← hz_in]
              exact Finset.mem_singleton_self _)
            (by rw [hKM_one, Finset.card_singleton])
          ext t
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨htz, htK⟩
            by_contra htnM
            have htm : t ∈ K \ M₀ := Finset.mem_sdiff.mpr ⟨htK, htnM⟩
            rw [hKM_eq, Finset.mem_singleton] at htm
            exact htz htm
          · intro htM
            exact ⟨fun h => hz₁_nM₀ (h ▸ htM), (Finset.mem_inter.mp htM).2⟩
        have hun_y₀ : ¬ G.Adj u y₀ := by
          intro hadj
          have hcl : G.IsNClique Δ (insert u (insert y₀ (K.erase z₁))) := by
            rw [SimpleGraph.isNClique_iff]
            refine ⟨?_, ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
                rcases Finset.mem_insert.mp hb with rfl | hb1
              · exact absurd rfl hab
              · rcases Finset.mem_insert.mp hb1 with rfl | hbK
                · exact hadj
                · rw [hK_er] at hbK; exact (mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hbK).1
              · rcases Finset.mem_insert.mp ha1 with rfl | haK
                · exact hadj.symm
                · rw [hK_er] at haK
                  exact ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp haK).1).symm
              · rcases Finset.mem_insert.mp ha1 with rfl | haK <;>
                  rcases Finset.mem_insert.mp hb1 with rfl | hbK
                · exact absurd rfl hab
                · rw [hK_er] at hbK
                  exact (mem_neighborFinset_iff G).mp (Finset.mem_inter.mp (hM₀_sub_y₀ hbK)).1
                · rw [hK_er] at haK
                  exact ((mem_neighborFinset_iff G).mp
                    (Finset.mem_inter.mp (hM₀_sub_y₀ haK)).1).symm
                · exact hK_cl (Finset.mem_erase.mp haK).2 (Finset.mem_erase.mp hbK).2 hab
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_erase_of_mem hz₁K, hK_card]
              · have := M.hΔ; omega
              · intro h; exact hy₀_notK (Finset.mem_erase.mp h).2
              · intro h
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact hy₀_ne_u h1.symm
                · exact hu_not (Finset.mem_erase.mp h2).2
          exact M.hfree _ hcl
        let D := insert y₀ K
        let S : V → Finset V := fun z => if z = u then {u, z₁, y₀} else {z}
        let G' := contractGraph G D S
        have hu_not_D : u ∉ D := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hy₀_ne_u h1.symm
          · exact hu_not h2
        let u' : {v : V // v ∉ D} := ⟨u, hu_not_D⟩
        have hu_deg : G'.degree u' < Δ - 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hc_im : (G'.neighborFinset u').card =
              ((G'.neighborFinset u').image Subtype.val).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
          rw [hc_im]
          have hsub : (G'.neighborFinset u').image Subtype.val ⊆
              (G.neighborFinset u \ K) ∪ (G.neighborFinset z₁ \ K) ∪
              (G.neighborFinset y₀ \ K) := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
            have hadj := (mem_neighborFinset_iff G').mp ht'
            rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
            have ht_ne : t'.1 ≠ u := fun h => hadj.1 (Subtype.ext h.symm)
            have hb_eq : b = t'.1 := by simpa [S, ht_ne] using hb
            subst hb_eq
            have ht_nK : t'.1 ∉ K := fun h => t'.2 (Finset.mem_insert_of_mem h)
            simp only [S, u', ite_true, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, ht_nK⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, ht_nK⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, ht_nK⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc2 := Finset.card_union_le (G.neighborFinset u \ K) (G.neighborFinset z₁ \ K)
          have hbnd_u : (G.neighborFinset u \ K).card ≤ 2 := by
            have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) K
            have hd := (G.degree_le_maxDegree u).trans M.hmax
            rw [← G.card_neighborFinset_eq_degree] at hd
            have hm : K.erase z₁ ⊆ G.neighborFinset u ∩ K := hK_er ▸ Subset.rfl
            have hc_er := Finset.card_le_card hm
            rw [Finset.card_erase_of_mem hz₁K, hK_card] at hc_er
            omega
          have hbnd_y₀ : (G.neighborFinset y₀ \ K).card ≤ 2 := by
            have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y₀) K
            have hd := (G.degree_le_maxDegree y₀).trans M.hmax
            rw [← G.card_neighborFinset_eq_degree] at hd
            have hm : K.erase z₁ ⊆ G.neighborFinset y₀ ∩ K := hK_er ▸ hM₀_sub_y₀
            have hc_er := Finset.card_le_card hm
            rw [Finset.card_erase_of_mem hz₁K, hK_card] at hc_er
            omega
          have hbnd_z₁ := clique_ext_card_le_two M K hK_cl hK_card hz₁K
          have := M.hΔ; omega
        have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall G' fun z => by
          by_cases hzu : z.1 = u
          · rw [show z = u' from Subtype.ext hzu]; exact hu_deg.le.trans (Nat.sub_le Δ 1)
          · let ψ : {t : V // t ∉ D} → V := fun y =>
              if y.1 = u then
                if G.Adj z.1 u then u else if G.Adj z.1 z₁ then z₁ else y₀
              else y.1
            refine (contractGraph_degree_le_inj G D S z ψ ?_ ?_).trans
              ((G.degree_le_maxDegree z.1).trans M.hmax)
            · intro y hy
              have hadj := (mem_neighborFinset_iff G').mp hy
              rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
              have ha_eq : a = z.1 := by simpa [S, hzu] using ha
              subst ha_eq
              by_cases hyu : y.1 = u
              · rw [hyu] at hb
                simp only [S, ite_true, Finset.mem_insert, Finset.mem_singleton] at hb
                dsimp only [ψ]
                simp only [hyu, ↓reduceIte]
                split_ifs with h1 h2
                · exact (mem_neighborFinset_iff G).mpr h1
                · exact (mem_neighborFinset_iff G).mpr h2
                · rcases hb with rfl | rfl | rfl
                  · exact absurd hab h1
                  · exact absurd hab h2
                  · exact (mem_neighborFinset_iff G).mpr hab
              · have hb_eq : b = y.1 := by simpa [S, hyu] using hb
                subst hb_eq
                dsimp only [ψ]; simp only [hyu, ↓reduceIte]
                exact (mem_neighborFinset_iff G).mpr hab
            · intro y₁ _ y₂ _ heq
              dsimp only [ψ] at heq
              by_cases h1 : y₁.1 = u <;> by_cases h2 : y₂.1 = u
              · exact Subtype.ext (h1.trans h2.symm)
              · exfalso
                simp only [h1, h2, ↓reduceIte] at heq
                apply y₂.2
                split_ifs at heq
                · exact absurd heq.symm h2
                · exact heq ▸ Finset.mem_insert_of_mem hz₁K
                · exact heq ▸ Finset.mem_insert_self y₀ K
              · exfalso
                simp only [h1, h2, ↓reduceIte] at heq
                apply y₁.2
                split_ifs at heq
                · exact absurd heq h1
                · exact heq.symm ▸ Finset.mem_insert_of_mem hz₁K
                · exact heq.symm ▸ Finset.mem_insert_self y₀ K
              · simp only [h1, h2, ↓reduceIte] at heq
                exact Subtype.ext heq
        have hfree' : G'.CliqueFree Δ := contractGraph_cliqueFree G D S M.hfree fun v hv => by
          have hv_eq : v.1 = u := by by_contra hne; apply hv; simp [S, hne]
          rw [show v = u' from Subtype.ext hv_eq]; exact hu_deg
        rcases mince_color_contract M D ⟨y₀, Finset.mem_insert_self _ _⟩ S hmax' hfree' with ⟨f'⟩
        let c_z := f' u'
        let rem : Finset (Fin (Δ - 1)) := Finset.univ.erase c_z
        have hcard_bij : (K.erase z₁).card = rem.card := by
          rw [Finset.card_erase_of_mem hz₁K, hK_card,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        let eK := Finset.equivOfCardEq hcard_bij
        let col : V → Fin (Δ - 1) := fun v =>
          if hvY : v = y₀ ∨ v = z₁ then c_z
          else if hvK : v ∈ K.erase z₁ then (eK ⟨v, hvK⟩).1
          else f' ⟨v, fun hD => by
            rcases Finset.mem_insert.mp hD with h1 | h2
            · exact hvY (Or.inl h1)
            · by_cases hvz : v = z₁
              · exact hvY (Or.inr hvz)
              · exact hvK (Finset.mem_erase.mpr ⟨hvz, h2⟩)⟩
        apply M.hnot
        refine colorable_of_properOn_univ G col fun a _ b _ hadj => ?_
        have hnot_D_ext : ∀ v, ¬ (v = y₀ ∨ v = z₁) → v ∉ K.erase z₁ → v ∉ D :=
            fun v hv1 hv2 hD => by
          rcases Finset.mem_insert.mp hD with h1 | h2
          · exact hv1 (Or.inl h1)
          · by_cases hvz : v = z₁
            · exact hv1 (Or.inr hvz)
            · exact hv2 (Finset.mem_erase.mpr ⟨hvz, h2⟩)
        by_cases haY : a = y₀ ∨ a = z₁ <;> by_cases hbY : b = y₀ ∨ b = z₁
        · exfalso
          rcases haY with rfl | rfl <;> rcases hbY with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact hz₁_ny₀ hadj
          · exact hz₁_ny₀ hadj.symm
          · exact G.loopless.irrefl _ hadj
        · dsimp only [col]
          simp only [haY, hbY, ↓reduceDIte]
          by_cases hbK : b ∈ K.erase z₁
          · simp only [hbK, ↓reduceDIte]
            exact (Finset.mem_erase.mp (eK ⟨b, hbK⟩).2).1.symm
          · simp only [hbK, ↓reduceDIte]
            have hbD := hnot_D_ext b hbY hbK
            have hbu : b ≠ u := by
              intro hbu; subst hbu
              rcases haY with rfl | rfl
              · exact hun_y₀ hadj.symm
              · exact hz₁_nu hadj.symm
            have hadj' : G'.Adj u' ⟨b, hbD⟩ := by
              refine ⟨fun h => hbu (congrArg Subtype.val h).symm, a, ?_, b, ?_, hadj⟩
              · simp only [S, u', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                rcases haY with rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
              · simp [S, hbu]
            exact f'.valid hadj'
        · dsimp only [col]
          simp only [haY, hbY, ↓reduceDIte]
          by_cases haK : a ∈ K.erase z₁
          · simp only [haK, ↓reduceDIte]
            exact (Finset.mem_erase.mp (eK ⟨a, haK⟩).2).1
          · simp only [haK, ↓reduceDIte]
            have haD := hnot_D_ext a haY haK
            have hau : a ≠ u := by
              intro hau; subst hau
              rcases hbY with rfl | rfl
              · exact hun_y₀ hadj
              · exact hz₁_nu hadj
            have hadj' : G'.Adj ⟨a, haD⟩ u' := by
              refine ⟨fun h => hau (congrArg Subtype.val h), a, ?_, b, ?_, hadj⟩
              · simp [S, hau]
              · simp only [S, u', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                rcases hbY with rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
            exact f'.valid hadj'
        · dsimp only [col]
          simp only [haY, hbY, ↓reduceDIte]
          by_cases haK : a ∈ K.erase z₁ <;> by_cases hbK : b ∈ K.erase z₁
          · simp only [haK, hbK, ↓reduceDIte]
            intro heq
            exact G.ne_of_adj hadj (congrArg Subtype.val (eK.injective (Subtype.ext heq)))
          · simp only [haK, hbK, ↓reduceDIte]
            have ha_er : a ∈ K.erase z₁ := haK
            rw [hK_er] at haK
            have hb_ext : b ∈ G.neighborFinset a \ K :=
              Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, fun h =>
                hbK (Finset.mem_erase.mpr ⟨fun hbz => hbY (Or.inr hbz), h⟩)⟩
            rw [(he_prop a haK).2.2.2] at hb_ext
            rcases Finset.mem_insert.mp hb_ext with hbu | hb2
            · have hbe_u' : (⟨b, hnot_D_ext b hbY hbK⟩ : {v : V // v ∉ D}) = u' := Subtype.ext hbu
              rw [hbe_u']
              exact (Finset.mem_erase.mp (eK ⟨a, ha_er⟩).2).1
            · exfalso
              have he_eq : e a = y₀ := by
                have hmem_Y : e a ∈ Y₀ := Finset.mem_image.mpr ⟨a, haK, rfl⟩
                rw [hY_eq, Finset.mem_singleton] at hmem_Y; exact hmem_Y
              exact hbY (Or.inl (by simpa [he_eq] using hb2))
          · simp only [haK, hbK, ↓reduceDIte]
            have hb_er : b ∈ K.erase z₁ := hbK
            rw [hK_er] at hbK
            have ha_ext : a ∈ G.neighborFinset b \ K :=
              Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hadj.symm, fun h =>
                haK (Finset.mem_erase.mpr ⟨fun haz => haY (Or.inr haz), h⟩)⟩
            rw [(he_prop b hbK).2.2.2] at ha_ext
            rcases Finset.mem_insert.mp ha_ext with hau | ha2
            · have hae_u' : (⟨a, hnot_D_ext a haY haK⟩ : {v : V // v ∉ D}) = u' := Subtype.ext hau
              rw [hae_u']
              exact (Finset.mem_erase.mp (eK ⟨b, hb_er⟩).2).1.symm
            · exfalso
              have he_eq : e b = y₀ := by
                have hmem_Y : e b ∈ Y₀ := Finset.mem_image.mpr ⟨b, hbK, rfl⟩
                rw [hY_eq, Finset.mem_singleton] at hmem_Y; exact hmem_Y
              exact haY (Or.inl (by simpa [he_eq] using ha2))
          · simp only [haK, hbK, ↓reduceDIte]
            have haD := hnot_D_ext a haY haK
            have hbD := hnot_D_ext b hbY hbK
            have hmem_S : ∀ z, z ∈ S z := fun z => by
              dsimp only [S]; split_ifs with h <;> simp [*]
            have hadj' : G'.Adj ⟨a, haD⟩ ⟨b, hbD⟩ :=
              ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h), a, hmem_S a, b, hmem_S b, hadj⟩
            exact f'.valid hadj'
      · have hKM_ge2 : 2 ≤ (K \ M₀).card := by
          have hpos : 0 < (K \ M₀).card :=
            Finset.card_pos.mpr ⟨z₁, Finset.mem_sdiff.mpr ⟨hz₁K, hz₁_nM₀⟩⟩
          omega
        have hz₂_ex : ((K \ M₀).erase z₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hz₁K, hz₁_nM₀⟩)]
          omega
        rcases hz₂_ex with ⟨z₂, hz₂_mem⟩
        have hz₂₁ : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂_mem).1
        have hz₂_diff := (Finset.mem_erase.mp hz₂_mem).2
        have hz₂K : z₂ ∈ K := (Finset.mem_sdiff.mp hz₂_diff).1
        have hz₂_nM₀ : z₂ ∉ M₀ := (Finset.mem_sdiff.mp hz₂_diff).2
        have hz₂_nu : ¬ G.Adj u z₂ := fun hadj =>
          hz₂_nM₀ (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hz₂K⟩)
        rcases mince_color_delete M K ⟨z₁, hz₁K⟩ with ⟨f⟩
        let u' : {v : V // v ∉ K} := ⟨u, hu_not⟩
        let y₀' : {v : V // v ∉ K} := ⟨y₀, hy₀_notK⟩
        have huy' : u' ≠ y₀' := fun h => hy₀_ne_u (congrArg Subtype.val h).symm
        let forb₁ : Finset (Fin (Δ - 1)) :=
          (G.neighborFinset z₁ \ K).attach.image fun t => f ⟨t.1, (Finset.mem_sdiff.mp t.2).2⟩
        let forb₂ : Finset (Fin (Δ - 1)) :=
          (G.neighborFinset z₂ \ insert y₀ K).attach.image fun t =>
            f ⟨t.1, fun hK => (Finset.mem_sdiff.mp t.2).2 (Finset.mem_insert_of_mem hK)⟩
        let used_u : Finset (Fin (Δ - 1)) :=
          (G.neighborFinset u \ insert y₀ K).attach.image fun t =>
            f ⟨t.1, fun hK => (Finset.mem_sdiff.mp t.2).2 (Finset.mem_insert_of_mem hK)⟩
        let used_y : Finset (Fin (Δ - 1)) :=
          (G.neighborFinset y₀ \ insert u K).attach.image fun t =>
            f ⟨t.1, fun hK => (Finset.mem_sdiff.mp t.2).2 (Finset.mem_insert_of_mem hK)⟩
        have hf1_le : forb₁.card ≤ 2 :=
          Finset.card_image_le.trans (by
            rw [Finset.card_attach]; exact clique_ext_card_le_two M K hK_cl hK_card hz₁K)
        have hf2_le : forb₂.card ≤ if G.Adj z₂ y₀ then 1 else 2 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_attach]
          have hc2 := clique_ext_card_le_two M K hK_cl hK_card hz₂K
          split_ifs with hzy
          · have hsub : G.neighborFinset z₂ \ insert y₀ K = (G.neighborFinset z₂ \ K).erase y₀ := by
              ext t; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr
              ⟨(mem_neighborFinset_iff G).mpr hzy, hy₀_notK⟩)]
            omega
          · have hsub : G.neighborFinset z₂ \ insert y₀ K ⊆ G.neighborFinset z₂ \ K :=
              Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
            exact (Finset.card_le_card hsub).trans hc2
        have hused_u_le : used_u.card ≤ Δ - 5 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_attach]
          have hsub : G.neighborFinset u \ insert y₀ K ⊆ G.neighborFinset u \ K :=
            Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) K
          have hd := (G.degree_le_maxDegree u).trans M.hmax
          rw [← G.card_neighborFinset_eq_degree] at hd
          have := Finset.card_le_card hsub
          omega
        have hused_y_le : used_y.card ≤ Δ - 5 := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_attach]
          have hsub : G.neighborFinset y₀ \ insert u K ⊆ G.neighborFinset y₀ \ K :=
            Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y₀) K
          have hd := (G.degree_le_maxDegree y₀).trans M.hmax
          rw [← G.card_neighborFinset_eq_degree] at hd
          have hcm := Finset.card_le_card hM₀_sub_y₀
          have := Finset.card_le_card hsub
          omega
        have hcy_ex : ((Finset.univ \ used_y) \ forb₁).Nonempty := by
          rw [← Finset.card_pos]
          have hs1 := Finset.card_sdiff_add_card_inter (Finset.univ \ used_y) forb₁
          have hs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (Δ - 1))) used_y
          have hle1 : ((Finset.univ \ used_y) ∩ forb₁).card ≤ forb₁.card :=
            Finset.card_le_card Finset.inter_subset_right
          have hle2 : (Finset.univ ∩ used_y).card ≤ used_y.card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_univ, Fintype.card_fin] at hs2
          have := M.hΔ; omega
        rcases hcy_ex with ⟨c_y, hcy_mem⟩
        have hc_y_Ay : c_y ∉ used_y :=
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hcy_mem).1).2
        have hc_y_nf1 : c_y ∉ forb₁ := (Finset.mem_sdiff.mp hcy_mem).2
        let forb₂' : Finset (Fin (Δ - 1)) := if G.Adj z₂ y₀ then insert c_y forb₂ else forb₂
        have hf2'_le : forb₂'.card ≤ 2 := by
          dsimp only [forb₂']
          split_ifs with hzy
          · have h1 := Finset.card_insert_le c_y forb₂
            simp only [hzy, ↓reduceIte] at hf2_le
            omega
          · simp only [hzy, ↓reduceIte] at hf2_le
            exact hf2_le
        have hcu_ex : ((Finset.univ \ used_u) \ insert c_y forb₂').Nonempty := by
          rw [← Finset.card_pos]
          have hs1 := Finset.card_sdiff_add_card_inter (Finset.univ \ used_u) (insert c_y forb₂')
          have hs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (Δ - 1))) used_u
          have hle1 : ((Finset.univ \ used_u) ∩ insert c_y forb₂').card ≤
              (insert c_y forb₂').card := Finset.card_le_card Finset.inter_subset_right
          have hci := Finset.card_insert_le c_y forb₂'
          have hle2 : (Finset.univ ∩ used_u).card ≤ used_u.card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_univ, Fintype.card_fin] at hs2
          have := M.hΔ; omega
        rcases hcu_ex with ⟨c_u, hcu_mem⟩
        have hc_u_Au : c_u ∉ used_u :=
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hcu_mem).1).2
        have hc_u_not_ins : c_u ∉ insert c_y forb₂' := (Finset.mem_sdiff.mp hcu_mem).2
        have hcu_cy : c_u ≠ c_y := fun h => hc_u_not_ins (h ▸ Finset.mem_insert_self _ _)
        have hc_u_nf2' : c_u ∉ forb₂' := fun h => hc_u_not_ins (Finset.mem_insert_of_mem h)
        let f' : {v : V // v ∉ K} → Fin (Δ - 1) :=
          Function.update (Function.update f y₀' c_y) u' c_u
        have hf' : ∀ (a b : {v : V // v ∉ K}), G.Adj a.1 b.1 → f' a ≠ f' b := by
          intro a b hadj
          by_cases hau : a = u' <;> by_cases hbu : b = u'
          · exact absurd (congrArg Subtype.val (hau.trans hbu.symm)) (G.ne_of_adj hadj)
          · subst hau
            dsimp only [f']; rw [Function.update_self, Function.update_of_ne hbu]
            by_cases hby : b = y₀'
            · subst hby; rw [Function.update_self]; exact hcu_cy
            · rw [Function.update_of_ne hby]
              intro heq; apply hc_u_Au
              exact Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset_iff G).mpr hadj, fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hby (Subtype.ext h1)
                  · exact b.2 h2⟩⟩, Finset.mem_attach _ _, heq.symm⟩
          · subst hbu
            dsimp only [f']; rw [Function.update_self, Function.update_of_ne hau]
            by_cases hay : a = y₀'
            · subst hay; rw [Function.update_self]; exact hcu_cy.symm
            · rw [Function.update_of_ne hay]
              intro heq; apply hc_u_Au
              exact Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset_iff G).mpr hadj.symm, fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hay (Subtype.ext h1)
                  · exact a.2 h2⟩⟩, Finset.mem_attach _ _, heq⟩
          · dsimp only [f']; rw [Function.update_of_ne hau, Function.update_of_ne hbu]
            by_cases hay : a = y₀' <;> by_cases hby : b = y₀'
            · exact absurd (congrArg Subtype.val (hay.trans hby.symm)) (G.ne_of_adj hadj)
            · subst hay; rw [Function.update_self, Function.update_of_ne hby]
              intro heq; apply hc_y_Ay
              exact Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset_iff G).mpr hadj, fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hbu (Subtype.ext h1)
                  · exact b.2 h2⟩⟩, Finset.mem_attach _ _, heq.symm⟩
            · subst hby; rw [Function.update_self, Function.update_of_ne hay]
              intro heq; apply hc_y_Ay
              exact Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset_iff G).mpr hadj.symm, fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact hau (Subtype.ext h1)
                  · exact a.2 h2⟩⟩, Finset.mem_attach _ _, heq⟩
            · rw [Function.update_of_ne hay, Function.update_of_ne hby]
              exact f.valid hadj
        have hcy_z1 : c_y ∈ availList G K f' z₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩
          have htu : t ≠ u := fun h => hz₁_nu (h ▸ (mem_neighborFinset_iff G).mp htn).symm
          have hty : t ≠ y₀ := fun h => hz₁_ny₀ (h ▸ (mem_neighborFinset_iff G).mp htn).symm
          dsimp only [f'] at heq
          rw [Function.update_of_ne (fun h => htu (congrArg Subtype.val h)),
            Function.update_of_ne (fun h => hty (congrArg Subtype.val h))] at heq
          exact hc_y_nf1 (Finset.mem_image.mpr
            ⟨⟨t, Finset.mem_sdiff.mpr ⟨htn, ht⟩⟩, Finset.mem_attach _ _, heq⟩)
        have hcu_z2 : c_u ∈ availList G K f' z₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩
          have htu : t ≠ u := fun h => hz₂_nu (h ▸ (mem_neighborFinset_iff G).mp htn).symm
          dsimp only [f'] at heq
          rw [Function.update_of_ne (fun h => htu (congrArg Subtype.val h))] at heq
          by_cases hty : t = y₀
          · have hty' : (⟨t, ht⟩ : {v : V // v ∉ K}) = y₀' := Subtype.ext hty
            rw [hty', Function.update_self] at heq
            exact hcu_cy.symm heq
          · rw [Function.update_of_ne (fun h => hty (congrArg Subtype.val h))] at heq
            have hmem2 : c_u ∈ forb₂ := Finset.mem_image.mpr ⟨⟨t, Finset.mem_sdiff.mpr
              ⟨htn, fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact hty h1
                · exact ht h2⟩⟩, Finset.mem_attach _ _, heq⟩
            apply hc_u_nf2'
            dsimp only [forb₂']
            split_ifs
            · exact Finset.mem_insert_of_mem hmem2
            · exact hmem2
        have hm_avail : ∀ w ∈ M₀, ∀ c : Fin (Δ - 1),
            c ≠ c_u → c ≠ c_y → c ∈ availList G K f' w := by
          intro w hwM₀ c hcu hcy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩
          have hts : t ∈ G.neighborFinset w \ K := Finset.mem_sdiff.mpr ⟨htn, ht⟩
          rw [(he_prop w hwM₀).2.2.2] at hts
          have he_eq : e w = y₀ := by
            have hmem_Y : e w ∈ Y₀ := Finset.mem_image.mpr ⟨w, hwM₀, rfl⟩
            rw [hY_eq, Finset.mem_singleton] at hmem_Y; exact hmem_Y
          rcases Finset.mem_insert.mp hts with rfl | ht2
          · change Function.update (Function.update f y₀' c_y) u' c_u u' = c at heq
            rw [Function.update_self] at heq
            exact hcu heq.symm
          · have hty : t = y₀ := by simpa [he_eq] using ht2
            have hty' : (⟨t, ht⟩ : {v : V // v ∉ K}) = y₀' := Subtype.ext hty
            have htu' : (⟨t, ht⟩ : {v : V // v ∉ K}) ≠ u' :=
              fun h => huy'.symm (hty'.symm.trans h)
            dsimp only [f'] at heq
            rw [Function.update_of_ne htu', hty', Function.update_self] at heq
            exact hcy heq.symm
        refine M.hnot (hall_extend_clique G K hK_cl f' hf' fun S hS => ?_)
        · change S.card ≤ (S.biUnion (availList G K f')).card
          by_cases hS0 : S.card = 0
          · omega
          · by_cases hS_small : S.card ≤ Δ - 3
            · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
              exact hS_small.trans ((card_availList_ge G K f' v₀
                (clique_ext_card_le_two M K hK_cl hK_card (hS hv₀))).trans
                (Finset.card_le_card (Finset.subset_biUnion_of_mem _ hv₀)))
            · have hMS : (M₀ ∩ S).Nonempty := by
                rw [← Finset.card_pos]
                have hMsub : M₀ ⊆ K := Finset.inter_subset_right
                have hc1 := Finset.card_union_add_card_inter M₀ S
                have hc2 := Finset.card_le_card (Finset.union_subset hMsub hS)
                omega
              rcases hMS with ⟨w, hw⟩
              have hwM₀ := (Finset.mem_inter.mp hw).1
              have hwS := (Finset.mem_inter.mp hw).2
              have hsub_u : (Finset.univ.erase c_u).erase c_y ⊆
                  S.biUnion (availList G K f') := fun c hc =>
                Finset.mem_biUnion.mpr ⟨w, hwS, hm_avail w hwM₀ c
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
                  (Finset.mem_erase.mp hc).1⟩
              have hcu_ne_list : c_u ∈ S.biUnion (availList G K f') →
                  ((Finset.univ.erase c_u).erase c_y).card + 1 ≤
                    (S.biUnion (availList G K f')).card := fun hm => by
                have hsub2 : insert c_u ((Finset.univ.erase c_u).erase c_y) ⊆
                    S.biUnion (availList G K f') :=
                  Finset.insert_subset_iff.mpr ⟨hm, hsub_u⟩
                have hc_er : c_u ∉ (Finset.univ.erase c_u).erase c_y := fun h =>
                  (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
                have hcl := Finset.card_le_card hsub2
                rw [Finset.card_insert_of_notMem hc_er] at hcl
                exact hcl
              have hcy_ne_list : c_y ∈ S.biUnion (availList G K f') →
                  ((Finset.univ.erase c_u).erase c_y).card + 1 ≤
                    (S.biUnion (availList G K f')).card := fun hm => by
                have hsub2 : insert c_y ((Finset.univ.erase c_u).erase c_y) ⊆
                    S.biUnion (availList G K f') :=
                  Finset.insert_subset_iff.mpr ⟨hm, hsub_u⟩
                have hc_er : c_y ∉ (Finset.univ.erase c_u).erase c_y := fun h =>
                  (Finset.mem_erase.mp h).1 rfl
                have hcl := Finset.card_le_card hsub2
                rw [Finset.card_insert_of_notMem hc_er] at hcl
                exact hcl
              have hbase_card : ((Finset.univ.erase c_u).erase c_y).card = Δ - 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
                  ⟨hcu_cy.symm, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                have := M.hΔ; omega
              by_cases hS_full : S.card = Δ - 1
              · have hSeq : S = K := Finset.eq_of_subset_of_card_le hS (by omega)
                have hz₁S : z₁ ∈ S := hSeq ▸ hz₁K
                have hz₂S : z₂ ∈ S := hSeq ▸ hz₂K
                have hsub3 : insert c_u (insert c_y ((Finset.univ.erase c_u).erase c_y)) ⊆
                    S.biUnion (availList G K f') := by
                  refine Finset.insert_subset_iff.mpr
                    ⟨Finset.mem_biUnion.mpr ⟨z₂, hz₂S, hcu_z2⟩,
                      Finset.insert_subset_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨z₁, hz₁S, hcy_z1⟩,
                        hsub_u⟩⟩
                have hc1 : c_y ∉ (Finset.univ.erase c_u).erase c_y := fun h =>
                  (Finset.mem_erase.mp h).1 rfl
                have hc2 : c_u ∉ insert c_y ((Finset.univ.erase c_u).erase c_y) := by
                  simp only [Finset.mem_insert, Finset.mem_erase]
                  rintro (h | ⟨_, h2, _⟩)
                  · exact hcu_cy h
                  · exact h2 rfl
                have hcl := Finset.card_le_card hsub3
                rw [Finset.card_insert_of_notMem hc2, Finset.card_insert_of_notMem hc1,
                  hbase_card] at hcl
                have := M.hΔ; omega
              · have hS_card : S.card = Δ - 2 := by
                  have := Finset.card_le_card hS; omega
                by_cases hz₁S : z₁ ∈ S
                · have := hcy_ne_list (Finset.mem_biUnion.mpr ⟨z₁, hz₁S, hcy_z1⟩)
                  omega
                · have hz₂S : z₂ ∈ S := by
                    by_contra hz₂_nS
                    have hsub_er : S ⊆ (K.erase z₁).erase z₂ := fun t ht =>
                      Finset.mem_erase.mpr ⟨fun h => hz₂_nS (h ▸ ht),
                        Finset.mem_erase.mpr ⟨fun h => hz₁S (h ▸ ht), hS ht⟩⟩
                    have hce := Finset.card_le_card hsub_er
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz₂₁, hz₂K⟩),
                      Finset.card_erase_of_mem hz₁K] at hce
                    omega
                  have := hcu_ne_list (Finset.mem_biUnion.mpr ⟨z₂, hz₂S, hcu_z2⟩)
                  omega
    · have hY_ge2 : 2 ≤ Y₀.card := by
        have hY_pos : 0 < Y₀.card := Finset.card_pos.mpr
          (Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega)))
        omega
      rcases hK_diff_ne with ⟨z₁, hz₁_mem⟩
      have hz₁K : z₁ ∈ K := (Finset.mem_sdiff.mp hz₁_mem).1
      have hz₁_nM₀ : z₁ ∉ M₀ := (Finset.mem_sdiff.mp hz₁_mem).2
      have hz₁_nu : ¬ G.Adj u z₁ := fun hadj =>
        hz₁_nM₀ (Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj, hz₁K⟩)
      let S_c : V → Finset V := fun z => if z = u then {u, z₁} else {z}
      let G' := contractGraph G K S_c
      let u' : {v : V // v ∉ K} := ⟨u, hu_not⟩
      have hu'_deg : G'.degree u' ≤ Δ - 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hc_im : (G'.neighborFinset u').card =
            ((G'.neighborFinset u').image Subtype.val).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
        rw [hc_im]
        have hsub : (G'.neighborFinset u').image Subtype.val ⊆
            (G.neighborFinset u \ K) ∪ (G.neighborFinset z₁ \ K) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
          have hadj := (mem_neighborFinset_iff G').mp ht'
          rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
          have ht_ne : t'.1 ≠ u := fun h => hadj.1 (Subtype.ext h.symm)
          have hb_eq : b = t'.1 := by simpa [S_c, ht_ne] using hb
          subst hb_eq
          simp only [S_c, u', ite_true, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, t'.2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, t'.2⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) K
        have hd := (G.degree_le_maxDegree u).trans M.hmax
        rw [← G.card_neighborFinset_eq_degree] at hd
        have hc_z1 := clique_ext_card_le_two M K hK_cl hK_card hz₁K
        omega
      have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall G' fun z => by
        by_cases hzu : z.1 = u
        · rw [show z = u' from Subtype.ext hzu]
          have := M.hΔ; omega
        · let ψ : {t : V // t ∉ K} → V := fun y =>
            if y.1 = u ∧ ¬ G.Adj z.1 u then z₁ else y.1
          refine (contractGraph_degree_le_inj G K S_c z ψ ?_ ?_).trans
            ((G.degree_le_maxDegree z.1).trans M.hmax)
          · intro y hy
            have hadj := (mem_neighborFinset_iff G').mp hy
            rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
            have ha_eq : a = z.1 := by simpa [S_c, hzu] using ha
            subst ha_eq
            by_cases hyu : y.1 = u
            · rw [hyu] at hb
              simp only [S_c, ite_true, Finset.mem_insert, Finset.mem_singleton] at hb
              by_cases hz_adj : G.Adj z.1 u
              · have hψ : ψ y = y.1 := by
                  dsimp only [ψ]
                  split_ifs with h
                  · exact absurd hz_adj h.2
                  · rfl
                rw [hψ]
                exact (mem_neighborFinset_iff G).mpr (hyu ▸ hz_adj)
              · have hψ : ψ y = z₁ := by
                  dsimp only [ψ]
                  split_ifs with h
                  · rfl
                  · exact absurd ⟨hyu, hz_adj⟩ h
                rw [hψ]
                rcases hb with rfl | rfl
                · exact absurd hab hz_adj
                · exact (mem_neighborFinset_iff G).mpr hab
            · have hb_eq : b = y.1 := by simpa [S_c, hyu] using hb
              subst hb_eq
              have hψ : ψ y = y.1 := by
                dsimp only [ψ]
                split_ifs with h
                · exact absurd h.1 hyu
                · rfl
              rw [hψ]
              exact (mem_neighborFinset_iff G).mpr hab
          · intro y₁ _ y₂ _ heq
            dsimp only [ψ] at heq
            split_ifs at heq with h1 h2 h2
            · exact Subtype.ext (h1.1.trans h2.1.symm)
            · exact absurd heq (fun h => y₂.2 (h ▸ hz₁K))
            · exact absurd heq (fun h => y₁.2 (h.symm ▸ hz₁K))
            · exact Subtype.ext heq
      have hfree' : G'.CliqueFree Δ := contractGraph_cliqueFree G K S_c M.hfree fun v hv => by
        have hv_eq : v.1 = u := by by_contra hne; apply hv; simp [S_c, hne]
        rw [show v = u' from Subtype.ext hv_eq]
        have hdu' : (contractGraph G K S_c).degree u' ≤ Δ - 3 := hu'_deg
        have := M.hΔ; omega
      have hY_deg_lt : ∀ y ∈ Y₀, ∀ hy : y ∉ K, G'.degree ⟨y, hy⟩ ≤ Δ - 1 := fun y hy hyK => by
        rcases Finset.mem_image.mp hy with ⟨w, hwM₀, rfl⟩
        have hwK : w ∈ K := (Finset.mem_inter.mp hwM₀).2
        have he_adj : G.Adj w (e w) := (he_prop w hwM₀).2.2.1
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hc_im : (G'.neighborFinset ⟨e w, hyK⟩).card =
            ((G'.neighborFinset ⟨e w, hyK⟩).image Subtype.val).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext h)).symm
        rw [hc_im]
        by_cases hez₁ : G.Adj (e w) z₁
        · have hsub : (G'.neighborFinset ⟨e w, hyK⟩).image Subtype.val ⊆
              insert u (G.neighborFinset (e w) \ K) := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
            have hadj := (mem_neighborFinset_iff G').mp ht'
            by_cases htu : t'.1 = u
            · exact htu ▸ Finset.mem_insert_self _ _
            · rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
              have ha_eq : a = e w := by
                simpa [S_c, (he_prop w hwM₀).2.1] using ha
              have hb_eq : b = t'.1 := by simpa [S_c, htu] using hb
              subst ha_eq; subst hb_eq
              exact Finset.mem_insert_of_mem
                (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, t'.2⟩)
          have hw_ne_z₁ : w ≠ z₁ := fun h => hz₁_nM₀ (h ▸ hwM₀)
          have hsub_K : ({w, z₁} : Finset V) ⊆ G.neighborFinset (e w) ∩ K := by
            intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht2
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr he_adj.symm, hwK⟩
            · have : t = z₁ := by simpa using ht2
              subst this; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hez₁, hz₁K⟩
          have hc2 : ({w, z₁} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hw_ne_z₁
          have hci := Finset.card_le_card hsub_K
          rw [hc2] at hci
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (e w)) K
          have hd := (G.degree_le_maxDegree (e w)).trans M.hmax
          rw [← G.card_neighborFinset_eq_degree] at hd
          have hcl := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
        · have hsub : (G'.neighborFinset ⟨e w, hyK⟩).image Subtype.val ⊆
              G.neighborFinset (e w) \ K := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
            have hadj := (mem_neighborFinset_iff G').mp ht'
            rcases hadj.2 with ⟨a, ha, b, hb, hab⟩
            have ha_eq : a = e w := by simpa [S_c, (he_prop w hwM₀).2.1] using ha
            subst ha_eq
            by_cases htu : t'.1 = u
            · have hb' : b = u ∨ b = z₁ := by simpa [S_c, htu] using hb
              rcases hb' with rfl | rfl
              · exact Finset.mem_sdiff.mpr
                  ⟨(mem_neighborFinset_iff G).mpr (htu.symm ▸ hab), t'.2⟩
              · exact absurd hab hez₁
            · have hb_eq : b = t'.1 := by simpa [S_c, htu] using hb
              subst hb_eq
              exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr hab, t'.2⟩
          have hw_in : w ∈ G.neighborFinset (e w) ∩ K :=
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr he_adj.symm, hwK⟩
          have hpos : 1 ≤ (G.neighborFinset (e w) ∩ K).card := Finset.card_pos.mpr ⟨w, hw_in⟩
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (e w)) K
          have hd := (G.degree_le_maxDegree (e w)).trans M.hmax
          rw [← G.card_neighborFinset_eq_degree] at hd
          have hcl := Finset.card_le_card hsub
          omega
      by_cases hjoin : ∃ y₁ ∈ Y₀, ∃ y₂ ∈ Y₀, ∃ (hy₁ : y₁ ∉ K) (hy₂ : y₂ ∉ K), y₁ ≠ y₂ ∧
          (G'.Adj ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ∨ (addEdge G' ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩).CliqueFree Δ)
      · rcases hjoin with ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁K, hy₂K, hy₁₂, hcaseJ⟩
        have hcol_sep : ∃ f' : {v : V // v ∉ K} → Fin (Δ - 1),
            (∀ a b : {v : V // v ∉ K}, G'.Adj a b → f' a ≠ f' b) ∧
            f' ⟨y₁, hy₁K⟩ ≠ f' ⟨y₂, hy₂K⟩ := by
          rcases hcaseJ with hadj' | hcf'
          · rcases mince_color_contract M K ⟨z₁, hz₁K⟩ S_c hmax' hfree' with ⟨f'⟩
            exact ⟨f', fun a b h => f'.valid h, f'.valid hadj'⟩
          · have hmax_add : (addEdge G' ⟨y₁, hy₁K⟩ ⟨y₂, hy₂K⟩).maxDegree ≤ Δ := by
              refine maxDegree_le_of_forall _ fun x => ?_
              have hle := (addEdge_degree_le G' ⟨y₁, hy₁K⟩ ⟨y₂, hy₂K⟩ x)
              split_ifs at hle with hxy
              · rcases hxy with rfl | rfl
                · have h1 := hY_deg_lt y₁ hy₁Y hy₁K
                  have := M.hΔ; omega
                · have h2 := hY_deg_lt y₂ hy₂Y hy₂K
                  have := M.hΔ; omega
              · exact hle.trans ((G'.degree_le_maxDegree x).trans hmax')
            rcases M.hmin {v : V // v ∉ K} (card_compl_lt_of_nonempty K ⟨z₁, hz₁K⟩)
                (addEdge G' ⟨y₁, hy₁K⟩ ⟨y₂, hy₂K⟩) hmax_add hcf' with ⟨f'⟩
            refine ⟨f', fun a b h => f'.valid (Or.inl h), f'.valid ?_⟩
            exact Or.inr ⟨fun h => hy₁₂ (congrArg Subtype.val h), Or.inl ⟨rfl, rfl⟩⟩
        rcases hcol_sep with ⟨f', hf'_valid, hy12_col⟩
        rcases Finset.mem_image.mp hy₁Y with ⟨w₁, hw₁M₀, hw₁_e⟩
        rcases Finset.mem_image.mp hy₂Y with ⟨w₂, hw₂M₀, hw₂_e⟩
        have hf_G : ∀ u v : {v : V // v ∉ K}, G.Adj u.1 v.1 → f' u ≠ f' v := fun a b hadj => by
          have hmem_S : ∀ z, z ∈ S_c z := fun z => by
            dsimp only [S_c]; split_ifs with h <;> simp [*]
          exact hf'_valid ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
            ⟨fun h => G.ne_of_adj hadj (congrArg Subtype.val h),
              a.1, hmem_S a.1, b.1, hmem_S b.1, hadj⟩
        have hzm : ∀ w ∈ G.neighborFinset z₁, ∀ hw : w ∉ K, f' ⟨w, hw⟩ ≠ f' u' :=
          fun w hwn hw => by
            have hmem_S : ∀ z, z ∈ S_c z := fun z => by
              dsimp only [S_c]; split_ifs with h <;> simp [*]
            have hne : (⟨w, hw⟩ : {v : V // v ∉ K}) ≠ u' := fun h => by
              have hwu : w = u := congrArg Subtype.val h
              exact hz₁_nu (hwu ▸ (mem_neighborFinset_iff G).mp hwn).symm
            exact (hf'_valid u' ⟨w, hw⟩ ⟨hne.symm, z₁, by simp [S_c, u'],
              w, hmem_S w, (mem_neighborFinset_iff G).mp hwn⟩).symm
        refine hall_extend_clique_er M K z₁ (f' u') f' hf_G hzm fun S hS => ?_
        by_cases hS0 : S.card = 0
        · omega
        · have hm_er_card : ∀ w ∈ M₀, Δ - 3 ≤ ((availList G K f' w).erase (f' u')).card :=
            fun w hwM₀ => by
              have huw : u ∈ G.neighborFinset w :=
                (mem_neighborFinset_iff G).mpr
                  ((mem_neighborFinset_iff G).mp (Finset.mem_inter.mp hwM₀).1).symm
              have hnot_u : f' u' ∉ availList G K f' w := fun h =>
                (Finset.mem_filter.mp h).2 u huw hu_not rfl
              rw [Finset.erase_eq_of_notMem hnot_u]
              exact card_availList_ge G K f' w
                (clique_ext_card_le_two M K hK_cl hK_card (Finset.mem_inter.mp hwM₀).2)
          by_cases hS_small : S.card ≤ Δ - 4
          · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
            have hv₀K : v₀ ∈ K := (Finset.mem_erase.mp (hS hv₀)).2
            have hge1 := card_availList_ge G K f' v₀
              (clique_ext_card_le_two M K hK_cl hK_card hv₀K)
            have hge2 : (availList G K f' v₀).card - 1 ≤
                ((availList G K f' v₀).erase (f' u')).card := Finset.pred_card_le_card_erase
            exact hS_small.trans (by
              have hsub_bu := Finset.card_le_card
                (Finset.subset_biUnion_of_mem
                  (fun v => (availList G K f' v).erase (f' u')) hv₀)
              omega)
          · have hMS : (M₀ ∩ S).Nonempty := by
              rw [← Finset.card_pos]
              have hM_sub : M₀ ⊆ K.erase z₁ := fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => hz₁_nM₀ (h ▸ ht), (Finset.mem_inter.mp ht).2⟩
              have hc1 := Finset.card_union_add_card_inter M₀ S
              have hc2 := Finset.card_le_card (Finset.union_subset hM_sub hS)
              rw [Finset.card_erase_of_mem hz₁K] at hc2
              omega
            by_cases hS_full : S.card = Δ - 2
            · have hSeq : S = K.erase z₁ := Finset.eq_of_subset_of_card_le hS (by
                rw [Finset.card_erase_of_mem hz₁K, hK_card]; omega)
              have hw₁S : w₁ ∈ S := hSeq ▸
                Finset.mem_erase.mpr ⟨fun h => hz₁_nM₀ (h ▸ hw₁M₀), (Finset.mem_inter.mp hw₁M₀).2⟩
              have hw₂S : w₂ ∈ S := hSeq ▸
                Finset.mem_erase.mpr ⟨fun h => hz₁_nM₀ (h ▸ hw₂M₀), (Finset.mem_inter.mp hw₂M₀).2⟩
              by_cases h2_eq_u : f' ⟨y₂, hy₂K⟩ = f' u'
              · have huniv_er : Finset.univ.erase (f' u') ⊆
                    (availList G K f' w₂).erase (f' u') := fun c hc => by
                  refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩⟩
                  have hts := Finset.mem_sdiff.mpr ⟨htn, ht⟩
                  rw [(he_prop w₂ hw₂M₀).2.2.2, hw₂_e] at hts
                  rcases Finset.mem_insert.mp hts with rfl | ht2
                  · exact (Finset.mem_erase.mp hc).1 heq.symm
                  · have hty : t = y₂ := by simpa using ht2
                    have hty' : (⟨t, ht⟩ : {v : V // v ∉ K}) = ⟨y₂, hy₂K⟩ := Subtype.ext hty
                    rw [hty', h2_eq_u] at heq
                    exact (Finset.mem_erase.mp hc).1 heq.symm
                have hcl := Finset.card_le_card (huniv_er.trans
                  (Finset.subset_biUnion_of_mem
                    (fun v => (availList G K f' v).erase (f' u')) hw₂S))
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin] at hcl
                omega
              · have h_in1 : f' ⟨y₂, hy₂K⟩ ∈ (availList G K f' w₁).erase (f' u') := by
                  refine Finset.mem_erase.mpr ⟨h2_eq_u,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t htn ht heq => ?_⟩⟩
                  have hts := Finset.mem_sdiff.mpr ⟨htn, ht⟩
                  rw [(he_prop w₁ hw₁M₀).2.2.2, hw₁_e] at hts
                  rcases Finset.mem_insert.mp hts with rfl | ht2
                  · exact h2_eq_u heq.symm
                  · have hty : t = y₁ := by simpa using ht2
                    have hty' : (⟨t, ht⟩ : {v : V // v ∉ K}) = ⟨y₁, hy₁K⟩ := Subtype.ext hty
                    rw [hty'] at heq
                    exact hy12_col heq
                have h_not2 : f' ⟨y₂, hy₂K⟩ ∉ (availList G K f' w₂).erase (f' u') := fun hm => by
                  have hbn := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2 y₂
                    ((mem_neighborFinset_iff G).mpr (hw₂_e ▸ (he_prop w₂ hw₂M₀).2.2.1)) hy₂K
                  exact hbn rfl
                have hsub2 : insert (f' ⟨y₂, hy₂K⟩) ((availList G K f' w₂).erase (f' u')) ⊆
                    S.biUnion (fun v => (availList G K f' v).erase (f' u')) :=
                  Finset.insert_subset_iff.mpr
                    ⟨Finset.mem_biUnion.mpr ⟨w₁, hw₁S, h_in1⟩,
                      Finset.subset_biUnion_of_mem
                        (fun v => (availList G K f' v).erase (f' u')) hw₂S⟩
                have hcl := Finset.card_le_card hsub2
                rw [Finset.card_insert_of_notMem h_not2] at hcl
                have := hm_er_card w₂ hw₂M₀
                omega
            · have hS_card : S.card = Δ - 3 := by
                have hc := Finset.card_le_card hS
                rw [Finset.card_erase_of_mem hz₁K, hK_card] at hc
                omega
              rcases hMS with ⟨w, hw⟩
              have hwM₀ := (Finset.mem_inter.mp hw).1
              have hwS := (Finset.mem_inter.mp hw).2
              exact hS_card ▸ (hm_er_card w hwM₀).trans
                (Finset.card_le_card (Finset.subset_biUnion_of_mem
                  (fun v => (availList G K f' v).erase (f' u')) hwS))
      · push Not at hjoin
        have hpair_cl : ∀ y₁ ∈ Y₀, ∀ y₂ ∈ Y₀, y₁ ≠ y₂ →
            ¬ G.Adj y₁ y₂ ∧ ∃ C : Finset V, G.IsClique C ∧ C.card = Δ - 2 ∧
              C ⊆ (G.neighborFinset y₁ \ K) ∩ (G.neighborFinset y₂ \ K) := by
          intro y₁ hy₁Y y₂ hy₂Y hy₁₂
          rcases Finset.mem_image.mp hy₁Y with ⟨w₁, hw₁M₀, hw₁_e⟩
          rcases Finset.mem_image.mp hy₂Y with ⟨w₂, hw₂M₀, hw₂_e⟩
          have hy₁K : y₁ ∉ K := hw₁_e ▸ (he_prop w₁ hw₁M₀).1
          have hy₂K : y₂ ∉ K := hw₂_e ▸ (he_prop w₂ hw₂M₀).1
          have hspec := hjoin y₁ hy₁Y y₂ hy₂Y hy₁K hy₂K hy₁₂
          have hnadj' : ¬ G'.Adj ⟨y₁, hy₁K⟩ ⟨y₂, hy₂K⟩ := hspec.1
          have hnot_cf : ¬ (addEdge G' ⟨y₁, hy₁K⟩ ⟨y₂, hy₂K⟩).CliqueFree Δ := hspec.2
          have hnadj : ¬ G.Adj y₁ y₂ := fun hadj => by
            apply hnadj'
            have hmem_S : ∀ z, z ∈ S_c z := fun z => by
              dsimp only [S_c]; split_ifs with h <;> simp [*]
            exact ⟨fun h => hy₁₂ (congrArg Subtype.val h), y₁, hmem_S y₁, y₂, hmem_S y₂, hadj⟩
          refine ⟨hnadj, ?_⟩
          rw [SimpleGraph.CliqueFree] at hnot_cf
          push Not at hnot_cf
          rcases hnot_cf with ⟨C_big, hC_big⟩
          let y₁' : {v : V // v ∉ K} := ⟨y₁, hy₁K⟩
          let y₂' : {v : V // v ∉ K} := ⟨y₂, hy₂K⟩
          have hC_no_u : u' ∉ C_big := by
            intro huin
            have hdeg_ge : Δ - 1 ≤ (addEdge G' y₁' y₂').degree u' := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : C_big.erase u' ⊆ (addEdge G' y₁' y₂').neighborFinset u' := fun t ht =>
                (mem_neighborFinset_iff _).mpr
                  (hC_big.1 huin (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem huin, hC_big.2] at hc
              exact hc
            have hu_ne_y : ¬ (u' = y₁' ∨ u' = y₂') := by
              rintro (h | h)
              · exact (he_prop w₁ hw₁M₀).2.1 (hw₁_e ▸ congrArg Subtype.val h.symm)
              · exact (he_prop w₂ hw₂M₀).2.1 (hw₂_e ▸ congrArg Subtype.val h.symm)
            have hadd := addEdge_degree_le G' y₁' y₂' u'
            simp only [hu_ne_y, ↓reduceIte, add_zero] at hadd
            have := hu'_deg
            have := M.hΔ
            omega
          have hlift : ∀ a ∈ C_big, ∀ b ∈ C_big, a ≠ b →
              (a = y₁' ∧ b = y₂') ∨ (a = y₂' ∧ b = y₁') ∨ G.Adj a.1 b.1 := by
            intro a ha b hb hab
            have hadj := hC_big.1 ha hb hab
            rcases hadj with hG' | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · right; right
              have ha_u : a ≠ u' := fun h => hC_no_u (h ▸ ha)
              have hb_u : b ≠ u' := fun h => hC_no_u (h ▸ hb)
              rcases hG'.2 with ⟨x, hx, y, hy, hxy⟩
              have hx' : x = a.1 := by
                simpa [S_c, show a.1 ≠ u from fun h => ha_u (Subtype.ext h)] using hx
              have hy' : y = b.1 := by
                simpa [S_c, show b.1 ≠ u from fun h => hb_u (Subtype.ext h)] using hy
              rw [← hx', ← hy']; exact hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hy1_in : y₁' ∈ C_big := by
            by_contra hy1n
            apply M.hfree (C_big.image Subtype.val)
            rw [SimpleGraph.isNClique_iff]
            refine ⟨fun a ha b hb hab => ?_, ?_⟩
            · rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
              rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
              rcases hlift a' ha' b' hb' (fun h => hab (congrArg Subtype.val h)) with
                ⟨rfl, _⟩ | ⟨_, rfl⟩ | hG
              · exact absurd ha' hy1n
              · exact absurd hb' hy1n
              · exact hG
            · rw [Finset.card_image_of_injective _ Subtype.coe_injective, hC_big.2]
          have hy2_in : y₂' ∈ C_big := by
            by_contra hy2n
            apply M.hfree (C_big.image Subtype.val)
            rw [SimpleGraph.isNClique_iff]
            refine ⟨fun a ha b hb hab => ?_, ?_⟩
            · rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
              rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
              rcases hlift a' ha' b' hb' (fun h => hab (congrArg Subtype.val h)) with
                ⟨_, rfl⟩ | ⟨rfl, _⟩ | hG
              · exact absurd hb' hy2n
              · exact absurd ha' hy2n
              · exact hG
            · rw [Finset.card_image_of_injective _ Subtype.coe_injective, hC_big.2]
          let C_sub := (C_big.erase y₁').erase y₂'
          refine ⟨C_sub.image Subtype.val, ?_, ?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
            rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
            have ha_mem : a' ∈ C_big :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).2
            have hb_mem : b' ∈ C_big :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).2
            have ha_ny1 : a' ≠ y₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).1
            rcases hlift a' ha_mem b' hb_mem (fun h => hab (congrArg Subtype.val h)) with
              ⟨ha1, _⟩ | ⟨ha2, _⟩ | hG
            · exact absurd ha1 ha_ny1
            · exact absurd ha2 (Finset.mem_erase.mp ha').1
            · exact hG
          · rw [Finset.card_image_of_injective _ Subtype.coe_injective,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr
                ⟨fun h => hy₁₂ (congrArg Subtype.val h.symm), hy2_in⟩),
              Finset.card_erase_of_mem hy1_in, hC_big.2]
            have := M.hΔ; omega
          · intro a ha
            rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
            have ha_ny2 : a' ≠ y₂' := (Finset.mem_erase.mp ha').1
            have ha_ny1 : a' ≠ y₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).1
            have ha_mem : a' ∈ C_big :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).2
            have ha_y1 : G.Adj a'.1 y₁ := by
              rcases hlift a' ha_mem y₁' hy1_in ha_ny1 with ⟨ha1, _⟩ | ⟨ha2, _⟩ | hG
              · exact absurd ha1 ha_ny1
              · exact absurd ha2 ha_ny2
              · exact hG
            have ha_y2 : G.Adj a'.1 y₂ := by
              rcases hlift a' ha_mem y₂' hy2_in ha_ny2 with ⟨ha1, _⟩ | ⟨ha2, _⟩ | hG
              · exact absurd ha1 ha_ny1
              · exact absurd ha2 ha_ny2
              · exact hG
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr ha_y1.symm, a'.2⟩,
               Finset.mem_sdiff.mpr ⟨(mem_neighborFinset_iff G).mpr ha_y2.symm, a'.2⟩⟩
        have hY_ext_le2 : ∀ y ∈ Y₀, (G.neighborFinset y ∩ K).card ≤ 2 := fun y hyY => by
          rcases (Finset.one_lt_card.mp (by omega : 1 < Y₀.card)) with ⟨ya, hya, yb, hyb, hyab⟩
          have hy'_ex : ∃ y' ∈ Y₀, y ≠ y' := by
            by_cases hya' : y = ya
            · exact ⟨yb, hyb, fun h => hyab (hya'.symm.trans h)⟩
            · exact ⟨ya, hya, hya'⟩
          rcases hy'_ex with ⟨y', hy'Y, hyy'⟩
          rcases (hpair_cl y hyY y' hy'Y hyy').2 with ⟨C, _, hC_card, hC_sub⟩
          have hsub1 : C ⊆ G.neighborFinset y \ K :=
            fun t ht => (Finset.mem_inter.mp (hC_sub ht)).1
          have hc1 := Finset.card_le_card hsub1
          have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset y) K
          have hd := (G.degree_le_maxDegree y).trans M.hmax
          rw [← G.card_neighborFinset_eq_degree] at hd
          omega
        have hM₀_le_bi : M₀ ⊆ Y₀.biUnion (fun y => G.neighborFinset y ∩ K) := fun w hwM₀ =>
          Finset.mem_biUnion.mpr ⟨e w, Finset.mem_image.mpr ⟨w, hwM₀, rfl⟩,
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (he_prop w hwM₀).2.2.1.symm,
              (Finset.mem_inter.mp hwM₀).2⟩⟩
        have hM₀_ub : M₀.card ≤ Y₀.card * 2 := by
          have hc1 := Finset.card_le_card hM₀_le_bi
          have hc2 := Finset.card_biUnion_le (s := Y₀) (t := fun y => G.neighborFinset y ∩ K)
          have hsum : (∑ y ∈ Y₀, (G.neighborFinset y ∩ K).card) ≤ ∑ _y ∈ Y₀, 2 :=
            Finset.sum_le_sum fun y hy => hY_ext_le2 y hy
          rw [Finset.sum_const, smul_eq_mul] at hsum
          omega
        have hY_ge3 : 3 ≤ Y₀.card := by omega
        obtain ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < Y₀.card)
        have hy₃_ex : (Y₀.erase y₁ |>.erase y₂).Nonempty := by
          rw [← Finset.card_pos]
          have hc1 : Y₀.card - 1 ≤ (Y₀.erase y₁).card := Finset.pred_card_le_card_erase
          have hc2 : (Y₀.erase y₁).card - 1 ≤ ((Y₀.erase y₁).erase y₂).card :=
            Finset.pred_card_le_card_erase
          omega
        rcases hy₃_ex with ⟨y₃, hy₃_mem⟩
        have hy₃₂ : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃_mem).1
        have hy₃₁ : y₃ ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_mem).2).1
        have hy₃Y : y₃ ∈ Y₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃_mem).2).2
        rcases hpair_cl y₁ hy₁Y y₂ hy₂Y hy₁₂ with ⟨hn12, C₁₂, hC12_cl, hC12_card, hC12_sub⟩
        rcases hpair_cl y₁ hy₁Y y₃ hy₃Y hy₃₁.symm with ⟨hn13, C₁₃, hC13_cl, hC13_card, hC13_sub⟩
        rcases hpair_cl y₂ hy₂Y y₃ hy₃Y hy₃₂.symm with ⟨hn23, _⟩
        rcases Finset.mem_image.mp hy₁Y with ⟨w₁, hw₁M₀, hw₁_e⟩
        have hy1_nbrK : (G.neighborFinset y₁ ∩ K).Nonempty := ⟨w₁, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset_iff G).mpr (hw₁_e ▸ (he_prop w₁ hw₁M₀).2.2.1).symm,
            (Finset.mem_inter.mp hw₁M₀).2⟩⟩
        exact common_clique_tri_deg_gt M K hy₁₂ hy₃₁.symm hy₃₂.symm hn12 hn13 hn23
          C₁₂ C₁₃ hC12_cl hC13_cl hC12_card hC13_card hC12_sub hC13_sub hy1_nbrK

lemma lemma_2_1_part2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (K : Finset V) (hK_cl : G.IsClique K)
    (hK_card : K.card = Δ - 1) :
    (K.filter fun v => G.degree v = Δ - 1).card ≤ 4 := by
  classical
  let S₀ := K.filter fun v => G.degree v = Δ - 1
  by_contra hgt
  have hS₀_ge : 5 ≤ S₀.card := by dsimp only [S₀]; omega
  have hex_uniq : ∀ v ∈ S₀, ∃ y, G.neighborFinset v \ K = {y} := fun v hvS₀ => by
    have hvK : v ∈ K := (Finset.mem_filter.mp hvS₀).1
    have hdv : G.degree v = Δ - 1 := (Finset.mem_filter.mp hvS₀).2
    have hK_er : K.erase v ⊆ G.neighborFinset v ∩ K := fun t ht =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
        (hK_cl hvK (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
        (Finset.mem_erase.mp ht).2⟩
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K
    rw [G.card_neighborFinset_eq_degree, hdv] at hs
    have hce := Finset.card_le_card hK_er
    rw [Finset.card_erase_of_mem hvK, hK_card] at hce
    have hcl_sub : G.neighborFinset v ∩ K ⊆ K.erase v := fun t ht =>
      Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v
        ((mem_neighborFinset_iff G).mp (h ▸ (Finset.mem_inter.mp ht).1)),
        (Finset.mem_inter.mp ht).2⟩
    have hce2 := Finset.card_le_card hcl_sub
    rw [Finset.card_erase_of_mem hvK, hK_card] at hce2
    have := M.hΔ
    exact Finset.card_eq_one.mp (by omega)
  let y_fn : V → V := fun v => if hv : v ∈ S₀ then Classical.choose (hex_uniq v hv) else v
  have hy_spec : ∀ v ∈ S₀, G.neighborFinset v \ K = {y_fn v} ∧ y_fn v ∉ K ∧ G.Adj v (y_fn v) :=
    fun v hvS₀ => by
      have hs := Classical.choose_spec (hex_uniq v hvS₀)
      have heq : y_fn v = Classical.choose (hex_uniq v hvS₀) := by
        simp only [y_fn, hvS₀, ↓reduceDIte]
      rw [heq]
      have hmem : Classical.choose (hex_uniq v hvS₀) ∈ G.neighborFinset v \ K := by
        have hsing : Classical.choose (hex_uniq v hvS₀) ∈
            ({Classical.choose (hex_uniq v hvS₀)} : Finset V) := Finset.mem_singleton_self _
        rw [← hs] at hsing
        exact hsing
      exact ⟨hs, (Finset.mem_sdiff.mp hmem).2,
        (mem_neighborFinset_iff G).mp (Finset.mem_sdiff.mp hmem).1⟩
  have hY_ge2 : ∃ v₁ ∈ S₀, ∃ v₂ ∈ S₀, y_fn v₁ ≠ y_fn v₂ := by
    have hpos : 0 < S₀.card := Nat.lt_of_lt_of_le (by decide) hS₀_ge
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    by_contra hsame
    push Not at hsame
    have hsub : S₀ ⊆ G.neighborFinset (y_fn v₀) ∩ K := fun v hv =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
        ((hsame v₀ hv₀ v hv).symm ▸ (hy_spec v hv).2.2).symm,
        (Finset.mem_filter.mp hv).1⟩
    have hle4 := lemma_2_1_part1 M K hK_cl hK_card (y_fn v₀) (hy_spec v₀ hv₀).2.1
    have hc := Finset.card_le_card hsub
    omega
  rcases hY_ge2 with ⟨v₁, hv₁S, v₂, hv₂S, hy₁₂⟩
  have hv₁K : v₁ ∈ K := (Finset.mem_filter.mp hv₁S).1
  have hv₂K : v₂ ∈ K := (Finset.mem_filter.mp hv₂S).1
  let y₁ := y_fn v₁
  let y₂ := y_fn v₂
  have hy₁K : y₁ ∉ K := (hy_spec v₁ hv₁S).2.1
  have hy₂K : y₂ ∉ K := (hy_spec v₂ hv₂S).2.1
  let G' := deleteGraph G K
  let y₁' : {v : V // v ∉ K} := ⟨y₁, hy₁K⟩
  let y₂' : {v : V // v ∉ K} := ⟨y₂, hy₂K⟩
  have hcf_add : ¬ G'.Adj y₁' y₂' → (addEdge G' y₁' y₂').CliqueFree Δ := fun hnadj => by
    by_contra hnot
    rw [SimpleGraph.CliqueFree] at hnot
    push Not at hnot
    rcases hnot with ⟨C_big, hC_big⟩
    have hlift : ∀ a ∈ C_big, ∀ b ∈ C_big, a ≠ b →
        (a = y₁' ∧ b = y₂') ∨ (a = y₂' ∧ b = y₁') ∨ G.Adj a.1 b.1 := fun a ha b hb hab => by
      rcases hC_big.1 ha hb hab with hG' | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inr (Or.inr hG')
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hy1_in : y₁' ∈ C_big := by
      by_contra hy1n
      apply M.hfree (C_big.image Subtype.val)
      rw [SimpleGraph.isNClique_iff]
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        rcases hlift a' ha' b' hb' (fun h => hab (congrArg Subtype.val h)) with
          ⟨rfl, _⟩ | ⟨_, rfl⟩ | hG
        · exact absurd ha' hy1n
        · exact absurd hb' hy1n
        · exact hG
      · rw [Finset.card_image_of_injective _ Subtype.coe_injective, hC_big.2]
    have hy2_in : y₂' ∈ C_big := by
      by_contra hy2n
      apply M.hfree (C_big.image Subtype.val)
      rw [SimpleGraph.isNClique_iff]
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        rcases hlift a' ha' b' hb' (fun h => hab (congrArg Subtype.val h)) with
          ⟨_, rfl⟩ | ⟨rfl, _⟩ | hG
        · exact absurd hb' hy2n
        · exact absurd ha' hy2n
        · exact hG
      · rw [Finset.card_image_of_injective _ Subtype.coe_injective, hC_big.2]
    let C := ((C_big.erase y₁').erase y₂').image Subtype.val
    have hC_cl : G.IsClique C := fun a ha b hb hab => by
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have ha_m := (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).2
      have hb_m := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).2
      rcases hlift a' ha_m b' hb_m (fun h => hab (congrArg Subtype.val h)) with
        ⟨ha1, _⟩ | ⟨ha2, _⟩ | hG
      · exact absurd ha1 (Finset.mem_erase.mp (Finset.mem_erase.mp ha').2).1
      · exact absurd ha2 (Finset.mem_erase.mp ha').1
      · exact hG
    have hC_card : C.card = Δ - 2 := by
      rw [Finset.card_image_of_injective _ Subtype.coe_injective,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨fun h => hy₁₂ (congrArg Subtype.val h.symm), hy2_in⟩),
        Finset.card_erase_of_mem hy1_in, hC_big.2]
      have := M.hΔ; omega
    have hC_y1 : ∀ c ∈ C, G.Adj c y₁ := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
      have hc_ny2 : c' ≠ y₂' := (Finset.mem_erase.mp hc').1
      have hc_ny1 : c' ≠ y₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
      have hc_m := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
      rcases hlift c' hc_m y₁' hy1_in hc_ny1 with ⟨hc1, _⟩ | ⟨hc2, _⟩ | hG
      · exact absurd hc1 hc_ny1
      · exact absurd hc2 hc_ny2
      · exact hG
    have hC_y2 : ∀ c ∈ C, G.Adj c y₂ := fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
      have hc_ny2 : c' ≠ y₂' := (Finset.mem_erase.mp hc').1
      have hc_ny1 : c' ≠ y₁' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
      have hc_m := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
      rcases hlift c' hc_m y₂' hy2_in hc_ny2 with ⟨hc1, _⟩ | ⟨hc2, _⟩ | hG
      · exact absurd hc1 hc_ny1
      · exact absurd hc2 hc_ny2
      · exact hG
    let K' := insert y₁ C
    have hy1_nC : y₁ ∉ C := fun h => G.loopless.irrefl y₁ (hC_y1 y₁ h)
    have hy2_nK' : y₂ ∉ K' := fun h => by
      rcases Finset.mem_insert.mp h with h1 | hC
      · exact hy₁₂ h1.symm
      · exact G.loopless.irrefl y₂ (hC_y2 y₂ hC)
    have hK'_cl : G.IsClique K' := fun a ha b hb hab => by
      rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact absurd rfl hab
      · exact (hC_y1 b hbC).symm
      · exact hC_y1 a haC
      · exact hC_cl haC hbC hab
    have hK'_card : K'.card = Δ - 1 := by
      rw [Finset.card_insert_of_notMem hy1_nC, hC_card]
      have := M.hΔ; omega
    have hsub_y2 : C ⊆ G.neighborFinset y₂ ∩ K' := fun c hc =>
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr (hC_y2 c hc).symm,
        Finset.mem_insert_of_mem hc⟩
    have hle4 := lemma_2_1_part1 M K' hK'_cl hK'_card y₂ hy2_nK'
    have hc := Finset.card_le_card hsub_y2
    have := M.hΔ; omega
  have hdeg_lt : ∀ (yi : V) (hyi : yi ∉ K) (vi : V), vi ∈ K → G.Adj vi yi →
      G'.degree ⟨yi, hyi⟩ ≤ Δ - 1 := fun yi hyi vi hviK hadj => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G'.neighborFinset ⟨yi, hyi⟩).image Subtype.val ⊆ G.neighborFinset yi \ K := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨t', ht', rfl⟩
      exact Finset.mem_sdiff.mpr
        ⟨(mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G').mp ht'), t'.2⟩
    have hvi_in : vi ∈ G.neighborFinset yi ∩ K :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr hadj.symm, hviK⟩
    have hpos : 1 ≤ (G.neighborFinset yi ∩ K).card := Finset.card_pos.mpr ⟨vi, hvi_in⟩
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset yi) K
    have hd := (G.degree_le_maxDegree yi).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd
    rw [← Finset.card_image_of_injective _ Subtype.coe_injective]
    exact (Finset.card_le_card hsub).trans (by omega)
  have hcol_ex : ∃ f : {v : V // v ∉ K} → Fin (Δ - 1),
      (∀ (a b : {v : V // v ∉ K}), G.Adj a.1 b.1 → f a ≠ f b) ∧ f y₁' ≠ f y₂' := by
    by_cases hadj' : G'.Adj y₁' y₂'
    · rcases mince_color_delete M K ⟨v₁, hv₁K⟩ with ⟨f⟩
      exact ⟨f, fun a b h => f.valid h, f.valid hadj'⟩
    · have hmax_add : (addEdge G' y₁' y₂').maxDegree ≤ Δ := by
        refine maxDegree_le_of_forall _ fun x => ?_
        have hle := addEdge_degree_le G' y₁' y₂' x
        split_ifs at hle with hxy
        · rcases hxy with rfl | rfl
          · have := hdeg_lt y₁ hy₁K v₁ hv₁K (hy_spec v₁ hv₁S).2.2
            change G'.degree y₁' ≤ Δ - 1 at this
            have := M.hΔ; omega
          · have := hdeg_lt y₂ hy₂K v₂ hv₂K (hy_spec v₂ hv₂S).2.2
            change G'.degree y₂' ≤ Δ - 1 at this
            have := M.hΔ; omega
        · exact hle.trans ((G'.degree_le_maxDegree x).trans
            ((deleteGraph_maxDegree_le G K).trans M.hmax))
      rcases mince_color_addEdge_delete M K ⟨v₁, hv₁K⟩ y₁' y₂' hmax_add (hcf_add hadj') with ⟨f⟩
      refine ⟨f, fun a b h => f.valid (Or.inl h), f.valid ?_⟩
      exact Or.inr ⟨fun h => hy₁₂ (congrArg Subtype.val h), Or.inl ⟨rfl, rfl⟩⟩
  rcases hcol_ex with ⟨f, hf_valid, hy12_col⟩
  refine M.hnot (hall_extend_clique G K hK_cl f hf_valid fun S hS => ?_)
  · change S.card ≤ (S.biUnion (availList G K f)).card
    by_cases hS0 : S.card = 0
    · omega
    · by_cases hS_small : S.card ≤ Δ - 3
      · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
        exact hS_small.trans ((card_availList_ge G K f v₀
          (clique_ext_card_le_two M K hK_cl hK_card (hS hv₀))).trans
          (Finset.card_le_card (Finset.subset_biUnion_of_mem _ hv₀)))
      · have hvi_avail : ∀ (vi : V) (hvi : vi ∈ S₀),
            Finset.univ.erase (f ⟨y_fn vi, (hy_spec vi hvi).2.1⟩) ⊆ availList G K f vi :=
          fun vi hvi c hc => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hwn hw heq => ?_⟩
            have hws : w ∈ G.neighborFinset vi \ K := Finset.mem_sdiff.mpr ⟨hwn, hw⟩
            rw [(hy_spec vi hvi).1] at hws
            have hwe : w = y_fn vi := by simpa using hws
            have hwe' : (⟨w, hw⟩ : {t : V // t ∉ K}) = ⟨y_fn vi, (hy_spec vi hvi).2.1⟩ :=
              Subtype.ext hwe
            rw [hwe'] at heq
            exact (Finset.mem_erase.mp hc).1 heq.symm
        by_cases hS_full : S.card = Δ - 1
        · have hSeq : S = K := Finset.eq_of_subset_of_card_le hS (by omega)
          have hv1S : v₁ ∈ S := hSeq ▸ hv₁K
          have hv2S : v₂ ∈ S := hSeq ▸ hv₂K
          have hsub_u : Finset.univ ⊆ S.biUnion (availList G K f) := fun c _ => by
            by_cases hc1 : c = f y₁'
            · exact Finset.mem_biUnion.mpr ⟨v₂, hv2S, hvi_avail v₂ hv₂S
                (Finset.mem_erase.mpr ⟨fun h => hy12_col (hc1.symm.trans h), Finset.mem_univ _⟩)⟩
            · exact Finset.mem_biUnion.mpr ⟨v₁, hv1S, hvi_avail v₁ hv₁S
                (Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ _⟩)⟩
          have hcl := Finset.card_le_card hsub_u
          rw [Finset.card_univ, Fintype.card_fin] at hcl
          omega
        · have hS_card : S.card = Δ - 2 := by
            have := Finset.card_le_card hS; omega
          have hv12_in : v₁ ∈ S ∨ v₂ ∈ S := by
            by_contra hnone
            push Not at hnone
            have hsub_er : S ⊆ (K.erase v₁).erase v₂ := fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => hnone.2 (h ▸ ht),
                Finset.mem_erase.mpr ⟨fun h => hnone.1 (h ▸ ht), hS ht⟩⟩
            have hce := Finset.card_le_card hsub_er
            have hv12_ne : v₁ ≠ v₂ := fun h => hy₁₂ (congrArg y_fn h)
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12_ne.symm, hv₂K⟩),
              Finset.card_erase_of_mem hv₁K] at hce
            omega
          rcases hv12_in with hv1S | hv2S
          · have hcl := Finset.card_le_card ((hvi_avail v₁ hv₁S).trans
              (Finset.subset_biUnion_of_mem (availList G K f) hv1S))
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hcl
            omega
          · have hcl := Finset.card_le_card ((hvi_avail v₂ hv₂S).trans
              (Finset.subset_biUnion_of_mem (availList G K f) hv2S))
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at hcl
            omega

lemma sum_inter_comm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) :
    ∑ s ∈ S, (G.neighborFinset s ∩ T).card = ∑ t ∈ T, (G.neighborFinset t ∩ S).card := by
  have h1 : ∀ s ∈ S, (G.neighborFinset s ∩ T).card =
      ∑ t ∈ T, if G.Adj s t then 1 else 0 := fun s _ => by
    rw [Finset.inter_comm, ← Finset.card_filter]
    congr 1
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  have h2 : ∀ t ∈ T, (G.neighborFinset t ∩ S).card =
      ∑ s ∈ S, if G.Adj s t then 1 else 0 := fun t _ => by
    rw [Finset.inter_comm, ← Finset.card_filter]
    congr 1
    ext s
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ => G.adj_comm _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

lemma nonclique_has_two_pair_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V)
    (hno3 : ¬ ∃ x₁ y₁ x₂ y₂ x₃ y₃ : V,
      x₁ ∈ H ∧ y₁ ∈ H ∧ x₂ ∈ H ∧ y₂ ∈ H ∧ x₃ ∈ H ∧ y₃ ∈ H ∧
      x₁ ≠ y₁ ∧ x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ y₃ ∧
      y₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ y₁ ≠ x₃ ∧ y₁ ≠ y₃ ∧
      x₂ ≠ y₂ ∧ x₂ ≠ x₃ ∧ x₂ ≠ y₃ ∧ y₂ ≠ x₃ ∧ y₂ ≠ y₃ ∧ x₃ ≠ y₃ ∧
      ¬ G.Adj x₁ y₁ ∧ ¬ G.Adj x₂ y₂ ∧ ¬ G.Adj x₃ y₃) :
    ∃ K ⊆ H, G.IsClique (K : Set V) ∧ H.card - 4 ≤ K.card := by
  classical
  by_cases h1 : ∃ x₁ ∈ H, ∃ y₁ ∈ H, x₁ ≠ y₁ ∧ ¬ G.Adj x₁ y₁
  · rcases h1 with ⟨x₁, hx₁H, y₁, hy₁H, h1ne, h1na⟩
    let H₁ := (H.erase x₁).erase y₁
    by_cases h2 : ∃ x₂ ∈ H₁, ∃ y₂ ∈ H₁, x₂ ≠ y₂ ∧ ¬ G.Adj x₂ y₂
    · rcases h2 with ⟨x₂, hx₂, y₂, hy₂, h2ne, h2na⟩
      let H₂ := (H₁.erase x₂).erase y₂
      have hH₂_cl : G.IsClique (H₂ : Set V) := by
        intro x₃ hx₃ y₃ hy₃ h3ne
        by_contra h3na
        apply hno3
        have hx₂H : x₂ ∈ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂).2).2
        have hy₂H : y₂ ∈ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂).2).2
        have hx₃₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
        have hy₃₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).2
        refine ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx₁H, hy₁H, hx₂H, hy₂H,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃₁).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃₁).2).2,
          h1ne, (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂).2).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂).2).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃₁).2).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃₁).2).1.symm,
          (Finset.mem_erase.mp hx₂).1.symm, (Finset.mem_erase.mp hy₂).1.symm,
          (Finset.mem_erase.mp hx₃₁).1.symm, (Finset.mem_erase.mp hy₃₁).1.symm,
          h2ne, (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1.symm,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).1.symm,
          (Finset.mem_erase.mp hx₃).1.symm, (Finset.mem_erase.mp hy₃).1.symm,
          h3ne, h1na, h2na, h3na⟩
      have hsub : H₂ ⊆ H := (Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      have hc : H.card - 4 ≤ H₂.card := by
        have hc1 : H.card - 1 ≤ (H.erase x₁).card := Finset.pred_card_le_card_erase
        have hc2 : (H.erase x₁).card - 1 ≤ H₁.card := Finset.pred_card_le_card_erase
        have hc3 : H₁.card - 1 ≤ (H₁.erase x₂).card := Finset.pred_card_le_card_erase
        have hc4 : (H₁.erase x₂).card - 1 ≤ H₂.card := Finset.pred_card_le_card_erase
        omega
      exact ⟨H₂, hsub, hH₂_cl, hc⟩
    · push Not at h2
      have hH₁_cl : G.IsClique (H₁ : Set V) := fun x hx y hy hxy => by
        by_contra hna; exact absurd (h2 x hx y hy hxy) (by simp [hna])
      have hsub : H₁ ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hc : H.card - 4 ≤ H₁.card := by
        have hc1 : H.card - 1 ≤ (H.erase x₁).card := Finset.pred_card_le_card_erase
        have hc2 : (H.erase x₁).card - 1 ≤ H₁.card := Finset.pred_card_le_card_erase
        omega
      exact ⟨H₁, hsub, hH₁_cl, hc⟩
  · push Not at h1
    exact ⟨H, Subset.rfl, fun x hx y hy hxy => by
      by_contra hna; exact absurd (h1 x hx y hy hxy) (by simp [hna]), by omega⟩

lemma color_double_nonadj_elim {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (H : Finset V) {c : ℕ} (_hc6 : 6 ≤ c) (hc : 10 * c ≤ Δ)
    (hH_card : H.card ≤ Δ + c) (hdeg : ∀ v ∈ H, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ H).card)
    (a b x y v w : V) (haH : a ∈ H) (hbH : b ∈ H) (hxH : x ∈ H) (hyH : y ∈ H)
    (hvH : v ∈ H) (hwH : w ∈ H) (hab : a ≠ b)
    (hdisj4 : x ≠ y ∧ x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w ∧ v ≠ w)
    (hnxy : ¬ G.Adj x y) (hnvw : ¬ G.Adj v w)
    (hnbra : x ∈ G.neighborFinset a ∧ y ∈ G.neighborFinset a ∧
      v ∈ G.neighborFinset a ∧ w ∈ G.neighborFinset a)
    (hnbrb : x ∈ G.neighborFinset b ∧ y ∈ G.neighborFinset b ∧
      v ∈ G.neighborFinset b ∧ w ∈ G.neighborFinset b) : False := by
  classical
  rcases mince_color_delete M H ⟨a, haH⟩ with ⟨f⟩
  have hav_ge : ∀ z ∈ H, (4 * Δ) / 5 - 2 ≤ (availList G H f z).card := fun z hzH => by
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset z) H
    have hd := (G.degree_le_maxDegree z).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd
    have hdz := hdeg z hzH
    have hge := card_availList_ge G H f z (d := Δ - (4 * Δ) / 5) (by omega)
    omega
  have hc1_ex : (availList G H f x ∩ availList G H f y).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter (availList G H f x) (availList G H f y)
    have h2 : (availList G H f x ∪ availList G H f y).card ≤ Δ - 1 := by
      simpa using Finset.card_le_univ (availList G H f x ∪ availList G H f y)
    have hgx := hav_ge x hxH
    have hgy := hav_ge y hyH
    have := M.hΔ; omega
  rcases hc1_ex with ⟨c₁, hc1⟩
  have hc2_ex : ((availList G H f v ∩ availList G H f w).erase c₁).Nonempty := by
    rw [← Finset.card_pos]
    have hc_er : (availList G H f v ∩ availList G H f w).card - 1 ≤
        ((availList G H f v ∩ availList G H f w).erase c₁).card := Finset.pred_card_le_card_erase
    have h1 := Finset.card_union_add_card_inter (availList G H f v) (availList G H f w)
    have h2 : (availList G H f v ∪ availList G H f w).card ≤ Δ - 1 := by
      simpa using Finset.card_le_univ (availList G H f v ∪ availList G H f w)
    have hgv := hav_ge v hvH
    have hgw := hav_ge w hwH
    have := M.hΔ; omega
  rcases hc2_ex with ⟨c₂, hc2⟩
  have hc12 : c₁ ≠ c₂ := (Finset.mem_erase.mp hc2).1.symm
  have hc1_x : c₁ ∈ availList G H f x := (Finset.mem_inter.mp hc1).1
  have hc1_y : c₁ ∈ availList G H f y := (Finset.mem_inter.mp hc1).2
  have hc2_v : c₂ ∈ availList G H f v := (Finset.mem_inter.mp (Finset.mem_erase.mp hc2).2).1
  have hc2_w : c₂ ∈ availList G H f w := (Finset.mem_inter.mp (Finset.mem_erase.mp hc2).2).2
  let X4 : Finset V := {x, y, v, w}
  let S₀ : Finset V := (Finset.univ \ H) ∪ X4
  let col₀ : V → Fin (Δ - 1) := fun z =>
    if z = x ∨ z = y then c₁
    else if z = v ∨ z = w then c₂
    else if hz : z ∈ H then c₁
    else f ⟨z, hz⟩
  have hprop₀ : ProperOn G S₀ col₀ := by
    intro p hp q hq hadj
    rcases Finset.mem_union.mp hp with hp_out | hpX <;>
      rcases Finset.mem_union.mp hq with hq_out | hqX
    · have hpH : p ∉ H := (Finset.mem_sdiff.mp hp_out).2
      have hqH : q ∉ H := (Finset.mem_sdiff.mp hq_out).2
      have hpnX : ¬ (p = x ∨ p = y) ∧ ¬ (p = v ∨ p = w) := by
        constructor <;> rintro (rfl | rfl) <;> contradiction
      have hqnX : ¬ (q = x ∨ q = y) ∧ ¬ (q = v ∨ q = w) := by
        constructor <;> rintro (rfl | rfl) <;> contradiction
      dsimp only [col₀]
      simp only [hpnX.1, hpnX.2, hqnX.1, hqnX.2, hpH, hqH, ↓reduceIte, ↓reduceDIte]
      exact f.valid hadj
    · have hpH : p ∉ H := (Finset.mem_sdiff.mp hp_out).2
      have hpnX : ¬ (p = x ∨ p = y) ∧ ¬ (p = v ∨ p = w) := by
        constructor <;> rintro (rfl | rfl) <;> contradiction
      dsimp only [col₀]
      simp only [hpnX.1, hpnX.2, hpH, ↓reduceIte, ↓reduceDIte]
      simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hqX
      rcases hqX with hqx | hqy | hqv | hqw
      · rw [hqx]; simp only [true_or, ↓reduceIte]
        exact (Finset.mem_filter.mp hc1_x).2 p
          ((mem_neighborFinset_iff G).mpr (hqx ▸ hadj).symm) hpH
      · rw [hqy]; simp only [or_true, ↓reduceIte]
        exact (Finset.mem_filter.mp hc1_y).2 p
          ((mem_neighborFinset_iff G).mpr (hqy ▸ hadj).symm) hpH
      · have hvn : ¬ (v = x ∨ v = y) := by
          rintro (h | h); exact hdisj4.2.1 h.symm; exact hdisj4.2.2.2.1 h.symm
        rw [hqv]; simp only [hvn, true_or, ↓reduceIte]
        exact (Finset.mem_filter.mp hc2_v).2 p
          ((mem_neighborFinset_iff G).mpr (hqv ▸ hadj).symm) hpH
      · have hwn : ¬ (w = x ∨ w = y) := by
          rintro (h | h); exact hdisj4.2.2.1 h.symm; exact hdisj4.2.2.2.2.1 h.symm
        rw [hqw]; simp only [hwn, or_true, ↓reduceIte]
        exact (Finset.mem_filter.mp hc2_w).2 p
          ((mem_neighborFinset_iff G).mpr (hqw ▸ hadj).symm) hpH
    · have hqH : q ∉ H := (Finset.mem_sdiff.mp hq_out).2
      have hqnX : ¬ (q = x ∨ q = y) ∧ ¬ (q = v ∨ q = w) := by
        constructor <;> rintro (rfl | rfl) <;> contradiction
      dsimp only [col₀]
      simp only [hqnX.1, hqnX.2, hqH, ↓reduceIte, ↓reduceDIte]
      simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hpX
      rcases hpX with hpx | hpy | hpv | hpw
      · rw [hpx]; simp only [true_or, ↓reduceIte]
        exact ((Finset.mem_filter.mp hc1_x).2 q
          ((mem_neighborFinset_iff G).mpr (hpx ▸ hadj)) hqH).symm
      · rw [hpy]; simp only [or_true, ↓reduceIte]
        exact ((Finset.mem_filter.mp hc1_y).2 q
          ((mem_neighborFinset_iff G).mpr (hpy ▸ hadj)) hqH).symm
      · have hvn : ¬ (v = x ∨ v = y) := by
          rintro (h | h); exact hdisj4.2.1 h.symm; exact hdisj4.2.2.2.1 h.symm
        rw [hpv]; simp only [hvn, true_or, ↓reduceIte]
        exact ((Finset.mem_filter.mp hc2_v).2 q
          ((mem_neighborFinset_iff G).mpr (hpv ▸ hadj)) hqH).symm
      · have hwn : ¬ (w = x ∨ w = y) := by
          rintro (h | h); exact hdisj4.2.2.1 h.symm; exact hdisj4.2.2.2.2.1 h.symm
        rw [hpw]; simp only [hwn, or_true, ↓reduceIte]
        exact ((Finset.mem_filter.mp hc2_w).2 q
          ((mem_neighborFinset_iff G).mpr (hpw ▸ hadj)) hqH).symm
    · simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hpX hqX
      dsimp only [col₀]
      rcases hpX with rfl | rfl | rfl | rfl <;> rcases hqX with rfl | rfl | rfl | rfl
      · exact absurd rfl (G.ne_of_adj hadj)
      · exact absurd hadj hnxy
      · simp [hdisj4.2.1.symm, hdisj4.2.2.2.1.symm, hc12]
      · simp [hdisj4.2.2.1.symm, hdisj4.2.2.2.2.1.symm, hc12]
      · exact absurd hadj.symm hnxy
      · exact absurd rfl (G.ne_of_adj hadj)
      · simp [hdisj4.2.1.symm, hdisj4.2.2.2.1.symm, hc12]
      · simp [hdisj4.2.2.1.symm, hdisj4.2.2.2.2.1.symm, hc12]
      · simp [hdisj4.2.1.symm, hdisj4.2.2.2.1.symm, hc12.symm]
      · simp [hdisj4.2.1.symm, hdisj4.2.2.2.1.symm, hc12.symm]
      · exact absurd rfl (G.ne_of_adj hadj)
      · exact absurd hadj hnvw
      · simp [hdisj4.2.2.1.symm, hdisj4.2.2.2.2.1.symm, hc12.symm]
      · simp [hdisj4.2.2.1.symm, hdisj4.2.2.2.2.1.symm, hc12.symm]
      · exact absurd hadj.symm hnvw
      · exact absurd rfl (G.ne_of_adj hadj)
  have ha_not_X4 : a ∉ X4 := by
    simp only [X4, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbra.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbra.2.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbra.2.2.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbra.2.2.2)
  have hb_not_X4 : b ∉ X4 := by
    simp only [X4, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbrb.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbrb.2.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbrb.2.2.1)
    · exact G.loopless.irrefl _ ((mem_neighborFinset_iff G).mp hnbrb.2.2.2)
  let S : Finset V := insert a (insert b
    (((G.neighborFinset a ∩ H) ∩ (G.neighborFinset b ∩ H)) \ X4))
  have hS_sub_H : S ⊆ H := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact haH
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hbH
      · exact (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz2).1).1).2
  have hS_disj_X4 : Disjoint S X4 := by
    refine Finset.disjoint_left.mpr fun z hzS hzX => ?_
    rcases Finset.mem_insert.mp hzS with rfl | hz1
    · exact ha_not_X4 hzX
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hb_not_X4 hzX
      · exact (Finset.mem_sdiff.mp hz2).2 hzX
  have hS_card_ge : (2 * Δ) / 5 ≤ S.card := by
    let I := (G.neighborFinset a ∩ H) ∩ (G.neighborFinset b ∩ H)
    have hI_card : (3 * Δ) / 5 - c - 4 ≤ I.card := by
      have h1 := Finset.card_union_add_card_inter (G.neighborFinset a ∩ H) (G.neighborFinset b ∩ H)
      have h2 : ((G.neighborFinset a ∩ H) ∪ (G.neighborFinset b ∩ H)).card ≤ H.card :=
        Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hda := hdeg a haH
      have hdb := hdeg b hbH
      dsimp only [I]
      have := M.hΔ; omega
    have hIs_card : I.card - 4 ≤ (I \ X4).card := by
      have hs1 := Finset.card_sdiff_add_card_inter I X4
      have hs2 : (I ∩ X4).card ≤ X4.card := Finset.card_le_card Finset.inter_subset_right
      have hx4_le : X4.card ≤ 4 := by
        dsimp only [X4]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
      omega
    have ha_nI : a ∉ I \ X4 := fun h =>
      G.loopless.irrefl a ((mem_neighborFinset_iff G).mp
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1).1)
    have hb_nI : b ∉ I \ X4 := fun h =>
      G.loopless.irrefl b ((mem_neighborFinset_iff G).mp
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).1)
    have hS_eq : S.card = (I \ X4).card + 2 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hb_nI]
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact hab h1
      · exact ha_nI h2
    have := M.hΔ; omega
  let T : Finset V := (H \ S).filter fun u => 2 ≤ (G.neighborFinset u ∩ S).card
  let U : Finset V := (H \ S) \ T
  have hST_card : (3 * Δ) / 5 ≤ (S ∪ T).card := by
    have hdisj_ST : Disjoint S T := Finset.disjoint_right.mpr fun z hz =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
    rw [Finset.card_union_of_disjoint hdisj_ST]
    by_contra hlt
    have hST_lt : S.card + T.card < (3 * Δ) / 5 := by omega
    have hS_le : S.card ≤ (3 * Δ) / 5 := by omega
    have hcomm := sum_inter_comm G S (H \ S)
    have hLHS : S.card * ((4 * Δ) / 5 + 1) ≤
        (∑ s ∈ S, (G.neighborFinset s ∩ (H \ S)).card) + S.card * S.card := by
      calc
        S.card * ((4 * Δ) / 5 + 1) = ∑ _s ∈ S, ((4 * Δ) / 5 + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ S, ((G.neighborFinset s ∩ (H \ S)).card + S.card) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_H := hdeg s (hS_sub_H hs)
          have hsub_u : G.neighborFinset s ∩ H ⊆
              (G.neighborFinset s ∩ (H \ S)) ∪ (S.erase s) := fun t ht => by
            by_cases htS : t ∈ S
            · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, htS⟩)
              exact fun h => G.loopless.irrefl s
                ((mem_neighborFinset_iff G).mp (h ▸ (Finset.mem_inter.mp ht).1))
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp ht).1,
                  Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ht).2, htS⟩⟩)
          have hcu := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hs⟩
          rw [Finset.card_erase_of_mem hs] at hcu
          omega
        _ = (∑ s ∈ S, (G.neighborFinset s ∩ (H \ S)).card) + S.card * S.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hT_sub : T ⊆ H \ S := Finset.filter_subset _ _
    have hHS_eq : H \ S = T ∪ U := by
      ext z; simp only [T, U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hTU_disj : Disjoint T U := disjoint_sdiff_self_right
    have hRHS : ∑ t ∈ H \ S, (G.neighborFinset t ∩ S).card ≤ T.card * S.card + U.card := by
      rw [hHS_eq, Finset.sum_union hTU_disj]
      have h1 : ∑ t ∈ T, (G.neighborFinset t ∩ S).card ≤ T.card * S.card := by
        calc
          ∑ t ∈ T, (G.neighborFinset t ∩ S).card ≤ ∑ _t ∈ T, S.card :=
            Finset.sum_le_sum fun t _ => Finset.card_le_card Finset.inter_subset_right
          _ = T.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      have h2 : ∑ u ∈ U, (G.neighborFinset u ∩ S).card ≤ U.card := by
        calc
          ∑ u ∈ U, (G.neighborFinset u ∩ S).card ≤ ∑ _u ∈ U, 1 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hunT : u ∉ T := (Finset.mem_sdiff.mp hu).2
            have huHS : u ∈ H \ S := (Finset.mem_sdiff.mp hu).1
            simp only [T, Finset.mem_filter, not_and, not_le] at hunT
            have hlt1 := hunT huHS
            omega
          _ = U.card := by simp
      omega
    have hU_le : U.card + S.card + T.card ≤ H.card := by
      have hTU_card : (H \ S).card = T.card + U.card := by
        rw [hHS_eq, Finset.card_union_of_disjoint hTU_disj]
      have hs := Finset.card_sdiff_add_card_inter H S
      have hinter : H ∩ S = S := Finset.inter_eq_right.mpr hS_sub_H
      rw [hinter] at hs
      omega
    have hgap : S.card * ((4 * Δ) / 5 + 1) ≤
        T.card * S.card + S.card * S.card + (Δ + c) := by omega
    have hΔ := M.hΔ
    have h5gap : Δ + 5 * (S.card + T.card) ≤ 5 * ((4 * Δ) / 5 + 1) := by omega
    have h5s : 2 * Δ ≤ 5 * S.card + 4 := by omega
    have hcontra : S.card * Δ ≤ 5 * (Δ + c) := by nlinarith
    nlinarith
  have hS₀_inter_H : S₀ ∩ H = X4 := by
    ext z
    simp only [S₀, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨(h | h), hzH⟩
      · exact absurd hzH h.2
      · exact h
    · intro h
      have hzH : z ∈ H := by
        simp only [X4, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl <;> assumption
      exact ⟨Or.inr h, hzH⟩
  let R₁ := (S \ X4) ∪ (T \ X4)
  let U₁ := U \ X4
  have hR₁_disj_U₁ : Disjoint R₁ U₁ := by
    refine Finset.disjoint_left.mpr fun z hz hu => ?_
    have huU := (Finset.mem_sdiff.mp hu).1
    rcases Finset.mem_union.mp hz with hzS | hzT
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huU).1).2 (Finset.mem_sdiff.mp hzS).1
    · exact (Finset.mem_sdiff.mp huU).2 (Finset.mem_sdiff.mp hzT).1
  have hR₁_disj_S₀ : Disjoint R₁ S₀ := by
    refine Finset.disjoint_left.mpr fun z hz hs0 => ?_
    have hzH : z ∈ H := by
      rcases Finset.mem_union.mp hz with hzS | hzT
      · exact hS_sub_H (Finset.mem_sdiff.mp hzS).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzT).1).1).1
    have hznX : z ∉ X4 := by
      rcases Finset.mem_union.mp hz with hzS | hzT
      · exact (Finset.mem_sdiff.mp hzS).2
      · exact (Finset.mem_sdiff.mp hzT).2
    rcases Finset.mem_union.mp hs0 with hs_out | hsX
    · exact (Finset.mem_sdiff.mp hs_out).2 hzH
    · exact hznX hsX
  have hU₁_nbrs : ∀ u ∈ U₁, 2 ≤ (G.neighborFinset u ∩ R₁).card := by
    intro u hu
    have huU := (Finset.mem_sdiff.mp hu).1
    have huH : u ∈ H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huU).1).1
    have hdu := hdeg u huH
    have h1 := Finset.card_union_add_card_inter (G.neighborFinset u ∩ H) (S ∪ T)
    have h2 : ((G.neighborFinset u ∩ H) ∪ (S ∪ T)).card ≤ H.card := by
      refine Finset.card_le_card (Finset.union_subset Finset.inter_subset_right ?_)
      exact Finset.union_subset hS_sub_H ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    have hsub_R₁ : ((G.neighborFinset u ∩ H) ∩ (S ∪ T)) \ X4 ⊆ G.neighborFinset u ∩ R₁ := by
      intro z hz
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hznX := (Finset.mem_sdiff.mp hz).2
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz1).1).1, ?_⟩
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hz1).2 with hzS | hzT
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzS, hznX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzT, hznX⟩)
    have hs_card : ((G.neighborFinset u ∩ H) ∩ (S ∪ T)).card - 4 ≤
        (((G.neighborFinset u ∩ H) ∩ (S ∪ T)) \ X4).card := by
      have hs1 := Finset.card_sdiff_add_card_inter ((G.neighborFinset u ∩ H) ∩ (S ∪ T)) X4
      have hs2 : (((G.neighborFinset u ∩ H) ∩ (S ∪ T)) ∩ X4).card ≤ X4.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hx4_le : X4.card ≤ 4 := by
        dsimp only [X4]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))))
      omega
    have hcr := Finset.card_le_card hsub_R₁
    have := M.hΔ; omega
  rcases greedy_color_avoiding_two G M.hmax S₀ U₁ R₁ hR₁_disj_U₁ hR₁_disj_S₀ hU₁_nbrs
    col₀ hprop₀ with ⟨col₁, hprop₁, heq₁⟩
  let S₁ := S₀ ∪ U₁
  let R₂ := S
  let U₂ := T \ X4
  have hR₂_disj_U₂ : Disjoint R₂ U₂ := Finset.disjoint_right.mpr fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1).2
  have hR₂_disj_S₁ : Disjoint R₂ S₁ := by
    refine Finset.disjoint_left.mpr fun z hzS hzS1 => ?_
    rcases Finset.mem_union.mp hzS1 with hzS0 | hzU1
    · rcases Finset.mem_union.mp hzS0 with hz_out | hzX
      · exact (Finset.mem_sdiff.mp hz_out).2 (hS_sub_H hzS)
      · exact Finset.disjoint_left.mp hS_disj_X4 hzS hzX
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU1).1).1).2 hzS
  have hU₂_nbrs : ∀ u ∈ U₂, 2 ≤ (G.neighborFinset u ∩ R₂).card := fun u hu =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  rcases greedy_color_avoiding_two G M.hmax S₁ U₂ R₂ hR₂_disj_U₂ hR₂_disj_S₁ hU₂_nbrs
    col₁ hprop₁ with ⟨col₂, hprop₂, heq₂⟩
  let S₂ := S₁ ∪ U₂
  let R₃ : Finset V := {a, b}
  let U₃ := S \ R₃
  have hR₃_disj_U₃ : Disjoint R₃ U₃ := disjoint_sdiff_self_right
  have hR₃_disj_S₂ : Disjoint R₃ S₂ := by
    refine Finset.disjoint_left.mpr fun z hzR hzS2 => ?_
    have hzS : z ∈ S := by
      rcases Finset.mem_insert.mp hzR with rfl | hz2
      · exact Finset.mem_insert_self _ _
      · rw [show z = b from by simpa using hz2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_union.mp hzS2 with hzS1 | hzU2
    · exact Finset.disjoint_left.mp hR₂_disj_S₁ hzS hzS1
    · exact Finset.disjoint_left.mp hR₂_disj_U₂ hzS hzU2
  have hU₃_nbrs : ∀ u ∈ U₃, 2 ≤ (G.neighborFinset u ∩ R₃).card := by
    intro u hu
    have huS := (Finset.mem_sdiff.mp hu).1
    have hu_nR3 := (Finset.mem_sdiff.mp hu).2
    have hua : u ≠ a := fun h => hu_nR3 (h ▸ Finset.mem_insert_self _ _)
    have hub : u ≠ b := fun h =>
      hu_nR3 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have huI : u ∈ (G.neighborFinset a ∩ H) ∩ (G.neighborFinset b ∩ H) := by
      dsimp only [S] at huS
      rcases Finset.mem_insert.mp huS with rfl | hu1
      · exact absurd rfl hua
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact absurd rfl hub
        · exact (Finset.mem_sdiff.mp hu2).1
    have hsub : R₃ ⊆ G.neighborFinset u ∩ R₃ := by
      intro z hz
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr ?_, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact ((mem_neighborFinset_iff G).mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp huI).1).1).symm
      · rw [show z = b from by simpa using hz2]
        exact ((mem_neighborFinset_iff G).mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp huI).2).1).symm
    have hcr3 : R₃.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hab
    exact hcr3 ▸ Finset.card_le_card hsub
  rcases greedy_color_avoiding_two G M.hmax S₂ U₃ R₃ hR₃_disj_U₃ hR₃_disj_S₂ hU₃_nbrs
    col₂ hprop₂ with ⟨col₃, hprop₃, heq₃⟩
  let S₃ := S₂ ∪ U₃
  have haS : a ∈ S := Finset.mem_insert_self _ _
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS₃_eq : S₃ = (Finset.univ.erase a).erase b := by
    ext z
    constructor
    · intro hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · rcases Finset.mem_union.mp hz with hz2 | hzU3
        · rcases Finset.mem_union.mp hz2 with hz1 | hzU2
          · rcases Finset.mem_union.mp hz1 with hz0 | hzU1
            · rcases Finset.mem_union.mp hz0 with hzOut | hzX
              · exact fun h => (Finset.mem_sdiff.mp hzOut).2 (h ▸ hbH)
              · exact fun h => hb_not_X4 (h ▸ hzX)
            · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                (Finset.mem_sdiff.mp hzU1).1).1).2 (h ▸ hbS)
          · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp hzU2).1).1).2 (h ▸ hbS)
        · exact fun h => (Finset.mem_sdiff.mp hzU3).2
            (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      · rcases Finset.mem_union.mp hz with hz2 | hzU3
        · rcases Finset.mem_union.mp hz2 with hz1 | hzU2
          · rcases Finset.mem_union.mp hz1 with hz0 | hzU1
            · rcases Finset.mem_union.mp hz0 with hzOut | hzX
              · exact fun h => (Finset.mem_sdiff.mp hzOut).2 (h ▸ haH)
              · exact fun h => ha_not_X4 (h ▸ hzX)
            · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                (Finset.mem_sdiff.mp hzU1).1).1).2 (h ▸ haS)
          · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp hzU2).1).1).2 (h ▸ haS)
        · exact fun h => (Finset.mem_sdiff.mp hzU3).2 (h ▸ Finset.mem_insert_self _ _)
    · intro hz
      have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
      have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      by_cases hzH : z ∈ H
      · by_cases hzX : z ∈ X4
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hzX)))
        · by_cases hzS : z ∈ S
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzS, fun h => ?_⟩)
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hza h1
            · exact hzb (Finset.mem_singleton.mp h2)
          · by_cases hzT : z ∈ T
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨hzT, hzX⟩))
            · have hzT' : ¬ 2 ≤ (G.neighborFinset z ∩ S).card := fun h2 =>
                hzT (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzH, hzS⟩, h2⟩)
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzH, hzS⟩,
                    fun ht => hzT' (Finset.mem_filter.mp ht).2⟩, hzX⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzH⟩))))
  have hcol3_X : ∀ z ∈ X4, col₃ z = col₀ z := fun z hzX => by
    have hzS0 : z ∈ S₀ := Finset.mem_union_right _ hzX
    have hzS1 : z ∈ S₁ := Finset.mem_union_left _ hzS0
    have hzS2 : z ∈ S₂ := Finset.mem_union_left _ hzS1
    rw [heq₃ z hzS2, heq₂ z hzS1, heq₁ z hzS0]
  have hS₃_sub_nbr : ∀ u : V, (x ∈ G.neighborFinset u ∧ y ∈ G.neighborFinset u ∧
      v ∈ G.neighborFinset u ∧ w ∈ G.neighborFinset u) → u ∉ S₃ →
      ((G.neighborFinset u ∩ S₃).image col₃).card < Δ - 1 := fun u hu hun => by
    have hX_in : x ∈ S₃ ∧ y ∈ S₃ ∧ v ∈ S₃ ∧ w ∈ S₃ := by
      have h0 : x ∈ S₀ ∧ y ∈ S₀ ∧ v ∈ S₀ ∧ w ∈ S₀ := by
        refine ⟨Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_,
          Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_⟩ <;> simp [X4]
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0.1)),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0.2.1)),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0.2.2.1)),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h0.2.2.2))⟩
    have hx_col : col₃ x = c₁ := by rw [hcol3_X x (by simp [X4])]; simp [col₀]
    have hy_col : col₃ y = c₁ := by rw [hcol3_X y (by simp [X4])]; simp [col₀]
    have hv_col : col₃ v = c₂ := by
      rw [hcol3_X v (by simp [X4])]
      have hvn : ¬ (v = x ∨ v = y) := by
        rintro (h | h); exact hdisj4.2.1 h.symm; exact hdisj4.2.2.2.1 h.symm
      simp [col₀, hvn]
    have hw_col : col₃ w = c₂ := by
      rw [hcol3_X w (by simp [X4])]
      have hwn : ¬ (w = x ∨ w = y) := by
        rintro (h | h); exact hdisj4.2.2.1 h.symm; exact hdisj4.2.2.2.2.1 h.symm
      simp [col₀, hwn]
    have hlt2 := card_image_le_sub_two_of_ne_colors (G.neighborFinset u ∩ S₃) col₃
      (Finset.mem_inter.mpr ⟨hu.1, hX_in.1⟩) (Finset.mem_inter.mpr ⟨hu.2.1, hX_in.2.1⟩)
      (Finset.mem_inter.mpr ⟨hu.2.2.1, hX_in.2.2.1⟩)
      (Finset.mem_inter.mpr ⟨hu.2.2.2, hX_in.2.2.2⟩)
      hdisj4.1 hdisj4.2.2.2.2.2 (hx_col.trans hy_col.symm) (hv_col.trans hw_col.symm)
      (by rw [hx_col, hv_col]; exact hc12)
    have hdeg_le : (G.neighborFinset u ∩ S₃).card ≤ Δ := by
      have hd := (G.degree_le_maxDegree u).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd
      exact (Finset.card_le_card Finset.inter_subset_left).trans hd
    have h2_le : 2 ≤ (G.neighborFinset u ∩ S₃).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset u ∩ S₃ := fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact Finset.mem_inter.mpr ⟨hu.1, hX_in.1⟩
        · rw [show t = y from by simpa using ht2]
          exact Finset.mem_inter.mpr ⟨hu.2.1, hX_in.2.1⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hdisj4.1
      exact hc2 ▸ Finset.card_le_card hsub
    omega
  have ha_not_S₃ : a ∉ S₃ := by
    rw [hS₃_eq]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hcard_a := hS₃_sub_nbr a hnbra ha_not_S₃
  rcases properOn_update_avail G S₃ col₃ hprop₃ hcard_a with ⟨ca, hprop₄⟩
  let col₄ := Function.update col₃ a ca
  let S₄ := insert a S₃
  have hS₄_eq : S₄ = Finset.univ.erase b := by
    dsimp only [S₄]
    rw [hS₃_eq]
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | ⟨hzb, _⟩); exact hab; exact hzb
    · intro hzb
      by_cases hza : z = a; exact Or.inl hza; exact Or.inr ⟨hzb, hza⟩
  have hcard_b : ((G.neighborFinset b ∩ S₄).image col₄).card < Δ - 1 := by
    have hx_n_a : x ≠ a := fun h =>
      G.loopless.irrefl a ((mem_neighborFinset_iff G).mp (h ▸ hnbra.1))
    have hy_n_a : y ≠ a := fun h =>
      G.loopless.irrefl a ((mem_neighborFinset_iff G).mp (h ▸ hnbra.2.1))
    have hv_n_a : v ≠ a := fun h =>
      G.loopless.irrefl a ((mem_neighborFinset_iff G).mp (h ▸ hnbra.2.2.1))
    have hw_n_a : w ≠ a := fun h =>
      G.loopless.irrefl a ((mem_neighborFinset_iff G).mp (h ▸ hnbra.2.2.2))
    have hX_in : x ∈ S₄ ∧ y ∈ S₄ ∧ v ∈ S₄ ∧ w ∈ S₄ := by
      have h0 : x ∈ S₀ ∧ y ∈ S₀ ∧ v ∈ S₀ ∧ w ∈ S₀ := by
        refine ⟨Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_,
          Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_⟩ <;> simp [X4]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h0.1))),
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h0.2.1))),
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h0.2.2.1))),
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h0.2.2.2)))⟩
    have hx_col : col₄ x = c₁ := by
      dsimp only [col₄]; rw [Function.update_of_ne hx_n_a, hcol3_X x (by simp [X4])]; simp [col₀]
    have hy_col : col₄ y = c₁ := by
      dsimp only [col₄]; rw [Function.update_of_ne hy_n_a, hcol3_X y (by simp [X4])]; simp [col₀]
    have hv_col : col₄ v = c₂ := by
      dsimp only [col₄]; rw [Function.update_of_ne hv_n_a, hcol3_X v (by simp [X4])]
      have hvn : ¬ (v = x ∨ v = y) := by
        rintro (h | h); exact hdisj4.2.1 h.symm; exact hdisj4.2.2.2.1 h.symm
      simp [col₀, hvn]
    have hw_col : col₄ w = c₂ := by
      dsimp only [col₄]; rw [Function.update_of_ne hw_n_a, hcol3_X w (by simp [X4])]
      have hwn : ¬ (w = x ∨ w = y) := by
        rintro (h | h); exact hdisj4.2.2.1 h.symm; exact hdisj4.2.2.2.2.1 h.symm
      simp [col₀, hwn]
    have hlt2 := card_image_le_sub_two_of_ne_colors (G.neighborFinset b ∩ S₄) col₄
      (Finset.mem_inter.mpr ⟨hnbrb.1, hX_in.1⟩) (Finset.mem_inter.mpr ⟨hnbrb.2.1, hX_in.2.1⟩)
      (Finset.mem_inter.mpr ⟨hnbrb.2.2.1, hX_in.2.2.1⟩)
      (Finset.mem_inter.mpr ⟨hnbrb.2.2.2, hX_in.2.2.2⟩)
      hdisj4.1 hdisj4.2.2.2.2.2 (hx_col.trans hy_col.symm) (hv_col.trans hw_col.symm)
      (by rw [hx_col, hv_col]; exact hc12)
    have hdeg_le : (G.neighborFinset b ∩ S₄).card ≤ Δ := by
      have hd := (G.degree_le_maxDegree b).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd
      exact (Finset.card_le_card Finset.inter_subset_left).trans hd
    have h2_le : 2 ≤ (G.neighborFinset b ∩ S₄).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset b ∩ S₄ := fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact Finset.mem_inter.mpr ⟨hnbrb.1, hX_in.1⟩
        · rw [show t = y from by simpa using ht2]
          exact Finset.mem_inter.mpr ⟨hnbrb.2.1, hX_in.2.1⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hdisj4.1
      exact hc2 ▸ Finset.card_le_card hsub
    omega
  rcases properOn_update_avail G S₄ col₄ hprop₄ hcard_b with ⟨cb, hprop₅⟩
  rw [hS₄_eq, Finset.insert_erase (Finset.mem_univ b)] at hprop₅
  exact M.hnot (colorable_of_properOn_univ G (Function.update col₄ b cb) hprop₅)

lemma extend_4set_elim {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (H C_max P₁ P₂ : Finset V) {c : ℕ}
    (hc : 10 * c ≤ Δ) (hH_card : H.card ≤ Δ + c)
    (hdeg : ∀ v ∈ H, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ H).card)
    (hC_sub : C_max ⊆ H) (hC_cl : G.IsClique (C_max : Set V))
    (hH_diff : (H \ C_max).card ≤ 4) (hC_ge : H.card - 4 ≤ C_max.card)
    (hH_ge : (4 * Δ) / 5 + 1 ≤ H.card)
    (hP_sub : P₁ ∪ P₂ ⊆ H) (hP_disj : Disjoint P₁ P₂)
    (hP1_ge : 2 ≤ P₁.card) (hP1_le : P₁.card ≤ 3)
    (_hP2_ge : 1 ≤ P₂.card) (hP_sum : P₁.card + P₂.card = 4)
    (hPC_card : ((P₁ ∪ P₂) ∩ C_max).card = 2)
    (hP1_indep : ∀ x ∈ P₁, ∀ y ∈ P₁, ¬ G.Adj x y)
    (hP2_indep : ∀ x ∈ P₂, ∀ y ∈ P₂, ¬ G.Adj x y) : False := by
  classical
  let X := P₁ ∪ P₂
  have hX_ne : H.Nonempty := Finset.card_pos.mp (by have := M.hΔ; omega)
  rcases mince_color_delete M H hX_ne with ⟨f⟩
  have hav_ge : ∀ z ∈ H, (4 * Δ) / 5 - 2 ≤ (availList G H f z).card := fun z hzH => by
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset z) H
    have hd := (G.degree_le_maxDegree z).trans M.hmax
    rw [← G.card_neighborFinset_eq_degree] at hd
    have hdz := hdeg z hzH
    have hge := card_availList_ge G H f z (d := Δ - (4 * Δ) / 5) (by omega)
    omega
  let bad₁ : Finset (Fin (Δ - 1)) := P₁.biUnion fun z => Finset.univ \ availList G H f z
  have hbad1_card : bad₁.card ≤ P₁.card * (Δ / 5 + 2) := by
    have h1 := Finset.card_biUnion_le (s := P₁) (t := fun z => Finset.univ \ availList G H f z)
    have h2 : (∑ z ∈ P₁, (Finset.univ \ availList G H f z).card) ≤
        ∑ _z ∈ P₁, (Δ / 5 + 2) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hgz := hav_ge z (hP_sub (Finset.mem_union_left _ hz))
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact h1.trans h2
  have hc1_ex : (Finset.univ \ bad₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h5 : P₁.card * (Δ / 5 + 2) ≤ 3 * (Δ / 5 + 2) := Nat.mul_le_mul_right _ hP1_le
    have := M.hΔ; omega
  rcases hc1_ex with ⟨c₁, hc1_mem⟩
  have hc1_avail : ∀ z ∈ P₁, c₁ ∈ availList G H f z := fun z hz => by
    have hnot := (Finset.mem_sdiff.mp hc1_mem).2
    by_contra hna
    exact hnot (Finset.mem_biUnion.mpr ⟨z, hz,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩⟩)
  let bad₂ : Finset (Fin (Δ - 1)) :=
    insert c₁ (P₂.biUnion fun z => Finset.univ \ availList G H f z)
  have hP2_le : P₂.card ≤ 2 := by omega
  have hbad2_card : bad₂.card ≤ 1 + P₂.card * (Δ / 5 + 2) := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_biUnion_le (s := P₂) (t := fun z => Finset.univ \ availList G H f z)
    have h2 : (∑ z ∈ P₂, (Finset.univ \ availList G H f z).card) ≤
        ∑ _z ∈ P₂, (Δ / 5 + 2) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hgz := hav_ge z (hP_sub (Finset.mem_union_right _ hz))
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hc2_ex : (Finset.univ \ bad₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h5 : P₂.card * (Δ / 5 + 2) ≤ 2 * (Δ / 5 + 2) := Nat.mul_le_mul_right _ hP2_le
    have := M.hΔ; omega
  rcases hc2_ex with ⟨c₂, hc2_mem⟩
  have hc12 : c₁ ≠ c₂ := fun h =>
    (Finset.mem_sdiff.mp hc2_mem).2 (h ▸ Finset.mem_insert_self _ _)
  have hc2_avail : ∀ z ∈ P₂, c₂ ∈ availList G H f z := fun z hz => by
    have hnot := (Finset.mem_sdiff.mp hc2_mem).2
    by_contra hna
    exact hnot (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z, hz,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩⟩))
  let S₀ : Finset V := (Finset.univ \ H) ∪ X
  let col₀ : V → Fin (Δ - 1) := fun z =>
    if z ∈ P₁ then c₁
    else if z ∈ P₂ then c₂
    else if hz : z ∈ H then c₁
    else f ⟨z, hz⟩
  have hprop₀ : ProperOn G S₀ col₀ := by
    intro a ha b hb hadj
    rcases Finset.mem_union.mp ha with ha_out | haX <;>
      rcases Finset.mem_union.mp hb with hb_out | hbX
    · have haH : a ∉ H := (Finset.mem_sdiff.mp ha_out).2
      have hbH : b ∉ H := (Finset.mem_sdiff.mp hb_out).2
      have haP1 : a ∉ P₁ := fun h => haH (hP_sub (Finset.mem_union_left _ h))
      have haP2 : a ∉ P₂ := fun h => haH (hP_sub (Finset.mem_union_right _ h))
      have hbP1 : b ∉ P₁ := fun h => hbH (hP_sub (Finset.mem_union_left _ h))
      have hbP2 : b ∉ P₂ := fun h => hbH (hP_sub (Finset.mem_union_right _ h))
      dsimp only [col₀]
      simp only [haP1, haP2, hbP1, hbP2, haH, hbH, ↓reduceIte, ↓reduceDIte]
      exact f.valid hadj
    · have haH : a ∉ H := (Finset.mem_sdiff.mp ha_out).2
      have haP1 : a ∉ P₁ := fun h => haH (hP_sub (Finset.mem_union_left _ h))
      have haP2 : a ∉ P₂ := fun h => haH (hP_sub (Finset.mem_union_right _ h))
      dsimp only [col₀]
      simp only [haP1, haP2, haH, ↓reduceIte, ↓reduceDIte]
      rcases Finset.mem_union.mp hbX with hbP1 | hbP2
      · simp only [hbP1, ↓reduceIte]
        exact (Finset.mem_filter.mp (hc1_avail b hbP1)).2 a
          ((mem_neighborFinset_iff G).mpr hadj.symm) haH
      · have hbP1 : b ∉ P₁ := Finset.disjoint_right.mp hP_disj hbP2
        simp only [hbP1, hbP2, ↓reduceIte]
        exact (Finset.mem_filter.mp (hc2_avail b hbP2)).2 a
          ((mem_neighborFinset_iff G).mpr hadj.symm) haH
    · have hbH : b ∉ H := (Finset.mem_sdiff.mp hb_out).2
      have hbP1 : b ∉ P₁ := fun h => hbH (hP_sub (Finset.mem_union_left _ h))
      have hbP2 : b ∉ P₂ := fun h => hbH (hP_sub (Finset.mem_union_right _ h))
      dsimp only [col₀]
      simp only [hbP1, hbP2, hbH, ↓reduceIte, ↓reduceDIte]
      rcases Finset.mem_union.mp haX with haP1 | haP2
      · simp only [haP1, ↓reduceIte]
        exact ((Finset.mem_filter.mp (hc1_avail a haP1)).2 b
          ((mem_neighborFinset_iff G).mpr hadj) hbH).symm
      · have haP1 : a ∉ P₁ := Finset.disjoint_right.mp hP_disj haP2
        simp only [haP1, haP2, ↓reduceIte]
        exact ((Finset.mem_filter.mp (hc2_avail a haP2)).2 b
          ((mem_neighborFinset_iff G).mpr hadj) hbH).symm
    · dsimp only [col₀]
      rcases Finset.mem_union.mp haX with haP1 | haP2 <;>
        rcases Finset.mem_union.mp hbX with hbP1 | hbP2
      · exact absurd hadj (hP1_indep a haP1 b hbP1)
      · have hbP1 : b ∉ P₁ := Finset.disjoint_right.mp hP_disj hbP2
        simp only [haP1, hbP1, hbP2, ↓reduceIte]
        exact hc12
      · have haP1 : a ∉ P₁ := Finset.disjoint_right.mp hP_disj haP2
        simp only [haP1, haP2, hbP1, ↓reduceIte]
        exact hc12.symm
      · exact absurd hadj (hP2_indep a haP2 b hbP2)
  let nonNbrs := (X \ C_max).biUnion fun w => H \ G.neighborFinset w
  let goodC := (C_max \ X) \ nonNbrs
  have hXC_card : (X \ C_max).card = 2 := by
    have hs := Finset.card_sdiff_add_card_inter X C_max
    have hx : X.card = 4 := by
      dsimp only [X]; rw [Finset.card_union_of_disjoint hP_disj]; exact hP_sum
    have hi : (X ∩ C_max).card = 2 := hPC_card
    omega
  have hgood_ge : 2 ≤ goodC.card := by
    have h1 := Finset.card_sdiff_add_card_inter (C_max \ X) nonNbrs
    have hnn_card : nonNbrs.card ≤ 2 * (Δ / 5 + c + 4) := by
      have hu := Finset.card_biUnion_le (s := X \ C_max) (t := fun w => H \ G.neighborFinset w)
      have hs : (∑ w ∈ X \ C_max, (H \ G.neighborFinset w).card) ≤
          ∑ _w ∈ X \ C_max, (Δ / 5 + c + 4) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hwH := hP_sub (Finset.mem_sdiff.mp hw).1
        have hs1 := Finset.card_sdiff_add_card_inter H (G.neighborFinset w)
        have hinter : (H ∩ G.neighborFinset w).card = (G.neighborFinset w ∩ H).card := by
          rw [Finset.inter_comm]
        have hdw := hdeg w hwH
        omega
      rw [Finset.sum_const, smul_eq_mul, hXC_card] at hs
      exact hu.trans hs
    have hCX_ge : C_max.card - 2 ≤ (C_max \ X).card := by
      have hs := Finset.card_sdiff_add_card_inter C_max X
      have hi : (C_max ∩ X).card = 2 := by rw [Finset.inter_comm]; exact hPC_card
      omega
    have hg_le : ((C_max \ X) ∩ nonNbrs).card ≤ nonNbrs.card :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp only [goodC]
    have := M.hΔ; omega
  obtain ⟨r₁, hr1, r₂, hr2, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < goodC.card)
  have hr_spec : ∀ r ∈ goodC, r ∈ C_max ∧ r ∉ X ∧ ∀ x ∈ X, G.Adj r x := fun r hr => by
    have hrCX := (Finset.mem_sdiff.mp hr).1
    have hrnn := (Finset.mem_sdiff.mp hr).2
    have hrC := (Finset.mem_sdiff.mp hrCX).1
    have hrnX := (Finset.mem_sdiff.mp hrCX).2
    refine ⟨hrC, hrnX, fun x hxX => ?_⟩
    by_cases hxC : x ∈ C_max
    · exact hC_cl hrC hxC (fun h => hrnX (h ▸ hxX))
    · have hnot : r ∉ H \ G.neighborFinset x := fun hmem =>
        hrnn (Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxX, hxC⟩, hmem⟩)
      have hrH := hC_sub hrC
      have hrmem : r ∈ G.neighborFinset x := by
        by_contra hnr
        exact hnot (Finset.mem_sdiff.mpr ⟨hrH, hnr⟩)
      exact ((mem_neighborFinset_iff G).mp hrmem).symm
  let U₁ := (H \ C_max) \ X
  let R₁ := C_max \ X
  have hR₁_disj_U₁ : Disjoint R₁ U₁ := Finset.disjoint_left.mpr fun z hz hu =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2 (Finset.mem_sdiff.mp hz).1
  have hR₁_disj_S₀ : Disjoint R₁ S₀ := Finset.disjoint_left.mpr fun z hz hs0 => by
    rcases Finset.mem_union.mp hs0 with h_out | hzX
    · exact (Finset.mem_sdiff.mp h_out).2 (hC_sub (Finset.mem_sdiff.mp hz).1)
    · exact (Finset.mem_sdiff.mp hz).2 hzX
  have hU₁_nbrs : ∀ u ∈ U₁, 2 ≤ (G.neighborFinset u ∩ R₁).card := fun u hu => by
    have huH := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    have hdu := hdeg u huH
    have hsub : (G.neighborFinset u ∩ H) \ ((H \ C_max) ∪ (X ∩ C_max)) ⊆
        G.neighborFinset u ∩ R₁ := by
      intro z hz
      have hz1 := (Finset.mem_sdiff.mp hz).1
      have hz2 := (Finset.mem_sdiff.mp hz).2
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · by_contra hznC
        exact hz2 (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz1).2, hznC⟩))
      · intro hzX
        apply hz2
        refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzX, ?_⟩)
        by_contra hznC
        exact hz2 (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz1).2, hznC⟩))
    have hs := Finset.card_sdiff_add_card_inter
      (G.neighborFinset u ∩ H) ((H \ C_max) ∪ (X ∩ C_max))
    have hXC : (X ∩ C_max).card = 2 := hPC_card
    have hi : ((G.neighborFinset u ∩ H) ∩ ((H \ C_max) ∪ (X ∩ C_max))).card ≤ 6 := by
      calc
        ((G.neighborFinset u ∩ H) ∩ ((H \ C_max) ∪ (X ∩ C_max))).card
          ≤ ((H \ C_max) ∪ (X ∩ C_max)).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ (H \ C_max).card + (X ∩ C_max).card := Finset.card_union_le _ _
        _ ≤ 6 := by omega
    have hcl := Finset.card_le_card hsub
    have := M.hΔ; omega
  rcases greedy_color_avoiding_two G M.hmax S₀ U₁ R₁ hR₁_disj_U₁ hR₁_disj_S₀ hU₁_nbrs
    col₀ hprop₀ with ⟨col₁, hprop₁, heq₁⟩
  let S₁ := S₀ ∪ U₁
  let R₂ : Finset V := {r₁, r₂}
  let U₂ := (C_max \ X) \ R₂
  have hR₂_disj_U₂ : Disjoint R₂ U₂ := disjoint_sdiff_self_right
  have hR₂_disj_S₁ : Disjoint R₂ S₁ := Finset.disjoint_left.mpr fun z hz hs1 => by
    have hzR1 : z ∈ R₁ := by
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact (Finset.mem_sdiff.mp hr1).1
      · rw [show z = r₂ from by simpa using hz2]; exact (Finset.mem_sdiff.mp hr2).1
    rcases Finset.mem_union.mp hs1 with hs0 | hu1
    · exact Finset.disjoint_left.mp hR₁_disj_S₀ hzR1 hs0
    · exact Finset.disjoint_left.mp hR₁_disj_U₁ hzR1 hu1
  have hU₂_nbrs : ∀ u ∈ U₂, 2 ≤ (G.neighborFinset u ∩ R₂).card := fun u hu => by
    have huC := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    have hu_nR2 := (Finset.mem_sdiff.mp hu).2
    have hur1 : u ≠ r₁ := fun h => hu_nR2 (h ▸ Finset.mem_insert_self _ _)
    have hur2 : u ≠ r₂ := fun h =>
      hu_nR2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    have hsub : R₂ ⊆ G.neighborFinset u ∩ R₂ := fun z hz => by
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr ?_, hz⟩
      rcases Finset.mem_insert.mp hz with hz1 | hz2
      · rw [hz1]; exact hC_cl huC (hr_spec r₁ hr1).1 hur1
      · rw [show z = r₂ from by simpa using hz2]
        exact hC_cl huC (hr_spec r₂ hr2).1 hur2
    have hcr : R₂.card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hr12
    exact hcr ▸ Finset.card_le_card hsub
  rcases greedy_color_avoiding_two G M.hmax S₁ U₂ R₂ hR₂_disj_U₂ hR₂_disj_S₁ hU₂_nbrs
    col₁ hprop₁ with ⟨col₂, hprop₂, heq₂⟩
  let S₂ := S₁ ∪ U₂
  have hS₂_eq : S₂ = (Finset.univ.erase r₁).erase r₂ := by
    ext z
    constructor
    · intro hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · rcases Finset.mem_union.mp hz with hz1 | hzU2
        · rcases Finset.mem_union.mp hz1 with hz0 | hzU1
          · rcases Finset.mem_union.mp hz0 with hzOut | hzX
            · exact fun h => (Finset.mem_sdiff.mp hzOut).2 (h ▸ hC_sub (hr_spec r₂ hr2).1)
            · exact fun h => (hr_spec r₂ hr2).2.1 (h ▸ hzX)
          · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU1).1).2
              (h ▸ (hr_spec r₂ hr2).1)
        · exact fun h => (Finset.mem_sdiff.mp hzU2).2
            (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
      · rcases Finset.mem_union.mp hz with hz1 | hzU2
        · rcases Finset.mem_union.mp hz1 with hz0 | hzU1
          · rcases Finset.mem_union.mp hz0 with hzOut | hzX
            · exact fun h => (Finset.mem_sdiff.mp hzOut).2 (h ▸ hC_sub (hr_spec r₁ hr1).1)
            · exact fun h => (hr_spec r₁ hr1).2.1 (h ▸ hzX)
          · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU1).1).2
              (h ▸ (hr_spec r₁ hr1).1)
        · exact fun h => (Finset.mem_sdiff.mp hzU2).2 (h ▸ Finset.mem_insert_self _ _)
    · intro hz
      have hzr2 : z ≠ r₂ := (Finset.mem_erase.mp hz).1
      have hzr1 : z ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      by_cases hzH : z ∈ H
      · by_cases hzX : z ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzX))
        · by_cases hzC : z ∈ C_max
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzC, hzX⟩, fun h => ?_⟩)
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hzr1 h1
            · exact hzr2 (Finset.mem_singleton.mp h2)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzH, hzC⟩, hzX⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzH⟩)))
  have hcol2_X : ∀ z ∈ X, col₂ z = col₀ z := fun z hzX => by
    have hz0 : z ∈ S₀ := Finset.mem_union_right _ hzX
    have hz1 : z ∈ S₁ := Finset.mem_union_left _ hz0
    rw [heq₂ z hz1, heq₁ z hz0]
  have hr_avail : ∀ (r : V) (hr : r ∈ goodC) (S : Finset V) (col : V → Fin (Δ - 1)),
      X ⊆ S → (∀ z ∈ X, col z = col₀ z) →
      ((G.neighborFinset r ∩ S).image col).card < Δ - 1 := fun r hr S col hXS hcolX => by
    have hspec := hr_spec r hr
    have hdeg_le : (G.neighborFinset r ∩ S).card ≤ Δ := by
      have hd := (G.degree_le_maxDegree r).trans M.hmax
      rw [← G.card_neighborFinset_eq_degree] at hd
      exact (Finset.card_le_card Finset.inter_subset_left).trans hd
    obtain ⟨p₁, hp1, p₂, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < P₁.card)
    have hp1_col : col p₁ = c₁ := by
      rw [hcolX p₁ (Finset.mem_union_left _ hp1)]; simp [col₀, hp1]
    have hp2_col : col p₂ = c₁ := by
      rw [hcolX p₂ (Finset.mem_union_left _ hp2)]; simp [col₀, hp2]
    have hmem1 : p₁ ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
      ⟨(mem_neighborFinset_iff G).mpr (hspec.2.2 p₁ (Finset.mem_union_left _ hp1)),
        hXS (Finset.mem_union_left _ hp1)⟩
    have hmem2 : p₂ ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
      ⟨(mem_neighborFinset_iff G).mpr (hspec.2.2 p₂ (Finset.mem_union_left _ hp2)),
        hXS (Finset.mem_union_left _ hp2)⟩
    have hlt2 : ((G.neighborFinset r ∩ S).image col).card ≤
        (G.neighborFinset r ∩ S).card - 2 := by
      by_cases hp1_3 : P₁.card = 3
      · have hp3_ex : ((P₁.erase p₁).erase p₂).Nonempty := by
          rw [← Finset.card_pos]
          have hc1 : P₁.card - 1 ≤ (P₁.erase p₁).card := Finset.pred_card_le_card_erase
          have hc2 : (P₁.erase p₁).card - 1 ≤ ((P₁.erase p₁).erase p₂).card :=
            Finset.pred_card_le_card_erase
          omega
        rcases hp3_ex with ⟨p₃, hp3_mem⟩
        have hp32 : p₃ ≠ p₂ := (Finset.mem_erase.mp hp3_mem).1
        have hp31 : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3_mem).2).1
        have hp3 : p₃ ∈ P₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3_mem).2).2
        have hp3_col : col p₃ = c₁ := by
          rw [hcolX p₃ (Finset.mem_union_left _ hp3)]; simp [col₀, hp3]
        have hmem3 : p₃ ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
          ⟨(mem_neighborFinset_iff G).mpr (hspec.2.2 p₃ (Finset.mem_union_left _ hp3)),
            hXS (Finset.mem_union_left _ hp3)⟩
        exact card_image_le_sub_two_of_disj (G.neighborFinset r ∩ S) col
          hmem1 hmem2 hmem1 hmem3 hp12 hp31.symm hp32.symm hp12.symm hp31
          (hp1_col.trans hp2_col.symm) (hp1_col.trans hp3_col.symm)
      · have hp2_card : P₂.card = 2 := by omega
        obtain ⟨q₁, hq1, q₂, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < P₂.card)
        have hq1_np : q₁ ∉ P₁ := Finset.disjoint_right.mp hP_disj hq1
        have hq2_np : q₂ ∉ P₁ := Finset.disjoint_right.mp hP_disj hq2
        have hq1_col : col q₁ = c₂ := by
          rw [hcolX q₁ (Finset.mem_union_right _ hq1)]; simp [col₀, hq1, hq1_np]
        have hq2_col : col q₂ = c₂ := by
          rw [hcolX q₂ (Finset.mem_union_right _ hq2)]; simp [col₀, hq2, hq2_np]
        have hmemq1 : q₁ ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
          ⟨(mem_neighborFinset_iff G).mpr (hspec.2.2 q₁ (Finset.mem_union_right _ hq1)),
            hXS (Finset.mem_union_right _ hq1)⟩
        have hmemq2 : q₂ ∈ G.neighborFinset r ∩ S := Finset.mem_inter.mpr
          ⟨(mem_neighborFinset_iff G).mpr (hspec.2.2 q₂ (Finset.mem_union_right _ hq2)),
            hXS (Finset.mem_union_right _ hq2)⟩
        exact card_image_le_sub_two_of_ne_colors (G.neighborFinset r ∩ S) col
          hmem1 hmem2 hmemq1 hmemq2 hp12 hq12
          (hp1_col.trans hp2_col.symm) (hq1_col.trans hq2_col.symm)
          (by rw [hp1_col, hq1_col]; exact hc12)
    have h2_le : 2 ≤ (G.neighborFinset r ∩ S).card := by
      have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset r ∩ S := fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact hmem1
        · rw [show t = p₂ from by simpa using ht2]; exact hmem2
      have hc2 : ({p₁, p₂} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hp12
      exact hc2 ▸ Finset.card_le_card hsub
    omega
  have hXS2 : X ⊆ S₂ := fun z hz => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have hcard_r1 := hr_avail r₁ hr1 S₂ col₂ hXS2 hcol2_X
  rcases properOn_update_avail G S₂ col₂ hprop₂ hcard_r1 with ⟨cr1, hprop₃⟩
  let col₃ := Function.update col₂ r₁ cr1
  let S₃ := insert r₁ S₂
  have hXS3 : X ⊆ S₃ := hXS2.trans (Finset.subset_insert _ _)
  have hcol3_X : ∀ z ∈ X, col₃ z = col₀ z := fun z hz => by
    have hzr1 : z ≠ r₁ := fun h => (hr_spec r₁ hr1).2.1 (h ▸ hz)
    dsimp only [col₃]
    rw [Function.update_of_ne hzr1, hcol2_X z hz]
  have hcard_r2 := hr_avail r₂ hr2 S₃ col₃ hXS3 hcol3_X
  rcases properOn_update_avail G S₃ col₃ hprop₃ hcard_r2 with ⟨cr2, hprop₄⟩
  have hS₃_eq : S₃ = Finset.univ.erase r₂ := by
    dsimp only [S₃]
    rw [hS₂_eq]
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (rfl | ⟨hz2, _⟩); exact hr12; exact hz2
    · intro hz2
      by_cases hz1 : z = r₁; exact Or.inl hz1; exact Or.inr ⟨hz2, hz1⟩
  rw [hS₃_eq, Finset.insert_erase (Finset.mem_univ r₂)] at hprop₄
  exact M.hnot (colorable_of_properOn_univ G (Function.update col₃ r₂ cr2) hprop₄)

lemma lemma_2_3 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (H : Finset V) {c : ℕ} (hc6 : 6 ≤ c) (hc : 10 * c ≤ Δ)
    (hH_card : H.card ≤ Δ + c) (hdeg : ∀ v ∈ H, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ H).card) :
    G.IsClique (H : Set V) ∨
      ∃ K : Finset V, ∃ v_H : V, v_H ∉ K ∧ K.card ≤ Δ - 2 ∧ H = insert v_H K ∧
        G.IsClique (K : Set V) := by
  classical
  by_cases hH_emp : H = ∅
  · left; simp [hH_emp]
  have hH_ne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH_emp
  have hH_ge : (4 * Δ) / 5 + 1 ≤ H.card := by
    obtain ⟨v₀, hv₀⟩ := hH_ne
    have hv0 := hdeg v₀ hv₀
    have hsub : G.neighborFinset v₀ ∩ H ⊆ H.erase v₀ := fun t ht =>
      Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v₀
        ((mem_neighborFinset_iff G).mp (h ▸ (Finset.mem_inter.mp ht).1)),
        (Finset.mem_inter.mp ht).2⟩
    have hce := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv₀] at hce
    omega
  have hno3 : ¬ ∃ x₁ y₁ x₂ y₂ x₃ y₃ : V,
      x₁ ∈ H ∧ y₁ ∈ H ∧ x₂ ∈ H ∧ y₂ ∈ H ∧ x₃ ∈ H ∧ y₃ ∈ H ∧
      x₁ ≠ y₁ ∧ x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ y₃ ∧
      y₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ y₁ ≠ x₃ ∧ y₁ ≠ y₃ ∧
      x₂ ≠ y₂ ∧ x₂ ≠ x₃ ∧ x₂ ≠ y₃ ∧ y₂ ≠ x₃ ∧ y₂ ≠ y₃ ∧ x₃ ≠ y₃ ∧
      ¬ G.Adj x₁ y₁ ∧ ¬ G.Adj x₂ y₂ ∧ ¬ G.Adj x₃ y₃ := by
    rintro ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx1, hy1, hx2, hy2, hx3, hy3,
      hne1, hx1x2, hx1y2, hx1x3, hx1y3, hy1x2, hy1y2, hy1x3, hy1y3,
      hne2, hx2x3, hx2y3, hy2x3, hy2y3, hne3, hna1, hna2, hna3⟩
    let S₁ := (G.neighborFinset x₁ ∩ H) ∩ (G.neighborFinset y₁ ∩ H)
    let S₂ := (G.neighborFinset x₂ ∩ H) ∩ (G.neighborFinset y₂ ∩ H)
    let S₃ := (G.neighborFinset x₃ ∩ H) ∩ (G.neighborFinset y₃ ∩ H)
    have hSi_le : ∀ x ∈ H, ∀ y ∈ H,
        2 * ((4 * Δ) / 5) - (Δ + c) ≤
          ((G.neighborFinset x ∩ H) ∩ (G.neighborFinset y ∩ H)).card := fun x hx y hy => by
      have h1 := Finset.card_union_add_card_inter (G.neighborFinset x ∩ H) (G.neighborFinset y ∩ H)
      have h2 : ((G.neighborFinset x ∩ H) ∪ (G.neighborFinset y ∩ H)).card ≤ H.card :=
        Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hdx := hdeg x hx
      have hdy := hdeg y hy
      omega
    have hS1 : 2 * ((4 * Δ) / 5) - (Δ + c) ≤ S₁.card := hSi_le x₁ hx1 y₁ hy1
    have hS2 : 2 * ((4 * Δ) / 5) - (Δ + c) ≤ S₂.card := hSi_le x₂ hx2 y₂ hy2
    have hS3 : 2 * ((4 * Δ) / 5) - (Δ + c) ≤ S₃.card := hSi_le x₃ hx3 y₃ hy3
    have h12 : S₁.card + S₂.card = (S₁ ∪ S₂).card + (S₁ ∩ S₂).card := by
      rw [Finset.card_union_add_card_inter]
    have h123 : (S₁ ∪ S₂).card + S₃.card = ((S₁ ∪ S₂) ∪ S₃).card + ((S₁ ∪ S₂) ∩ S₃).card := by
      rw [Finset.card_union_add_card_inter]
    have hsub_all : ((S₁ ∪ S₂) ∪ S₃).card ≤ H.card := by
      refine Finset.card_le_card (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) <;>
        exact Finset.inter_subset_left.trans Finset.inter_subset_right
    have hinter_u : ((S₁ ∪ S₂) ∩ S₃).card ≤ (S₁ ∩ S₃).card + (S₂ ∩ S₃).card := by
      have heq : (S₁ ∪ S₂) ∩ S₃ = (S₁ ∩ S₃) ∪ (S₂ ∩ S₃) := Finset.union_inter_distrib_right _ _ _
      rw [heq]; exact Finset.card_union_le _ _
    have hsum_ge : 2 ≤ (S₁ ∩ S₂).card ∨ 2 ≤ (S₁ ∩ S₃).card ∨ 2 ≤ (S₂ ∩ S₃).card := by
      have := M.hΔ; omega
    have runPair : ∀ p₁ q₁ p₂ q₂, p₁ ∈ H → q₁ ∈ H → p₂ ∈ H → q₂ ∈ H →
        p₁ ≠ q₁ → p₁ ≠ p₂ → p₁ ≠ q₂ → q₁ ≠ p₂ → q₁ ≠ q₂ → p₂ ≠ q₂ →
        ¬ G.Adj p₁ q₁ → ¬ G.Adj p₂ q₂ →
        2 ≤ (((G.neighborFinset p₁ ∩ H) ∩ (G.neighborFinset q₁ ∩ H)) ∩
          ((G.neighborFinset p₂ ∩ H) ∩ (G.neighborFinset q₂ ∩ H))).card → False :=
      fun p₁ q₁ p₂ q₂ hp1 hq1 hp2 hq2 hp1q1 hp1p2 hp1q2 hq1p2 hq1q2 hp2q2 hn1 hn2 h2 => by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
          (Nat.lt_of_lt_of_le (by decide) h2)
        have ha1 := (Finset.mem_inter.mp ha).1
        have ha2 := (Finset.mem_inter.mp ha).2
        have hb1 := (Finset.mem_inter.mp hb).1
        have hb2 := (Finset.mem_inter.mp hb).2
        exact color_double_nonadj_elim M H hc6 hc hH_card hdeg a b p₁ q₁ p₂ q₂
          (Finset.mem_inter.mp (Finset.mem_inter.mp ha1).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp hb1).1).2
          hp1 hq1 hp2 hq2 hab ⟨hp1q1, hp1p2, hp1q2, hq1p2, hq1q2, hp2q2⟩ hn1 hn2
          ⟨(mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp ha1).1).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp ha1).2).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp ha2).1).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp ha2).2).1).symm⟩
          ⟨(mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hb1).1).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hb1).2).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hb2).1).1).symm,
           (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hb2).2).1).symm⟩
    rcases hsum_ge with h12_ge | h13_ge | h23_ge
    · exact runPair x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2 hne1 hx1x2 hx1y2 hy1x2 hy1y2 hne2 hna1 hna2 h12_ge
    · exact runPair x₁ y₁ x₃ y₃ hx1 hy1 hx3 hy3 hne1 hx1x3 hx1y3 hy1x3 hy1y3 hne3 hna1 hna3 h13_ge
    · exact runPair x₂ y₂ x₃ y₃ hx2 hy2 hx3 hy3 hne2 hx2x3 hx2y3 hy2x3 hy2y3 hne3 hna2 hna3 h23_ge
  rcases nonclique_has_two_pair_subset G H hno3 with ⟨K0, hK0_sub, hK0_cl, hK0_card⟩
  let cands := H.powerset.filter fun K : Finset V => G.IsClique (K : Set V)
  have hcands_ne : cands.Nonempty := ⟨K0, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hK0_sub, hK0_cl⟩⟩
  obtain ⟨C_max, hC_mem, hC_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have hC_sub : C_max ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
  have hC_cl : G.IsClique (C_max : Set V) := (Finset.mem_filter.mp hC_mem).2
  have hC_ge : H.card - 4 ≤ C_max.card := hK0_card.trans (hC_max K0
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK0_sub, hK0_cl⟩))
  have hH_diff : (H \ C_max).card ≤ 4 := by
    have hs := Finset.card_sdiff_add_card_inter H C_max
    rw [Finset.inter_eq_right.mpr hC_sub] at hs
    omega
  by_cases hdiff0 : (H \ C_max).card = 0
  · left
    have hsub : H ⊆ C_max := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hdiff0)
    have heq : H = C_max := Finset.Subset.antisymm hsub hC_sub
    rwa [heq]
  · by_cases hdiff1 : (H \ C_max).card = 1
    · rcases Finset.card_eq_one.mp hdiff1 with ⟨v_H, hvH_eq⟩
      have hvH_mem : v_H ∈ H \ C_max := by rw [hvH_eq]; exact Finset.mem_singleton_self _
      have hvH_H : v_H ∈ H := (Finset.mem_sdiff.mp hvH_mem).1
      have hvH_nC : v_H ∉ C_max := (Finset.mem_sdiff.mp hvH_mem).2
      have hH_eq : H = insert v_H C_max := by
        ext z
        simp only [Finset.mem_insert]
        constructor
        · intro hz
          by_cases hzC : z ∈ C_max
          · exact Or.inr hzC
          · have : z ∈ H \ C_max := Finset.mem_sdiff.mpr ⟨hz, hzC⟩
            rw [hvH_eq, Finset.mem_singleton] at this
            exact Or.inl this
        · rintro (rfl | hzC); exact hvH_H; exact hC_sub hzC
      have hC_le : C_max.card ≤ Δ - 2 := by
        by_contra hgt
        have hC_ge_Δ1 : Δ - 1 ≤ C_max.card := by omega
        by_cases hΔ_le : Δ ≤ C_max.card
        · obtain ⟨K_Δ, hKΔ_sub, hKΔ_card⟩ := Finset.exists_subset_card_eq hΔ_le
          refine M.hfree K_Δ ((SimpleGraph.isNClique_iff G).mpr ⟨?_, hKΔ_card⟩)
          intro a ha b hb hab; exact hC_cl (hKΔ_sub ha) (hKΔ_sub hb) hab
        · have hcard_eq : C_max.card = Δ - 1 := by omega
          have hle4 := lemma_2_1_part1 M C_max hC_cl hcard_eq v_H hvH_nC
          have hsub_nbr : G.neighborFinset v_H ∩ H ⊆ G.neighborFinset v_H ∩ C_max := fun t ht => by
            have htn := (Finset.mem_inter.mp ht).1
            have htH := (Finset.mem_inter.mp ht).2
            rw [hH_eq] at htH
            rcases Finset.mem_insert.mp htH with rfl | htC
            · exact absurd rfl (G.ne_of_adj ((mem_neighborFinset_iff G).mp htn))
            · exact Finset.mem_inter.mpr ⟨htn, htC⟩
          have hc_le := Finset.card_le_card hsub_nbr
          have hvH_d := hdeg v_H hvH_H
          have := M.hΔ; omega
      exact Or.inr ⟨C_max, v_H, hvH_nC, hC_le, hH_eq, hC_cl⟩
    · exfalso
      have hdiff2 : 2 ≤ (H \ C_max).card := by omega
      obtain ⟨u, hu_diff, v, hv_diff, huv⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (H \ C_max).card)
      have huH : u ∈ H := (Finset.mem_sdiff.mp hu_diff).1
      have hu_nC : u ∉ C_max := (Finset.mem_sdiff.mp hu_diff).2
      have hvH : v ∈ H := (Finset.mem_sdiff.mp hv_diff).1
      have hv_nC : v ∉ C_max := (Finset.mem_sdiff.mp hv_diff).2
      have hmiss : ∀ w ∈ H, w ∉ C_max → ∃ a ∈ C_max, ¬ G.Adj w a := fun w hwH hwC => by
        by_contra hall
        push Not at hall
        have hcl_ins : G.IsClique ((insert w C_max : Finset V) : Set V) :=
          fun p hp q hq hpq => by
            rcases Finset.mem_insert.mp hp with rfl | hpC <;>
              rcases Finset.mem_insert.mp hq with rfl | hqC
            · exact absurd rfl hpq
            · exact hall q hqC
            · exact (hall p hpC).symm
            · exact hC_cl hpC hqC hpq
        have hmem_ins : insert w C_max ∈ cands := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hwH, hC_sub⟩), hcl_ins⟩
        have hle := hC_max (insert w C_max) hmem_ins
        rw [Finset.card_insert_of_notMem hwC] at hle
        omega
      by_cases hpair : ∃ a ∈ C_max, ¬ G.Adj u a ∧ ∃ b ∈ C_max, a ≠ b ∧ ¬ G.Adj v b
      · rcases hpair with ⟨a, haC, hnua, b, hbC, hab, hnvb⟩
        let P₁ : Finset V := {u, a}
        let P₂ : Finset V := {v, b}
        have hP_disj : Disjoint P₁ P₂ := by
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
            rcases Finset.mem_insert.mp hz2 with rfl | hz2'
          · exact huv rfl
          · have : z = b := by simpa using hz2'
            exact hu_nC (this ▸ hbC)
          · have : z = a := by simpa using hz1'
            exact hv_nC (this ▸ haC)
          · have hza : z = a := by simpa using hz1'
            have hzb : z = b := by simpa using hz2'
            exact hab (hza.symm.trans hzb)
        have hP1_card : P₁.card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]
          exact fun h => hu_nC ((Finset.mem_singleton.mp h) ▸ haC)
        have hP2_card : P₂.card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]
          exact fun h => hv_nC ((Finset.mem_singleton.mp h) ▸ hbC)
        have hPC_eq : (P₁ ∪ P₂) ∩ C_max = {a, b} := by
          ext z
          simp only [P₁, P₂, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hzC⟩
            · exact absurd hzC hu_nC
            · exact Or.inl rfl
            · exact absurd hzC hv_nC
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl (Or.inr rfl), haC⟩
            · exact ⟨Or.inr (Or.inr rfl), hbC⟩
        have hPC_card : ((P₁ ∪ P₂) ∩ C_max).card = 2 := by
          rw [hPC_eq, Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hab
        exact extend_4set_elim M H C_max P₁ P₂ hc hH_card hdeg hC_sub hC_cl hH_diff hC_ge hH_ge
          (Finset.union_subset
            (Finset.insert_subset_iff.mpr ⟨huH, Finset.singleton_subset_iff.mpr (hC_sub haC)⟩)
            (Finset.insert_subset_iff.mpr ⟨hvH, Finset.singleton_subset_iff.mpr (hC_sub hbC)⟩))
          hP_disj (by omega) (by omega) (by omega) (by omega) hPC_card
          (fun p hp q hq => by
            rcases Finset.mem_insert.mp hp with rfl | hp' <;>
              rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact G.loopless.irrefl _
            · rw [show q = a from by simpa using hq']; exact hnua
            · rw [show p = a from by simpa using hp']; exact fun h => hnua h.symm
            · have hp_a : p = a := by simpa using hp'
              have hq_a : q = a := by simpa using hq'
              rw [hp_a, hq_a]; exact G.loopless.irrefl _)
          (fun p hp q hq => by
            rcases Finset.mem_insert.mp hp with rfl | hp' <;>
              rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact G.loopless.irrefl _
            · rw [show q = b from by simpa using hq']; exact hnvb
            · rw [show p = b from by simpa using hp']; exact fun h => hnvb h.symm
            · have hp_b : p = b := by simpa using hp'
              have hq_b : q = b := by simpa using hq'
              rw [hp_b, hq_b]; exact G.loopless.irrefl _)
      · rcases hmiss u huH hu_nC with ⟨a, haC, hnua⟩
        have hv_only_a : ∀ b ∈ C_max, b ≠ a → G.Adj v b := fun b hbC hba => by
          by_contra hnv
          exact hpair ⟨a, haC, hnua, b, hbC, hba.symm, hnv⟩
        rcases hmiss v hvH hv_nC with ⟨b, hbC, hnvb⟩
        have hba : b = a := by
          by_contra hne
          exact hnvb (hv_only_a b hbC hne)
        subst hba
        have hu_only_a : ∀ a' ∈ C_max, a' ≠ b → G.Adj u a' := fun a' ha' hne => by
          by_contra hnu
          exact hpair ⟨a', ha', hnu, b, hbC, hne, hnvb⟩
        have hnuv : ¬ G.Adj u v := by
          intro hadj
          have hcl_ins : G.IsClique ((insert u (insert v (C_max.erase b)) : Finset V) : Set V) :=
            fun p hp q hq hpq => by
              rcases Finset.mem_insert.mp hp with rfl | hp1 <;>
                rcases Finset.mem_insert.mp hq with rfl | hq1
              · exact absurd rfl hpq
              · rcases Finset.mem_insert.mp hq1 with rfl | hq2
                · exact hadj
                · exact hu_only_a q (Finset.mem_erase.mp hq2).2 (Finset.mem_erase.mp hq2).1
              · rcases Finset.mem_insert.mp hp1 with rfl | hp2
                · exact hadj.symm
                · exact (hu_only_a p (Finset.mem_erase.mp hp2).2
                    (Finset.mem_erase.mp hp2).1).symm
              · rcases Finset.mem_insert.mp hp1 with rfl | hp2 <;>
                  rcases Finset.mem_insert.mp hq1 with rfl | hq2
                · exact absurd rfl hpq
                · exact hv_only_a q (Finset.mem_erase.mp hq2).2 (Finset.mem_erase.mp hq2).1
                · exact (hv_only_a p (Finset.mem_erase.mp hp2).2
                    (Finset.mem_erase.mp hp2).1).symm
                · exact hC_cl (Finset.mem_erase.mp hp2).2 (Finset.mem_erase.mp hq2).2 hpq
          have hsub_ins : insert u (insert v (C_max.erase b)) ⊆ H :=
            Finset.insert_subset_iff.mpr ⟨huH, Finset.insert_subset_iff.mpr
              ⟨hvH, (Finset.erase_subset _ _).trans hC_sub⟩⟩
          have hle := hC_max _ (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hsub_ins, hcl_ins⟩)
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_erase_of_mem hbC] at hle
          · omega
          · intro h; exact hv_nC (Finset.mem_erase.mp h).2
          · intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact huv h1
            · exact hu_nC (Finset.mem_erase.mp h2).2
        have ha2_ex : (C_max.erase b).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hbC]
          have := M.hΔ; omega
        rcases ha2_ex with ⟨a₂, ha2_mem⟩
        have ha2_ne : a₂ ≠ b := (Finset.mem_erase.mp ha2_mem).1
        have ha2C : a₂ ∈ C_max := (Finset.mem_erase.mp ha2_mem).2
        let P₁ : Finset V := {u, v, b}
        let P₂ : Finset V := {a₂}
        have hP_disj : Disjoint P₁ P₂ := by
          refine Finset.disjoint_right.mpr fun z hz2 hz1 => ?_
          have hza2 : z = a₂ := by simpa [P₂] using hz2
          subst hza2
          simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact hu_nC ha2C
          · exact hv_nC ha2C
          · exact ha2_ne rfl
        have hP1_card : P₁.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact fun h => hv_nC ((Finset.mem_singleton.mp h) ▸ hbC)
          · intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact huv h1
            · exact hu_nC ((Finset.mem_singleton.mp h2) ▸ hbC)
        have hP2_card : P₂.card = 1 := Finset.card_singleton a₂
        have hPC_eq : (P₁ ∪ P₂) ∩ C_max = {b, a₂} := by
          ext z
          simp only [P₁, P₂, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl | rfl) | rfl, hzC⟩
            · exact absurd hzC hu_nC
            · exact absurd hzC hv_nC
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl (Or.inr (Or.inr rfl)), hbC⟩
            · exact ⟨Or.inr rfl, ha2C⟩
        have hPC_card : ((P₁ ∪ P₂) ∩ C_max).card = 2 := by
          rw [hPC_eq, Finset.card_insert_of_notMem, Finset.card_singleton]
          simpa using ha2_ne.symm
        exact extend_4set_elim M H C_max P₁ P₂ hc hH_card hdeg hC_sub hC_cl hH_diff hC_ge hH_ge
          (Finset.union_subset (Finset.insert_subset_iff.mpr ⟨huH, Finset.insert_subset_iff.mpr
            ⟨hvH, Finset.singleton_subset_iff.mpr (hC_sub hbC)⟩⟩)
            (Finset.singleton_subset_iff.mpr (hC_sub ha2C)))
          hP_disj (by omega) (by omega) (by omega) (by omega) hPC_card
          (fun p hp q hq => by
            simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hp hq
            rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
            · exact G.loopless.irrefl _
            · exact hnuv
            · exact hnua
            · exact fun h => hnuv h.symm
            · exact G.loopless.irrefl _
            · exact hnvb
            · exact fun h => hnua h.symm
            · exact fun h => hnvb h.symm
            · exact G.loopless.irrefl _)
          (fun p hp q hq => by
            have hp' : p = a₂ := by simpa [P₂] using hp
            have hq' : q = a₂ := by simpa [P₂] using hq
            subst hp'; subst hq'; exact G.loopless.irrefl _)

def bigCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset (Finset V) :=
  by
    classical
    exact (Finset.univ : Finset (Finset V)).filter fun C =>
      G.IsClique (C : Set V) ∧ (4 * Δ) / 5 + 1 ≤ C.card ∧
        ∀ v ∉ C, ¬ G.IsClique ((insert v C : Finset V) : Set V)

lemma extend_to_max_clique {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (K : Finset V) (hK_cl : G.IsClique (K : Set V))
    (hK_card : (4 * Δ) / 5 + 1 ≤ K.card) :
    ∃ K' ∈ bigCliques G Δ, K ⊆ K' := by
  classical
  have haux : ∀ n : ℕ, ∀ C : Finset V, Fintype.card V - C.card ≤ n →
      G.IsClique (C : Set V) → (4 * Δ) / 5 + 1 ≤ C.card →
      ∃ C' ∈ bigCliques G Δ, C ⊆ C' := by
    intro n
    induction n with
    | zero =>
      intro C hle hC_cl hC_card
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_cl, hC_card, fun v hv _ => by
        have hc := Finset.card_le_univ (insert v C)
        rw [Finset.card_insert_of_notMem hv] at hc
        omega⟩, Subset.rfl⟩
    | succ n ih =>
      intro C hle hC_cl hC_card
      by_cases hmax : ∀ v ∉ C, ¬ G.IsClique ((insert v C : Finset V) : Set V)
      · exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_cl, hC_card, hmax⟩, Subset.rfl⟩
      · push Not at hmax
        rcases hmax with ⟨v, hv_nC, hv_cl⟩
        have hle' : Fintype.card V - (insert v C).card ≤ n := by
          rw [Finset.card_insert_of_notMem hv_nC]
          have hc := Finset.card_le_univ (insert v C)
          rw [Finset.card_insert_of_notMem hv_nC] at hc
          omega
        rcases ih (insert v C) hle' hv_cl
            (by rw [Finset.card_insert_of_notMem hv_nC]; omega) with ⟨C', hC'm, hC's⟩
        exact ⟨C', hC'm, (Finset.subset_insert v C).trans hC's⟩
  exact haux (Fintype.card V - K.card) K le_rfl hK_cl hK_card

lemma near_clique_max_cliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K C : Finset V} {u : V} (hu_nK : u ∉ K)
    (hK_cl : G.IsClique (K : Set V)) (hC_sub : C ⊆ insert u K)
    (hC_cl : G.IsClique (C : Set V))
    (hC_max : ∀ v ∉ C, ¬ G.IsClique ((insert v C : Finset V) : Set V)) :
    C = K ∨ C = insert u (G.neighborFinset u ∩ K) := by
  by_cases huC : u ∈ C
  · right
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter, mem_neighborFinset_iff]
    constructor
    · intro hzC
      by_cases hzu : z = u
      · exact Or.inl hzu
      · right
        have hzK : z ∈ K := by
          rcases Finset.mem_insert.mp (hC_sub hzC) with rfl | hzK
          · exact absurd rfl hzu
          · exact hzK
        exact ⟨hC_cl huC hzC (fun h => hzu h.symm), hzK⟩
    · rintro (rfl | ⟨hadj, hzK⟩)
      · exact huC
      · by_contra hznC
        apply hC_max z hznC
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haC <;>
          rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp (hC_sub hbC) with rfl | hbK
          · exact hadj.symm
          · exact hK_cl hzK hbK (fun h => hznC (h ▸ hbC))
        · rcases Finset.mem_insert.mp (hC_sub haC) with rfl | haK
          · exact hadj
          · exact hK_cl haK hzK (fun h => hznC (h.symm ▸ haC))
        · exact hC_cl haC hbC hab
  · left
    have hsubK : C ⊆ K := fun z hz => by
      rcases Finset.mem_insert.mp (hC_sub hz) with rfl | hzK
      · exact absurd hz huC
      · exact hzK
    refine Finset.Subset.antisymm hsubK fun z hzK => ?_
    by_contra hznC
    apply hC_max z hznC
    intro a ha b hb hab
    exact hK_cl (by rcases Finset.mem_insert.mp ha with rfl | haC; exact hzK; exact hsubK haC)
      (by rcases Finset.mem_insert.mp hb with rfl | hbC; exact hzK; exact hsubK hbC) hab

lemma corollary_2_4 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) :
    (∀ C₁ ∈ bigCliques G Δ, ∀ C₂ ∈ bigCliques G Δ,
      C₁ ≠ C₂ → (C₁ ∩ C₂).Nonempty → C₁.card ≤ C₂.card → (C₁ \ C₂).card ≤ 1) ∧
    (∀ C ∈ bigCliques G Δ, ∀ D ∈ bigCliques G Δ, ∀ E ∈ bigCliques G Δ,
      C ≠ D → C ≠ E → D ≠ E → (C ∩ D).Nonempty → (C ∩ E).Nonempty → False) := by
  classical
  have hmem_spec : ∀ C ∈ bigCliques G Δ,
      G.IsClique (C : Set V) ∧ (4 * Δ) / 5 + 1 ≤ C.card ∧
        ∀ v ∉ C, ¬ G.IsClique ((insert v C : Finset V) : Set V) := fun C hC =>
    (Finset.mem_filter.mp hC).2
  have hpair : ∀ C₁ ∈ bigCliques G Δ, ∀ C₂ ∈ bigCliques G Δ,
      C₁ ≠ C₂ → (C₁ ∩ C₂).Nonempty →
      ∃ K : Finset V, ∃ u : V, u ∉ K ∧ K.card ≤ Δ - 2 ∧ C₁ ∪ C₂ = insert u K ∧
        G.IsClique (K : Set V) := fun C₁ hC1 C₂ hC2 hne hinter => by
    obtain ⟨z, hz⟩ := hinter
    have hz1 := (Finset.mem_inter.mp hz).1
    have hz2 := (Finset.mem_inter.mp hz).2
    have hH_card : (C₁ ∪ C₂).card ≤ Δ + 6 := by
      have hsub : (C₁ ∪ C₂).erase z ⊆ G.neighborFinset z := fun w hw => by
        refine (mem_neighborFinset_iff G).mpr ?_
        have hne_z := (Finset.mem_erase.mp hw).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hw).2 with hw1 | hw2
        · exact (hmem_spec C₁ hC1).1 hz1 hw1 hne_z.symm
        · exact (hmem_spec C₂ hC2).1 hz2 hw2 hne_z.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hz1),
        G.card_neighborFinset_eq_degree] at hc
      have hd := (G.degree_le_maxDegree z).trans M.hmax
      omega
    have hH_deg : ∀ v ∈ C₁ ∪ C₂, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ (C₁ ∪ C₂)).card :=
      fun v hv => by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have hsub : C₁.erase v ⊆ G.neighborFinset v ∩ (C₁ ∪ C₂) := fun w hw =>
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
              ((hmem_spec C₁ hC1).1 hv1 (Finset.mem_erase.mp hw).2
                (Finset.mem_erase.mp hw).1.symm),
              Finset.mem_union_left _ (Finset.mem_erase.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv1] at hc
          have h1 := (hmem_spec C₁ hC1).2.1
          omega
        · have hsub : C₂.erase v ⊆ G.neighborFinset v ∩ (C₁ ∪ C₂) := fun w hw =>
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
              ((hmem_spec C₂ hC2).1 hv2 (Finset.mem_erase.mp hw).2
                (Finset.mem_erase.mp hw).1.symm),
              Finset.mem_union_right _ (Finset.mem_erase.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv2] at hc
          have h2 := (hmem_spec C₂ hC2).2.1
          omega
    rcases lemma_2_3 M (C₁ ∪ C₂) (c := 6) le_rfl (by have := M.hΔ; omega) hH_card hH_deg with
      hcl | ⟨K, u, hu_nK, hK_le, hHK_eq, hK_cl⟩
    · exfalso
      by_cases hsub12 : C₂ ⊆ C₁
      · by_cases hsub21 : C₁ ⊆ C₂
        · exact hne (Finset.Subset.antisymm hsub21 hsub12)
        · obtain ⟨w, hw1, hnw2⟩ := Finset.not_subset.mp hsub21
          exact (hmem_spec C₂ hC2).2.2 w hnw2 fun a ha b hb hab =>
            hcl (by rcases Finset.mem_insert.mp ha with rfl | ha2
                    · exact Finset.mem_union_left _ hw1
                    · exact Finset.mem_union_right _ ha2)
                (by rcases Finset.mem_insert.mp hb with rfl | hb2
                    · exact Finset.mem_union_left _ hw1
                    · exact Finset.mem_union_right _ hb2) hab
      · obtain ⟨w, hw2, hnw1⟩ := Finset.not_subset.mp hsub12
        exact (hmem_spec C₁ hC1).2.2 w hnw1 fun a ha b hb hab =>
          hcl (by rcases Finset.mem_insert.mp ha with rfl | ha1
                  · exact Finset.mem_union_right _ hw2
                  · exact Finset.mem_union_left _ ha1)
              (by rcases Finset.mem_insert.mp hb with rfl | hb1
                  · exact Finset.mem_union_right _ hw2
                  · exact Finset.mem_union_left _ hb1) hab
    · exact ⟨K, u, hu_nK, hK_le, hHK_eq, hK_cl⟩
  refine ⟨?_, ?_⟩
  · intro C₁ hC1 C₂ hC2 hne hinter hle
    rcases hpair C₁ hC1 C₂ hC2 hne hinter with ⟨K, u, hu_nK, _, hHK_eq, hK_cl⟩
    have hc1_sub : C₁ ⊆ insert u K := hHK_eq ▸ Finset.subset_union_left
    have hc2_sub : C₂ ⊆ insert u K := hHK_eq ▸ Finset.subset_union_right
    have hc1 := near_clique_max_cliques G hu_nK hK_cl hc1_sub
      (hmem_spec C₁ hC1).1 (hmem_spec C₁ hC1).2.2
    have hc2 := near_clique_max_cliques G hu_nK hK_cl hc2_sub
      (hmem_spec C₂ hC2).1 (hmem_spec C₂ hC2).2.2
    rcases hc1 with hC1 | hC1 <;> rcases hc2 with hC2 | hC2
    · exact absurd (hC1.trans hC2.symm) hne
    · rw [hC1, hC2] at hle ⊢
      have hsub : K \ insert u (G.neighborFinset u ∩ K) ⊆ K \ (G.neighborFinset u ∩ K) :=
        Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
      have hc := Finset.card_le_card hsub
      have hsu := Finset.card_sdiff_add_card_inter K (G.neighborFinset u ∩ K)
      rw [Finset.inter_eq_right.mpr Finset.inter_subset_right] at hsu
      have hu_not_in : u ∉ G.neighborFinset u ∩ K := fun h => hu_nK (Finset.mem_inter.mp h).2
      rw [Finset.card_insert_of_notMem hu_not_in] at hle
      omega
    · rw [hC1, hC2]
      have hsub : insert u (G.neighborFinset u ∩ K) \ K ⊆ {u} := fun z hz => by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hz).1 with rfl | hz2
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_inter.mp hz2).2 (Finset.mem_sdiff.mp hz).2
      exact (Finset.card_le_card hsub).trans (by simp)
    · exact absurd (hC1.trans hC2.symm) hne
  · intro C hC D hD E hE hCD hCE hDE hinterD hinterE
    have hinter_ge : ∀ P ∈ bigCliques G Δ, ∀ Q ∈ bigCliques G Δ, (P ∩ Q).Nonempty →
        (3 * Δ) / 5 - 2 ≤ (P ∩ Q).card := fun P hP Q hQ ⟨z, hz⟩ => by
      have hzP := (Finset.mem_inter.mp hz).1
      have hzQ := (Finset.mem_inter.mp hz).2
      have hPQ_card : (P ∪ Q).card ≤ Δ + 1 := by
        have hsub : (P ∪ Q).erase z ⊆ G.neighborFinset z := fun w hw => by
          refine (mem_neighborFinset_iff G).mpr ?_
          have hne_z := (Finset.mem_erase.mp hw).1
          rcases Finset.mem_union.mp (Finset.mem_erase.mp hw).2 with hwP | hwQ
          · exact (hmem_spec P hP).1 hzP hwP hne_z.symm
          · exact (hmem_spec Q hQ).1 hzQ hwQ hne_z.symm
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hzP),
          G.card_neighborFinset_eq_degree] at hc
        have hd := (G.degree_le_maxDegree z).trans M.hmax
        omega
      have hu := Finset.card_union_add_card_inter P Q
      have hp := (hmem_spec P hP).2.1
      have hq := (hmem_spec Q hQ).2.1
      omega
    have hCD_ge := hinter_ge C hC D hD hinterD
    have hCE_ge := hinter_ge C hC E hE hinterE
    have h3_ne : ((C ∩ D) ∩ (C ∩ E)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter (C ∩ D) (C ∩ E)
      have h2 : ((C ∩ D) ∪ (C ∩ E)).card ≤ C.card := Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hC_le : C.card ≤ Δ := by
        by_contra hgt
        have hC_ge : Δ + 1 ≤ C.card := by omega
        obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
        exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
          ⟨fun a ha b hb hab => (hmem_spec C hC).1 (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
      have := M.hΔ; omega
    obtain ⟨z, hz3⟩ := h3_ne
    have hzC := (Finset.mem_inter.mp (Finset.mem_inter.mp hz3).1).1
    have hzD := (Finset.mem_inter.mp (Finset.mem_inter.mp hz3).1).2
    have hzE := (Finset.mem_inter.mp (Finset.mem_inter.mp hz3).2).2
    let H := C ∪ D ∪ E
    have hH_card : H.card ≤ Δ + 6 := by
      have hzH : z ∈ H := Finset.mem_union_left _ (Finset.mem_union_left _ hzC)
      have hsub : H.erase z ⊆ G.neighborFinset z := fun w hw => by
        refine (mem_neighborFinset_iff G).mpr ?_
        have hne_z := (Finset.mem_erase.mp hw).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hw).2 with hwCD | hwE
        · rcases Finset.mem_union.mp hwCD with hwC | hwD
          · exact (hmem_spec C hC).1 hzC hwC hne_z.symm
          · exact (hmem_spec D hD).1 hzD hwD hne_z.symm
        · exact (hmem_spec E hE).1 hzE hwE hne_z.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hzH, G.card_neighborFinset_eq_degree] at hc
      have hd := (G.degree_le_maxDegree z).trans M.hmax
      omega
    have hH_deg : ∀ v ∈ H, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ H).card := fun v hv => by
      have h1_deg : ∀ P ∈ bigCliques G Δ, v ∈ P → P ⊆ H →
          (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ H).card := fun P hP hvP hPH => by
        have hsub : P.erase v ⊆ G.neighborFinset v ∩ H := fun w hw =>
          Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
            ((hmem_spec P hP).1 hvP (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm),
            hPH (Finset.mem_erase.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvP] at hc
        have := (hmem_spec P hP).2.1
        omega
      rcases Finset.mem_union.mp hv with hvCD | hvE
      · rcases Finset.mem_union.mp hvCD with hvC | hvD
        · exact h1_deg C hC hvC (Finset.subset_union_left.trans Finset.subset_union_left)
        · exact h1_deg D hD hvD (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact h1_deg E hE hvE Finset.subset_union_right
    rcases lemma_2_3 M H (c := 6) le_rfl (by have := M.hΔ; omega) hH_card hH_deg with
      hcl | ⟨K, u, hu_nK, _, hHK_eq, hK_cl⟩
    · have hC_sub_H : C ⊆ H := Finset.subset_union_left.trans Finset.subset_union_left
      have hD_sub_H : D ⊆ H := Finset.subset_union_right.trans Finset.subset_union_left
      by_cases hDC : D ⊆ C
      · by_cases hCD' : C ⊆ D
        · exact hCD (Finset.Subset.antisymm hCD' hDC)
        · obtain ⟨w, hwC, hnwD⟩ := Finset.not_subset.mp hCD'
          exact (hmem_spec D hD).2.2 w hnwD fun a ha b hb hab =>
            hcl (by rcases Finset.mem_insert.mp ha with rfl | haD
                    · exact hC_sub_H hwC
                    · exact hD_sub_H haD)
                (by rcases Finset.mem_insert.mp hb with rfl | hbD
                    · exact hC_sub_H hwC
                    · exact hD_sub_H hbD) hab
      · obtain ⟨w, hwD, hnwC⟩ := Finset.not_subset.mp hDC
        exact (hmem_spec C hC).2.2 w hnwC fun a ha b hb hab =>
          hcl (by rcases Finset.mem_insert.mp ha with rfl | haC
                  · exact hD_sub_H hwD
                  · exact hC_sub_H haC)
              (by rcases Finset.mem_insert.mp hb with rfl | hbC
                  · exact hD_sub_H hwD
                  · exact hC_sub_H hbC) hab
    · have hC_sub : C ⊆ insert u K :=
        hHK_eq ▸ (Finset.subset_union_left.trans Finset.subset_union_left)
      have hD_sub : D ⊆ insert u K :=
        hHK_eq ▸ (Finset.subset_union_right.trans Finset.subset_union_left)
      have hE_sub : E ⊆ insert u K := hHK_eq ▸ Finset.subset_union_right
      have hcC := near_clique_max_cliques G hu_nK hK_cl hC_sub
        (hmem_spec C hC).1 (hmem_spec C hC).2.2
      have hcD := near_clique_max_cliques G hu_nK hK_cl hD_sub
        (hmem_spec D hD).1 (hmem_spec D hD).2.2
      have hcE := near_clique_max_cliques G hu_nK hK_cl hE_sub
        (hmem_spec E hE).1 (hmem_spec E hE).2.2
      rcases hcC with hC1 | hC2 <;> rcases hcD with hD1 | hD2 <;> rcases hcE with hE1 | hE2
      · exact hCD (hC1.trans hD1.symm)
      · exact hCD (hC1.trans hD1.symm)
      · exact hCE (hC1.trans hE1.symm)
      · exact hDE (hD2.trans hE2.symm)
      · exact hDE (hD1.trans hE1.symm)
      · exact hCE (hC2.trans hE2.symm)
      · exact hCD (hC2.trans hD2.symm)
      · exact hCD (hC2.trans hD2.symm)

def isoCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset (Finset V) :=
  by
    classical
    exact (bigCliques G Δ).filter fun C =>
      ∀ D ∈ bigCliques G Δ, D ≠ C → Disjoint C D

def nearSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset (Finset V) :=
  by
    classical
    exact (((bigCliques G Δ).product (bigCliques G Δ)).filter fun p =>
      p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty).image fun p => p.1 ∪ p.2

def L_verts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset V :=
  by
    classical
    exact Finset.univ \ (isoCliques G Δ ∪ nearSets G Δ).biUnion id

def domCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset (Finset V) :=
  by
    classical
    exact (bigCliques G Δ).filter fun C =>
      (∀ D ∈ bigCliques G Δ, D ≠ C → Disjoint C D) ∨
      ∃ C₂ ∈ bigCliques G Δ, C₂ ≠ C ∧ (C₂ ∩ C).Nonempty ∧ (C₂ \ C).card ≤ 1

lemma partition_blocks_spec {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) :
    (∀ S ∈ nearSets G Δ, ∃ C ∈ domCliques G Δ, ∃ u : V,
      u ∉ C ∧ S = insert u C ∧ (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ C).card) ∧
    (∀ S₁ ∈ isoCliques G Δ ∪ nearSets G Δ, ∀ S₂ ∈ isoCliques G Δ ∪ nearSets G Δ,
      S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
    (∀ v : V, v ∈ (isoCliques G Δ ∪ nearSets G Δ).biUnion id ↔
      ∃ C ∈ bigCliques G Δ, v ∈ C) := by
  classical
  have hcor := corollary_2_4 M
  have hmem_spec : ∀ C ∈ bigCliques G Δ,
      G.IsClique (C : Set V) ∧ (4 * Δ) / 5 + 1 ≤ C.card ∧
        ∀ v ∉ C, ¬ G.IsClique ((insert v C : Finset V) : Set V) := fun C hC =>
    (Finset.mem_filter.mp hC).2
  have hnear_ord : ∀ C ∈ bigCliques G Δ, ∀ D ∈ bigCliques G Δ,
      C ≠ D → (C ∩ D).Nonempty → C.card ≤ D.card →
      ∃ K ∈ domCliques G Δ, ∃ u : V, u ∉ K ∧ C ∪ D = insert u K ∧
        (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ K).card := fun C hC D hD hCD hinter hle => by
    obtain ⟨z, hz⟩ := hinter
    have hzC := (Finset.mem_inter.mp hz).1
    have hzD := (Finset.mem_inter.mp hz).2
    have hH_card : (C ∪ D).card ≤ Δ + 6 := by
      have hzCD : z ∈ C ∪ D := Finset.mem_union_left _ hzC
      have hsub : (C ∪ D).erase z ⊆ G.neighborFinset z := fun w hw => by
        refine (mem_neighborFinset_iff G).mpr ?_
        have hne_z := (Finset.mem_erase.mp hw).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hw).2 with hwC | hwD
        · exact (hmem_spec C hC).1 hzC hwC hne_z.symm
        · exact (hmem_spec D hD).1 hzD hwD hne_z.symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hzCD, G.card_neighborFinset_eq_degree] at hc
      have hd := (G.degree_le_maxDegree z).trans M.hmax
      omega
    have hH_deg : ∀ v ∈ C ∪ D, (4 * Δ) / 5 ≤ (G.neighborFinset v ∩ (C ∪ D)).card :=
      fun v hv => by
        rcases Finset.mem_union.mp hv with hvC | hvD
        · have hsub : C.erase v ⊆ G.neighborFinset v ∩ (C ∪ D) := fun w hw =>
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
              ((hmem_spec C hC).1 hvC (Finset.mem_erase.mp hw).2
                (Finset.mem_erase.mp hw).1.symm),
              Finset.mem_union_left _ (Finset.mem_erase.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hvC] at hc
          have := (hmem_spec C hC).2.1
          omega
        · have hsub : D.erase v ⊆ G.neighborFinset v ∩ (C ∪ D) := fun w hw =>
            Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
              ((hmem_spec D hD).1 hvD (Finset.mem_erase.mp hw).2
                (Finset.mem_erase.mp hw).1.symm),
              Finset.mem_union_right _ (Finset.mem_erase.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hvD] at hc
          have := (hmem_spec D hD).2.1
          omega
    rcases lemma_2_3 M (C ∪ D) (c := 6) le_rfl (by have := M.hΔ; omega) hH_card hH_deg with
      hcl | ⟨K, u, hu_nK, _, hHK_eq, hK_cl⟩
    · exfalso
      obtain ⟨w, hwD, hnwC⟩ := Finset.not_subset.mp fun hsub =>
        hCD (Finset.eq_of_subset_of_card_le hsub hle).symm
      exact (hmem_spec C hC).2.2 w hnwC fun a ha b hb hab =>
        hcl (by rcases Finset.mem_insert.mp ha with rfl | haC
                · exact Finset.mem_union_right _ hwD
                · exact Finset.mem_union_left _ haC)
            (by rcases Finset.mem_insert.mp hb with rfl | hbC
                · exact Finset.mem_union_right _ hwD
                · exact Finset.mem_union_left _ hbC) hab
    · have hC_sub : C ⊆ insert u K := hHK_eq ▸ Finset.subset_union_left
      have hD_sub : D ⊆ insert u K := hHK_eq ▸ Finset.subset_union_right
      have hcC := near_clique_max_cliques G hu_nK hK_cl hC_sub
        (hmem_spec C hC).1 (hmem_spec C hC).2.2
      have hcD := near_clique_max_cliques G hu_nK hK_cl hD_sub
        (hmem_spec D hD).1 (hmem_spec D hD).2.2
      rcases hcC with hC_eq | hC_eq <;> rcases hcD with hD_eq | hD_eq
      · exact absurd (hC_eq.trans hD_eq.symm) hCD
      · have hDC_diff : (D \ C).card ≤ 1 := by
          have hsub1 : D \ C ⊆ {u} := fun w hw => by
            have hw1 : w ∈ insert u K := hD_sub (Finset.mem_sdiff.mp hw).1
            rw [← hC_eq] at hw1
            rcases Finset.mem_insert.mp hw1 with rfl | hwC
            · exact Finset.mem_singleton_self _
            · exact absurd hwC (Finset.mem_sdiff.mp hw).2
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hC_dom : C ∈ domCliques G Δ := Finset.mem_filter.mpr ⟨hC, Or.inr
          ⟨D, hD, hCD.symm, ⟨z, Finset.mem_inter.mpr ⟨hzD, hzC⟩⟩, hDC_diff⟩⟩
        refine ⟨C, hC_dom, u, hC_eq ▸ hu_nK, hC_eq ▸ hHK_eq, ?_⟩
        have hD_card := (hmem_spec D hD).2.1
        rw [hD_eq, ← hC_eq] at hD_card
        have hu_n_nbr : u ∉ G.neighborFinset u ∩ C := fun h =>
          (hC_eq ▸ hu_nK) (Finset.mem_inter.mp h).2
        rw [Finset.card_insert_of_notMem hu_n_nbr] at hD_card
        omega
      · have hCD_diff : (C \ D).card ≤ 1 := by
          have hsub1 : C \ D ⊆ {u} := fun w hw => by
            have hw1 : w ∈ insert u K := hC_sub (Finset.mem_sdiff.mp hw).1
            rw [← hD_eq] at hw1
            rcases Finset.mem_insert.mp hw1 with rfl | hwD
            · exact Finset.mem_singleton_self _
            · exact absurd hwD (Finset.mem_sdiff.mp hw).2
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hD_dom : D ∈ domCliques G Δ := Finset.mem_filter.mpr ⟨hD, Or.inr
          ⟨C, hC, hCD, ⟨z, Finset.mem_inter.mpr ⟨hzC, hzD⟩⟩, hCD_diff⟩⟩
        refine ⟨D, hD_dom, u, hD_eq ▸ hu_nK, hD_eq ▸ hHK_eq, ?_⟩
        have hC_card := (hmem_spec C hC).2.1
        rw [hC_eq, ← hD_eq] at hC_card
        have hu_n_nbr : u ∉ G.neighborFinset u ∩ D := fun h =>
          (hD_eq ▸ hu_nK) (Finset.mem_inter.mp h).2
        rw [Finset.card_insert_of_notMem hu_n_nbr] at hC_card
        omega
      · exact absurd (hC_eq.trans hD_eq.symm) hCD
  have hnear_pair : ∀ C ∈ bigCliques G Δ, ∀ D ∈ bigCliques G Δ,
      C ≠ D → (C ∩ D).Nonempty →
      ∃ K ∈ domCliques G Δ, ∃ u : V, u ∉ K ∧ C ∪ D = insert u K ∧
        (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ K).card := fun C hC D hD hCD hinter => by
    rcases le_total C.card D.card with hle | hle
    · exact hnear_ord C hC D hD hCD hinter hle
    · rw [Finset.union_comm]
      exact hnear_ord D hD C hC hCD.symm (by rw [Finset.inter_comm]; exact hinter) hle
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨C, D⟩, hCD_mem, hS_eq⟩
    have hCD_big := Finset.mem_product.mp (Finset.mem_filter.mp hCD_mem).1
    have hne := (Finset.mem_filter.mp hCD_mem).2.1
    have hinter := (Finset.mem_filter.mp hCD_mem).2.2
    rw [← hS_eq]
    exact hnear_pair C hCD_big.1 D hCD_big.2 hne hinter
  · intro S₁ hS1 S₂ hS2 hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    have hdecompose : ∀ S ∈ isoCliques G Δ ∪ nearSets G Δ, z ∈ S →
        (∃ C ∈ isoCliques G Δ, S = C ∧ z ∈ C) ∨
        (∃ P P' : Finset V, P ∈ bigCliques G Δ ∧ P' ∈ bigCliques G Δ ∧
          P ≠ P' ∧ (P ∩ P').Nonempty ∧ z ∈ P ∧ S = P ∪ P') := fun S hS hzS => by
      rcases Finset.mem_union.mp hS with hI | hN
      · exact Or.inl ⟨S, hI, rfl, hzS⟩
      · rcases Finset.mem_image.mp hN with ⟨⟨A, B⟩, hAB, hS_eq⟩
        have hAB_b := Finset.mem_product.mp (Finset.mem_filter.mp hAB).1
        have hAB_n := (Finset.mem_filter.mp hAB).2.1
        have hAB_i := (Finset.mem_filter.mp hAB).2.2
        have hzAB : z ∈ A ∪ B := hS_eq.symm ▸ hzS
        rcases Finset.mem_union.mp hzAB with hzA | hzB
        · exact Or.inr ⟨A, B, hAB_b.1, hAB_b.2, hAB_n, hAB_i, hzA, hS_eq.symm⟩
        · exact Or.inr ⟨B, A, hAB_b.2, hAB_b.1, hAB_n.symm,
            by rw [Finset.inter_comm]; exact hAB_i, hzB, by rw [← hS_eq, Finset.union_comm]⟩
    rcases hdecompose S₁ hS1 hz1 with ⟨C₁, hI1, hS1_eq, hzC1⟩ |
        ⟨P, P', hP, hP', hPP', hPi, hzP, hS1_eq⟩ <;>
      rcases hdecompose S₂ hS2 hz2 with ⟨C₂, hI2, hS2_eq, hzC2⟩ |
        ⟨Q, Q', hQ, hQ', hQQ', hQi, hzQ, hS2_eq⟩
    · have hC2_b := (Finset.mem_filter.mp hI2).1
      exact Finset.disjoint_left.mp
        ((Finset.mem_filter.mp hI1).2 C₂ hC2_b
          (fun h => hne (hS1_eq.trans (h.symm.trans hS2_eq.symm))))
        hzC1 hzC2
    · have hdisj := (Finset.mem_filter.mp hI1).2
      by_cases hC1Q : C₁ = Q
      · subst hC1Q
        obtain ⟨w, hw⟩ := hQi
        exact Finset.disjoint_left.mp (hdisj Q' hQ' hQQ'.symm)
          (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
      · exact Finset.disjoint_left.mp (hdisj Q hQ (fun h => hC1Q h.symm)) hzC1 hzQ
    · have hdisj := (Finset.mem_filter.mp hI2).2
      by_cases hC2P : C₂ = P
      · subst hC2P
        obtain ⟨w, hw⟩ := hPi
        exact Finset.disjoint_left.mp (hdisj P' hP' hPP'.symm)
          (Finset.mem_inter.mp hw).1 (Finset.mem_inter.mp hw).2
      · exact Finset.disjoint_left.mp (hdisj P hP (fun h => hC2P h.symm)) hzC2 hzP
    · by_cases hPQ : P = Q
      · subst hPQ
        by_cases hPQ' : P' = Q'
        · subst hPQ'
          exact hne (hS1_eq.trans hS2_eq.symm)
        · exact hcor.2 P hP P' hP' Q' hQ' hPP' hQQ' hPQ' hPi hQi
      · have hinterPQ : (P ∩ Q).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hzP, hzQ⟩⟩
        by_cases hP'Q : P' = Q
        · subst hP'Q
          by_cases hPQ' : P = Q'
          · rw [hS1_eq, hS2_eq, hPQ', Finset.union_comm] at hne
            exact hne rfl
          · exact hcor.2 P' hP' P hP Q' hQ' hPP'.symm hQQ' hPQ'
              (by rw [Finset.inter_comm]; exact hPi) hQi
        · exact hcor.2 P hP P' hP' Q hQ hPP' hPQ hP'Q hPi hinterPQ
  · intro v
    simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨S, hI | hN, hvS⟩
      · exact ⟨S, (Finset.mem_filter.mp hI).1, hvS⟩
      · rcases Finset.mem_image.mp hN with ⟨⟨A, B⟩, hAB, hS_eq⟩
        have hAB_b := Finset.mem_product.mp (Finset.mem_filter.mp hAB).1
        have hvAB : v ∈ A ∪ B := hS_eq.symm ▸ hvS
        rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact ⟨A, hAB_b.1, hvA⟩
        · exact ⟨B, hAB_b.2, hvB⟩
    · rintro ⟨C, hC, hvC⟩
      by_cases hiso : ∀ D ∈ bigCliques G Δ, D ≠ C → Disjoint C D
      · exact ⟨C, Or.inl (Finset.mem_filter.mpr ⟨hC, hiso⟩), hvC⟩
      · push Not at hiso
        rcases hiso with ⟨D, hD, hDC, hnd⟩
        have hinter := Finset.not_disjoint_iff_nonempty_inter.mp hnd
        exact ⟨C ∪ D, Or.inr (Finset.mem_image.mpr ⟨(C, D),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC, hD⟩, hDC.symm, hinter⟩, rfl⟩),
          Finset.mem_union_left _ hvC⟩

private lemma lemma_3_2_good_deg {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G) (C S : Finset V)
    (hC_le : C.card ≤ Δ - 1)
    (hC_nbr_eq : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = C.card - 1)
    (hbad_le0 : ∀ u ∈ C, G.degree u = Δ - 1 → (badNbrs G C Δ u).card ≤ 0)
    (hbad_le1 : ∀ u ∈ C, (badNbrs G C Δ u).card ≤ 1)
    {v : V} (hvC : v ∈ C)
    (hno_add : ∀ a ∈ G.neighborFinset v \ C, ∀ b ∈ G.neighborFinset v \ C,
      a ≠ b → a ∉ S → b ∉ S →
      (G.neighborFinset a ∩ C).card ≤ Δ - C.card + 3 →
      (G.neighborFinset b ∩ C).card ≤ Δ - C.card + 3 → False) :
    (Δ - C.card) - 1 ≤ (G.neighborFinset v ∩ S).card := by
  let goodN := (G.neighborFinset v \ C) \ badNbrs G C Δ v
  have hgood_ge : Δ - C.card ≤ goodN.card := by
    have hsd1 : (G.neighborFinset v \ C).card + (G.neighborFinset v ∩ C).card = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
    rw [hC_nbr_eq v hvC] at hsd1
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v, hvC⟩
    have hsd2 : goodN.card + ((G.neighborFinset v \ C) ∩ badNbrs G C Δ v).card =
        (G.neighborFinset v \ C).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset v \ C) (badNbrs G C Δ v)
    have hsub : ((G.neighborFinset v \ C) ∩ badNbrs G C Δ v).card ≤ (badNbrs G C Δ v).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hd_min := mince_min_degree M v
    have hd_max := (G.degree_le_maxDegree v).trans M.hmax
    by_cases hdv : G.degree v = Δ - 1
    · have hc_bad := hsub.trans (hbad_le0 v hvC hdv)
      omega
    · have hc_bad := hsub.trans (hbad_le1 v hvC)
      omega
  have hdiff_le : (goodN \ S).card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
    have haG := (Finset.mem_sdiff.mp ha).1
    have ha_out := (Finset.mem_sdiff.mp haG).1
    have ha_nbad := (Finset.mem_sdiff.mp haG).2
    have hbG := (Finset.mem_sdiff.mp hb).1
    have hb_out := (Finset.mem_sdiff.mp hbG).1
    have hb_nbad := (Finset.mem_sdiff.mp hbG).2
    have hna : ¬ (Δ - C.card + 4 ≤ (G.neighborFinset a ∩ C).card) := fun h =>
      ha_nbad (Finset.mem_filter.mpr ⟨ha_out, h⟩)
    have hnb : ¬ (Δ - C.card + 4 ≤ (G.neighborFinset b ∩ C).card) := fun h =>
      hb_nbad (Finset.mem_filter.mpr ⟨hb_out, h⟩)
    have hga : (G.neighborFinset a ∩ C).card ≤ Δ - C.card + 3 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge hna)
    have hgb : (G.neighborFinset b ∩ C).card ≤ Δ - C.card + 3 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge hnb)
    exact hno_add a ha_out b hb_out hab
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2 hga hgb
  have hsd3 := Finset.card_sdiff_add_card_inter goodN S
  have hinter_sub : goodN ∩ S ⊆ G.neighborFinset v ∩ S :=
    Finset.inter_subset_inter (Finset.sdiff_subset.trans Finset.sdiff_subset) Subset.rfl
  have hc_int := Finset.card_le_card hinter_sub
  omega

lemma lemma_3_2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) (hC : C ∈ domCliques G Δ) :
    ∃ T : Finset (V × V × V), (Δ - 2) / 11 ≤ T.card ∧
      (∀ t ∈ T, t.1 ∈ C ∧ t.2.1 ∉ C ∧ t.2.2 ∉ C ∧ t.2.1 ≠ t.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
        (G.neighborFinset t.2.1 ∩ C).card ≤ Δ - C.card + 3 ∧
        (G.neighborFinset t.2.2 ∩ C).card ≤ Δ - C.card + 3) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) {t₂.1, t₂.2.1, t₂.2.2}) := by
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_dom := (Finset.mem_filter.mp hC).2
  have hC_spec := (Finset.mem_filter.mp hC_big).2
  have hC_cl : G.IsClique (C : Set V) := hC_spec.1
  have hC_ge : (4 * Δ) / 5 + 1 ≤ C.card := hC_spec.2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  let p := Δ - C.card
  have hp1 : 1 ≤ p := by omega
  let triSet : V × V × V → Finset V := fun t => {t.1, t.2.1, t.2.2}
  let valid : V × V × V → Prop := fun t =>
    t.1 ∈ C ∧ t.2.1 ∉ C ∧ t.2.2 ∉ C ∧ t.2.1 ≠ t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
    (G.neighborFinset t.2.1 ∩ C).card ≤ p + 3 ∧
    (G.neighborFinset t.2.2 ∩ C).card ≤ p + 3
  have hF_ex : ∃ F : Finset (V × V × V),
      (∀ t ∈ F, valid t) ∧
      (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → Disjoint (triSet t₁) (triSet t₂)) ∧
      (∀ F' : Finset (V × V × V), (∀ t ∈ F', valid t) →
        (∀ t₁ ∈ F', ∀ t₂ ∈ F', t₁ ≠ t₂ → Disjoint (triSet t₁) (triSet t₂)) →
        F'.card ≤ F.card) := by
    classical
    let fams : Finset (Finset (V × V × V)) := (Finset.univ : Finset (Finset (V × V × V))).filter
      fun F => (∀ t ∈ F, valid t) ∧ (∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → Disjoint (triSet t₁) (triSet t₂))
    have hemp : ∅ ∈ fams := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ h => by simp at h, fun _ h => by simp at h⟩
    obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image fams Finset.card ⟨∅, hemp⟩
    have hFm := (Finset.mem_filter.mp hF_mem).2
    exact ⟨F, hFm.1, hFm.2, fun F' h1 h2 =>
      hF_max F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩
  rcases hF_ex with ⟨F, hF_valid, hF_disj, hF_max⟩
  let TC : Finset V := F.image (·.1)
  let S : Finset V := (F.image (·.2.1)) ∪ (F.image (·.2.2))
  have hTC_card : TC.card = F.card := Finset.card_image_of_injOn fun t₁ ht1 t₂ ht2 heq => by
    by_contra hne
    exact Finset.disjoint_left.mp (hF_disj t₁ ht1 t₂ ht2 hne)
      (Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_self _ _)
  have hS_card : S.card ≤ 2 * F.card :=
    (Finset.card_union_le _ _).trans (by
      have h1 : (F.image (·.2.1)).card ≤ F.card := Finset.card_image_le
      have h2 : (F.image (·.2.2)).card ≤ F.card := Finset.card_image_le
      omega)
  have hTC_sub : TC ⊆ C := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨t, htF, rfl⟩
    exact (hF_valid t htF).1
  have hS_sub : ∀ z ∈ S, z ∉ C := fun z hz => by
    rcases Finset.mem_union.mp hz with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, htF, rfl⟩; exact (hF_valid t htF).2.1
    · rcases Finset.mem_image.mp h2 with ⟨t, htF, rfl⟩; exact (hF_valid t htF).2.2.1
  have hno_add : ∀ v ∈ C \ TC, ∀ a ∈ G.neighborFinset v \ C, ∀ b ∈ G.neighborFinset v \ C,
      a ≠ b → a ∉ S → b ∉ S →
      (G.neighborFinset a ∩ C).card ≤ p + 3 → (G.neighborFinset b ∩ C).card ≤ p + 3 → False :=
    fun v hv a ha b hb hab haS hbS hga hgb => by
      have hvC := (Finset.mem_sdiff.mp hv).1
      have hvnTC := (Finset.mem_sdiff.mp hv).2
      have ha_adj := (mem_neighborFinset_iff G).mp (Finset.mem_sdiff.mp ha).1
      have ha_nC := (Finset.mem_sdiff.mp ha).2
      have hb_adj := (mem_neighborFinset_iff G).mp (Finset.mem_sdiff.mp hb).1
      have hb_nC := (Finset.mem_sdiff.mp hb).2
      have hvt : valid (v, a, b) := ⟨hvC, ha_nC, hb_nC, hab, ha_adj, hb_adj, hga, hgb⟩
      have hnt_F : (v, a, b) ∉ F := fun hm =>
        hvnTC (Finset.mem_image.mpr ⟨(v, a, b), hm, rfl⟩)
      have hdisj_new : ∀ t ∈ F, Disjoint (triSet (v, a, b)) (triSet t) := fun t htF => by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have hvt' := hF_valid t htF
        simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl
        · rcases hz2 with ht1 | ht21 | ht22
          · exact hvnTC (Finset.mem_image.mpr ⟨t, htF, ht1.symm⟩)
          · exact hvt'.2.1 (ht21 ▸ hvC)
          · exact hvt'.2.2.1 (ht22 ▸ hvC)
        · rcases hz2 with ht1 | ht21 | ht22
          · exact ha_nC (ht1 ▸ hvt'.1)
          · exact haS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, htF, ht21.symm⟩))
          · exact haS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, htF, ht22.symm⟩))
        · rcases hz2 with ht1 | ht21 | ht22
          · exact hb_nC (ht1 ▸ hvt'.1)
          · exact hbS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, htF, ht21.symm⟩))
          · exact hbS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, htF, ht22.symm⟩))
      have hle := hF_max (insert (v, a, b) F)
        (fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl | htF
          · exact hvt
          · exact hF_valid t htF)
        (fun t₁ ht1 t₂ ht2 h12 => by
          rcases Finset.mem_insert.mp ht1 with rfl | ht1F <;>
            rcases Finset.mem_insert.mp ht2 with rfl | ht2F
          · exact absurd rfl h12
          · exact hdisj_new t₂ ht2F
          · exact (hdisj_new t₁ ht1F).symm
          · exact hF_disj t₁ ht1F t₂ ht2F h12)
      rw [Finset.card_insert_of_notMem hnt_F] at hle
      omega
  refine ⟨F, ?_, hF_valid, hF_disj⟩
  by_cases hp_eq1 : p = 1
  · have hC_card1 : C.card = Δ - 1 := by have := M.hΔ; omega
    let lowDeg := C.filter fun v => G.degree v = Δ - 1
    let fullDeg := C.filter fun v => G.degree v = Δ
    have hlow_le : lowDeg.card ≤ 4 := lemma_2_1_part2 M C hC_cl hC_card1
    have hpart_C : C = lowDeg ∪ fullDeg := by
      ext v
      simp only [lowDeg, fullDeg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hvC
        have hd1 := mince_min_degree M v
        have hd2 := (G.degree_le_maxDegree v).trans M.hmax
        by_cases hdv : G.degree v = Δ - 1
        · exact Or.inl ⟨hvC, hdv⟩
        · exact Or.inr ⟨hvC, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hfull_ge : Δ - 5 ≤ fullDeg.card := by
      have hc : C.card ≤ lowDeg.card + fullDeg.card := by
        rw [hpart_C]; exact Finset.card_union_le lowDeg fullDeg
      have := hC_card1; omega
    have hfull_sub : fullDeg \ TC ⊆ S.biUnion fun s => G.neighborFinset s ∩ C := fun v hv => by
      have hv_full := (Finset.mem_sdiff.mp hv).1
      have hv_nTC := (Finset.mem_sdiff.mp hv).2
      have hvC := (Finset.mem_filter.mp hv_full).1
      have hdv := (Finset.mem_filter.mp hv_full).2
      have hnbrC_eq : (G.neighborFinset v ∩ C).card = Δ - 2 := by
        have h1 : C.erase v ⊆ G.neighborFinset v ∩ C := fun t ht =>
          Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
            (hC_cl hvC (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
            (Finset.mem_erase.mp ht).2⟩
        have h2 : G.neighborFinset v ∩ C ⊆ C.erase v := fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v
            ((mem_neighborFinset_iff G).mp (h ▸ (Finset.mem_inter.mp ht).1)),
            (Finset.mem_inter.mp ht).2⟩
        rw [Finset.Subset.antisymm h2 h1, Finset.card_erase_of_mem hvC, hC_card1]
        have := M.hΔ; omega
      have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
      rw [G.card_neighborFinset_eq_degree, hdv, hnbrC_eq] at hs
      have h2_out : 2 ≤ (G.neighborFinset v \ C).card := by have := M.hΔ; omega
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v \ C).card)
      have hga : (G.neighborFinset a ∩ C).card ≤ p + 3 := by
        rw [hp_eq1]
        exact lemma_2_1_part1 M C hC_cl hC_card1 a (Finset.mem_sdiff.mp ha).2
      have hgb : (G.neighborFinset b ∩ C).card ≤ p + 3 := by
        rw [hp_eq1]
        exact lemma_2_1_part1 M C hC_cl hC_card1 b (Finset.mem_sdiff.mp hb).2
      by_cases haS : a ∈ S
      · exact Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_inter.mpr
          ⟨(mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
            (Finset.mem_sdiff.mp ha).1).symm, hvC⟩⟩
      · by_cases hbS : b ∈ S
        · exact Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp
              (Finset.mem_sdiff.mp hb).1).symm, hvC⟩⟩
        · exact absurd (hno_add v (Finset.mem_sdiff.mpr ⟨hvC, hv_nTC⟩) a ha b hb hab haS hbS
            hga hgb) False.elim
    have hbu_card : (S.biUnion fun s => G.neighborFinset s ∩ C).card ≤ 4 * S.card := by
      have h1 := Finset.card_biUnion_le (s := S) (t := fun s => G.neighborFinset s ∩ C)
      have h2 : (∑ s ∈ S, (G.neighborFinset s ∩ C).card) ≤ ∑ _s ∈ S, 4 :=
        Finset.sum_le_sum fun s hs => lemma_2_1_part1 M C hC_cl hC_card1 s (hS_sub s hs)
      rw [Finset.sum_const, smul_eq_mul] at h2
      omega
    have hfs := Finset.card_sdiff_add_card_inter fullDeg TC
    have hi : (fullDeg ∩ TC).card ≤ F.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hTC_card
    have hfd := Finset.card_le_card hfull_sub
    have := M.hΔ; omega
  · have hp2 : 2 ≤ p := by omega
    have hC_nbr_eq : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = C.card - 1 := fun v hvC => by
      have h1 : C.erase v ⊆ G.neighborFinset v ∩ C := fun t ht =>
        Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr
          (hC_cl hvC (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1.symm),
          (Finset.mem_erase.mp ht).2⟩
      have h2 : G.neighborFinset v ∩ C ⊆ C.erase v := fun t ht =>
        Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl v
          ((mem_neighborFinset_iff G).mp (h ▸ (Finset.mem_inter.mp ht).1)),
          (Finset.mem_inter.mp ht).2⟩
      rw [Finset.Subset.antisymm h2 h1, Finset.card_erase_of_mem hvC]
    have hmax_C : ∀ u ∉ C, ¬ (C ⊆ G.neighborFinset u) := fun u hu hsub =>
      hC_spec.2.2 u hu fun x hx y hy hxy => by
        rcases Finset.mem_insert.mp hx with rfl | hxC <;>
          rcases Finset.mem_insert.mp hy with rfl | hyC
        · exact absurd rfl hxy
        · exact (mem_neighborFinset_iff G).mp (hsub hyC)
        · exact ((mem_neighborFinset_iff G).mp (hsub hxC)).symm
        · exact hC_cl hxC hyC hxy
    have hno_ext2 : ∀ u₁ u₂ : V, u₁ ∉ C → u₂ ∉ C → u₁ ≠ u₂ → G.Adj u₁ u₂ →
        ¬ (∃ w ∈ C, C.erase w ⊆ G.neighborFinset u₁ ∧
          C.erase w ⊆ G.neighborFinset u₂) := by
      rintro u₁ u₂ hu1 hu2 h12 hadj ⟨w, hwC, hsub1, hsub2⟩
      let K : Finset V := insert u₁ (insert u₂ (C.erase w))
      have hK_cl : G.IsClique (K : Set V) := fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
          rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hadj
          · exact (mem_neighborFinset_iff G).mp (hsub1 hb2)
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact hadj.symm
          · exact ((mem_neighborFinset_iff G).mp (hsub1 ha2)).symm
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
            rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact absurd rfl hab
          · exact (mem_neighborFinset_iff G).mp (hsub2 hb2)
          · exact ((mem_neighborFinset_iff G).mp (hsub2 ha2)).symm
          · exact hC_cl (Finset.mem_erase.mp ha2).2 (Finset.mem_erase.mp hb2).2 hab
      have hK_card : K.card = C.card + 1 := by
        dsimp only [K]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem hwC]
        · have := M.hΔ; omega
        · intro h; exact hu2 (Finset.mem_erase.mp h).2
        · intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact h12 h1
          · exact hu1 (Finset.mem_erase.mp h2).2
      obtain ⟨D, hD, hKD⟩ := extend_to_max_clique G (Δ := Δ) K hK_cl (by omega)
      have hDC : C ≠ D := fun h => hu1 (h ▸ hKD (Finset.mem_insert_self _ _))
      have hCw_ne : (C.erase w).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hwC]; have := M.hΔ; omega
      rcases hCw_ne with ⟨z, hz⟩
      have hinter : (C ∩ D).Nonempty := ⟨z, Finset.mem_inter.mpr
        ⟨(Finset.mem_erase.mp hz).2,
          hKD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))⟩⟩
      have hsub12 : ({u₁, u₂} : Finset V) ⊆ D \ C := fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact Finset.mem_sdiff.mpr ⟨hKD (Finset.mem_insert_self _ _), hu1⟩
        · rw [show t = u₂ from by simpa using ht2]
          exact Finset.mem_sdiff.mpr
            ⟨hKD (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hu2⟩
      have hc2 : 2 ≤ (D \ C).card := by
        have hce : ({u₁, u₂} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using h12
        exact hce ▸ Finset.card_le_card hsub12
      rcases hC_dom with hiso | ⟨C₂, hC2, hC2C, hinter2, hdiff2⟩
      · obtain ⟨q, hq⟩ := hinter
        exact Finset.disjoint_left.mp (hiso D hD hDC.symm)
          (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hq).2
      · have hC2D : C₂ ≠ D := fun h => by rw [h] at hdiff2; omega
        exact (corollary_2_4 M).2 C hC_big C₂ hC2 D hD hC2C.symm hDC hC2D
          (by rw [Finset.inter_comm]; exact hinter2) hinter
    have hbad_le0 : ∀ v ∈ C, G.degree v = Δ - 1 → (badNbrs G C Δ v).card ≤ 0 :=
      fun v hvC hdv => le_of_eq (lemma_2_5_deg_lt M C hC_cl hC_ge hC_le hmax_C hvC hdv)
    have hbad_le1 : ∀ v ∈ C, (badNbrs G C Δ v).card ≤ 1 :=
      fun v hvC => lemma_2_5 M C hC_cl hC_ge hC_le hmax_C hno_ext2 hvC
    have hgood_deg : ∀ v ∈ C \ TC, p - 1 ≤ (G.neighborFinset v ∩ S).card := fun v hv =>
      lemma_3_2_good_deg M C S hC_le hC_nbr_eq hbad_le0 hbad_le1
        (Finset.mem_sdiff.mp hv).1 (hno_add v hv)
    have hcomm := sum_inter_comm G (C \ TC) S
    have hLHS : (p - 1) * (C \ TC).card ≤ ∑ v ∈ C \ TC, (G.neighborFinset v ∩ S).card := by
      calc
        (p - 1) * (C \ TC).card = ∑ _v ∈ C \ TC, (p - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ C \ TC, (G.neighborFinset v ∩ S).card :=
          Finset.sum_le_sum fun v hv => hgood_deg v hv
    have hRHS : ∑ s ∈ S, (G.neighborFinset s ∩ (C \ TC)).card ≤ S.card * (p + 3) := by
      calc
        ∑ s ∈ S, (G.neighborFinset s ∩ (C \ TC)).card ≤ ∑ _s ∈ S, (p + 3) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsub : G.neighborFinset s ∩ (C \ TC) ⊆ G.neighborFinset s ∩ C :=
            Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset
          have hc1 := Finset.card_le_card hsub
          have hdeg_s : (G.neighborFinset s ∩ C).card ≤ p + 3 := by
            rcases Finset.mem_union.mp hs with hs1 | hs2
            · rcases Finset.mem_image.mp hs1 with ⟨t, htF, rfl⟩
              exact (hF_valid t htF).2.2.2.2.2.2.1
            · rcases Finset.mem_image.mp hs2 with ⟨t, htF, rfl⟩
              exact (hF_valid t htF).2.2.2.2.2.2.2
          omega
        _ = S.card * (p + 3) := by rw [Finset.sum_const, smul_eq_mul]
    have hCT_card : C.card = (C \ TC).card + F.card := by
      have hs := Finset.card_sdiff_add_card_inter C TC
      have hi : C ∩ TC = TC := Finset.inter_eq_right.mpr hTC_sub
      rw [hi, hTC_card] at hs
      exact hs.symm
    let p2 := p - 2
    have hp2_eq : p = p2 + 2 := by dsimp only [p2]; omega
    have hr_sum : C.card + p2 + 2 = Δ := by dsimp only [p2, p]; omega
    have hmul_c : (p2 + 1) * (C \ TC).card ≤ 2 * F.card * (p2 + 5) := by
      have hp1_eq : p - 1 = p2 + 1 := by omega
      have hp3_eq : p + 3 = p2 + 5 := by omega
      rw [← hp1_eq, ← hp3_eq]
      have h2 : S.card * (p + 3) ≤ (2 * F.card) * (p + 3) := Nat.mul_le_mul_right _ hS_card
      omega
    have hmul_r : (p2 + 1) * C.card ≤ (3 * p2 + 11) * F.card := by nlinarith
    have h4p2 : 4 * p2 + 4 ≤ C.card := by dsimp only [p2, p]; omega
    have h_quad : (3 * p2 + 11) * (C.card + p2) ≤ 11 * (p2 + 1) * C.card := by nlinarith
    have hd2_eq : Δ - 2 = C.card + p2 := by omega
    have h11_mul : (3 * p2 + 11) * (Δ - 2) ≤ (3 * p2 + 11) * (11 * F.card) := by
      rw [hd2_eq]
      calc
        (3 * p2 + 11) * (C.card + p2) ≤ 11 * (p2 + 1) * C.card := h_quad
        _ = 11 * ((p2 + 1) * C.card) := by ring
        _ ≤ 11 * ((3 * p2 + 11) * F.card) := Nat.mul_le_mul_left 11 hmul_r
        _ = (3 * p2 + 11) * (11 * F.card) := by ring
    have hpos3 : 0 < 3 * p2 + 11 := by omega
    have hfin : Δ - 2 ≤ 11 * F.card := Nat.le_of_mul_le_mul_left h11_mul hpos3
    exact Nat.div_le_of_le_mul (by omega)

lemma lemma_3_4 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {v : V} (hv : v ∈ L_verts G Δ) :
    ∃ P ⊆ (G.neighborFinset v).powersetCard 2,
      (∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, ¬ G.Adj x y) ∧ Δ ^ 2 / 50 - Δ ≤ P.card := by
  classical
  have hpart := partition_blocks_spec M
  have hv_no_clique : ∀ K : Finset V, G.IsClique (K : Set V) → v ∈ K →
      K.card ≤ (4 * Δ) / 5 := fun K hK_cl hvK => by
    by_contra hgt
    obtain ⟨K', hK'm, hK_sub⟩ := extend_to_max_clique G (Δ := Δ) K hK_cl (by omega)
    have hv_in_bu := (hpart.2.2 v).mpr ⟨K', hK'm, hK_sub hvK⟩
    exact (Finset.mem_sdiff.mp hv).2 hv_in_bu
  have hpeel_step : ∀ R ⊆ G.neighborFinset v, (4 * Δ) / 5 + 1 ≤ R.card →
      ∃ x ∈ R, (G.neighborFinset x ∩ R).card < (4 * Δ) / 5 := fun R hR hR_ge => by
    by_contra hall
    push Not at hall
    have hR_le : R.card ≤ Δ + 6 :=
      (Finset.card_le_card hR).trans (by
        rw [G.card_neighborFinset_eq_degree]
        have := (G.degree_le_maxDegree v).trans M.hmax; omega)
    rcases lemma_2_3 M R (c := 6) le_rfl (by have := M.hΔ; omega) hR_le hall with
      hcl | ⟨K, u, _, _, hRK_eq, hK_cl⟩
    · have hv_nR : v ∉ R := fun h =>
        G.loopless.irrefl v ((mem_neighborFinset_iff G).mp (hR h))
      have hcl' : G.IsClique ((insert v R : Finset V) : Set V) := fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | haR <;>
          rcases Finset.mem_insert.mp hb with rfl | hbR
        · exact absurd rfl hab
        · exact (mem_neighborFinset_iff G).mp (hR hbR)
        · exact ((mem_neighborFinset_iff G).mp (hR haR)).symm
        · exact hcl haR hbR hab
      have hc := hv_no_clique (insert v R) hcl' (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem hv_nR] at hc
      omega
    · have hK_sub : K ⊆ R := hRK_eq ▸ Finset.subset_insert _ _
      have hv_nK : v ∉ K := fun h =>
        G.loopless.irrefl v ((mem_neighborFinset_iff G).mp (hR (hK_sub h)))
      have hcl' : G.IsClique ((insert v K : Finset V) : Set V) := fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | haK <;>
          rcases Finset.mem_insert.mp hb with rfl | hbK
        · exact absurd rfl hab
        · exact (mem_neighborFinset_iff G).mp (hR (hK_sub hbK))
        · exact ((mem_neighborFinset_iff G).mp (hR (hK_sub haK))).symm
        · exact hK_cl haK hbK hab
      have hK_card : (4 * Δ) / 5 ≤ K.card := by
        have hc := Finset.card_le_card (Finset.subset_of_eq hRK_eq)
        have hinc : (insert u K).card ≤ K.card + 1 := Finset.card_insert_le _ _
        omega
      have hc := hv_no_clique (insert v K) hcl' (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem hv_nK] at hc
      omega
  let M_lim := Δ / 5 - 2
  have hind : ∀ k : ℕ, k ≤ M_lim →
      ∃ used ⊆ G.neighborFinset v, used.card = k ∧
      ∃ P ⊆ (G.neighborFinset v).powersetCard 2,
        (∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, ¬ G.Adj x y) ∧
        (∀ e ∈ P, ¬ (e ⊆ G.neighborFinset v \ used)) ∧
        ∑ i ∈ Finset.range k, (Δ / 5 - 2 - i) ≤ P.card := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, Finset.empty_subset _, rfl, ∅, Finset.empty_subset _,
        fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨used, hused_sub, hused_card, P, hP_sub, hP_na, hP_cov, hP_sum⟩
      let R := G.neighborFinset v \ used
      have hR_card : R.card = G.degree v - k := by
        have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset v) used
        rw [Finset.inter_eq_right.mpr hused_sub, G.card_neighborFinset_eq_degree, hused_card] at hs
        dsimp only [R]
        have hmin := mince_min_degree M v
        have := M.hΔ; omega
      have hR_ge : (4 * Δ) / 5 + 1 ≤ R.card := by
        have hmin := mince_min_degree M v
        dsimp only [M_lim] at hk
        have := M.hΔ; omega
      obtain ⟨x, hxR, hdx_lt⟩ := hpeel_step R Finset.sdiff_subset hR_ge
      let nonNbrs := (R.erase x) \ G.neighborFinset x
      let newPairs := nonNbrs.image fun y => ({x, y} : Finset V)
      have hnew_sub : newPairs ⊆ (G.neighborFinset v).powersetCard 2 := fun e he => by
        rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
        have hy_er := (Finset.mem_sdiff.mp hy).1
        have hne : x ≠ y := (Finset.mem_erase.mp hy_er).1.symm
        have hyR := (Finset.mem_erase.mp hy_er).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact (Finset.mem_sdiff.mp hxR).1
          · rw [show z = y from by simpa using hz2]
            exact (Finset.mem_sdiff.mp hyR).1
        · rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hne
      have hnew_na : ∀ e ∈ newPairs, ∀ p ∈ e, ∀ q ∈ e, ¬ G.Adj p q := fun e he p hp q hq => by
        rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
        have hy_nn := (Finset.mem_sdiff.mp hy).2
        have hnadj : ¬ G.Adj x y := fun h => hy_nn ((mem_neighborFinset_iff G).mpr h)
        rcases Finset.mem_insert.mp hp with rfl | hp2 <;>
          rcases Finset.mem_insert.mp hq with rfl | hq2
        · exact G.loopless.irrefl _
        · rw [show q = y from by simpa using hq2]; exact hnadj
        · rw [show p = y from by simpa using hp2]; exact fun h => hnadj h.symm
        · have hp_y : p = y := by simpa using hp2
          have hq_y : q = y := by simpa using hq2
          rw [hp_y, hq_y]; exact G.loopless.irrefl _
      have hnew_disj : Disjoint P newPairs := Finset.disjoint_right.mpr fun e he heP => by
        rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
        have hyR := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
        apply hP_cov {x, y} heP
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hxR
        · rw [show z = y from by simpa using hz2]; exact hyR
      have hnew_card : Δ / 5 - 2 - k ≤ newPairs.card := by
        have hinj : Set.InjOn (fun y => ({x, y} : Finset V)) nonNbrs := fun y₁ hy1 y₂ hy2 heq => by
          have hy1x : y₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy1).1).1
          have hy2x : y₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy2).1).1
          have hmem : y₁ ∈ ({x, y₁} : Finset V) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          dsimp only at heq
          rw [heq] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact absurd rfl hy1x
          · simpa using h2
        rw [Finset.card_image_of_injOn hinj]
        have hs := Finset.card_sdiff_add_card_inter (R.erase x) (G.neighborFinset x)
        have hi : (R.erase x) ∩ G.neighborFinset x ⊆ G.neighborFinset x ∩ R := fun z hz =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,
            (Finset.mem_erase.mp (Finset.mem_inter.mp hz).1).2⟩
        have hci := (Finset.card_le_card hi).trans_lt hdx_lt
        rw [Finset.card_erase_of_mem hxR] at hs
        have hmin := mince_min_degree M v
        dsimp only [nonNbrs]
        have := M.hΔ; omega
      have hcov' : ∀ e ∈ P ∪ newPairs, ¬ (e ⊆ G.neighborFinset v \ insert x used) := by
        intro e he hsub
        have hsubR : e ⊆ R :=
          hsub.trans (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _))
        rcases Finset.mem_union.mp he with heP | heNew
        · exact hP_cov e heP hsubR
        · rcases Finset.mem_image.mp heNew with ⟨y, hy, rfl⟩
          have hmem_x : x ∈ ({x, y} : Finset V) := Finset.mem_insert_self _ _
          exact (Finset.mem_sdiff.mp (hsub hmem_x)).2 (Finset.mem_insert_self _ _)
      refine ⟨insert x used, Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxR).1, hused_sub⟩,
        by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxR).2, hused_card],
        P ∪ newPairs, Finset.union_subset hP_sub hnew_sub, ?_, hcov', ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with heP | heN
        · exact hP_na e heP
        · exact hnew_na e heN
      · rw [Finset.card_union_of_disjoint hnew_disj, Finset.sum_range_succ]
        omega
  rcases hind M_lim le_rfl with ⟨_, _, _, P, hP_sub, hP_na, _, hP_sum⟩
  refine ⟨P, hP_sub, hP_na, ?_⟩
  have hsum_id : ∑ i ∈ Finset.range (M_lim + 1), i = (M_lim + 1) * M_lim / 2 :=
    Finset.sum_range_id _
  have hsum_eq : ∑ i ∈ Finset.range M_lim, (M_lim - i) = (M_lim + 1) * M_lim / 2 := by
    have hinv : ∑ i ∈ Finset.range M_lim, (M_lim - i) =
        ∑ i ∈ Finset.range M_lim, (i + 1) := by
      have hsub : ∀ i ∈ Finset.range M_lim, M_lim - i = (M_lim - 1 - i) + 1 := fun i hi => by
        rw [Finset.mem_range] at hi; omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_range_reflect (fun i => i + 1) M_lim]
    have hgen : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, (i + 1) = ∑ i ∈ Finset.range (m + 1), i := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ (fun i => i + 1) n, ih,
          Finset.sum_range_succ (fun i => i) (n + 1)]
    have hstep := hgen M_lim
    rw [hinv, hstep, hsum_id]
  have hsum_val : (M_lim + 1) * M_lim / 2 ≤ P.card := by
    calc
      (M_lim + 1) * M_lim / 2 = ∑ i ∈ Finset.range M_lim, (M_lim - i) := hsum_eq.symm
      _ ≤ P.card := hP_sum
  have hΔ := M.hΔ
  have h5m : Δ ≤ 5 * M_lim + 14 := by dsimp only [M_lim]; omega
  have h5m_ub : 5 * M_lim ≤ Δ := by dsimp only [M_lim]; omega
  have hsq : Δ ^ 2 ≤ (5 * M_lim + 14) ^ 2 := Nat.pow_le_pow_left h5m 2
  have hmul50 : Δ ^ 2 ≤ 25 * ((M_lim + 1) * M_lim) + 50 * Δ := by nlinarith
  have hdiv : Δ ^ 2 / 50 - Δ ≤ (M_lim + 1) * M_lim / 2 := by omega
  omega

lemma lemma_2_6 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (pcol : V → Option (Fin (Δ - 1)))
    (hpcol : PartialColoring G (Δ - 1) pcol)
    (hL : ∀ v ∈ L_verts G Δ, ∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
      2 ≤ ((G.neighborFinset v).filter fun w => pcol w = some c₁).card ∧
      2 ≤ ((G.neighborFinset v).filter fun w => pcol w = some c₂).card)
    (hnear : ∀ S ∈ nearSets G Δ, ∀ C ∈ bigCliques G Δ, ∀ u ∉ C, S = insert u C →
      2 ≤ ((G.neighborFinset u ∩ C).filter fun w => pcol w = none).card)
    (hC : ∀ C ∈ domCliques G Δ, ∃ w x : V, w ∈ C ∧ x ∈ C ∧ w ≠ x ∧
      pcol w = none ∧ pcol x = none ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset w).filter fun z => pcol z = some c₁).card ∧
        2 ≤ ((G.neighborFinset w).filter fun z => pcol z = some c₂).card) ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset x).filter fun z => pcol z = some c₁).card ∧
        2 ≤ ((G.neighborFinset x).filter fun z => pcol z = some c₂).card)) :
    False := by
  have : Nonempty V := by
    by_contra hne
    have : IsEmpty V := not_nonempty_iff.mp hne
    exact M.hnot (colorable_of_properOn_univ G isEmptyElim fun u => isEmptyElim u)
  have hΔpos : 0 < Δ - 1 := by have := M.hΔ; omega
  let c0 : Fin (Δ - 1) := ⟨0, hΔpos⟩
  let col₀ : V → Fin (Δ - 1) := fun v => (pcol v).getD c0
  let S₀ : Finset V := Finset.univ.filter fun v => (pcol v).isSome
  have hprop₀ : ProperOn G S₀ col₀ := fun u hu v hv hadj heq => by
    have hu_some : ∃ cu, pcol u = some cu := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2
    have hv_some : ∃ cv, pcol v = some cv := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
    rcases hu_some with ⟨cu, hcu⟩
    rcases hv_some with ⟨cv, hcv⟩
    have h1 : col₀ u = cu := by simp [col₀, hcu]
    have h2 : col₀ v = cv := by simp [col₀, hcv]
    rw [h1, h2] at heq
    exact hpcol u v hadj cu hcu (heq ▸ hcv)
  have hrep_lift : ∀ (col : V → Fin (Δ - 1)), (∀ v ∈ S₀, col v = col₀ v) →
      ∀ v : V, (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset v).filter fun w => pcol w = some c₁).card ∧
        2 ≤ ((G.neighborFinset v).filter fun w => pcol w = some c₂).card) →
      ∃ a₁ b₁ a₂ b₂,
        a₁ ∈ G.neighborFinset v ∩ S₀ ∧ b₁ ∈ G.neighborFinset v ∩ S₀ ∧
        a₂ ∈ G.neighborFinset v ∩ S₀ ∧ b₂ ∈ G.neighborFinset v ∩ S₀ ∧
        a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ col a₁ = col b₁ ∧ col a₂ = col b₂ ∧ col a₁ ≠ col a₂ := by
    intro col hagree v ⟨c₁, c₂, hc12, h1, h2⟩
    obtain ⟨a₁, ha1, b₁, hb1, hab1⟩ := Finset.one_lt_card.mp
      (Nat.lt_of_lt_of_le (by decide) h1)
    obtain ⟨a₂, ha2, b₂, hb2, hab2⟩ := Finset.one_lt_card.mp
      (Nat.lt_of_lt_of_le (by decide) h2)
    have hmem_S₀ : ∀ w c, pcol w = some c → w ∈ S₀ ∧ col w = c := fun w c hwc => by
      have hwS : w ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hwc]⟩
      exact ⟨hwS, by rw [hagree w hwS]; simp [col₀, hwc]⟩
    rcases hmem_S₀ a₁ c₁ (Finset.mem_filter.mp ha1).2 with ⟨ha1S, ha1c⟩
    rcases hmem_S₀ b₁ c₁ (Finset.mem_filter.mp hb1).2 with ⟨hb1S, hb1c⟩
    rcases hmem_S₀ a₂ c₂ (Finset.mem_filter.mp ha2).2 with ⟨ha2S, ha2c⟩
    rcases hmem_S₀ b₂ c₂ (Finset.mem_filter.mp hb2).2 with ⟨hb2S, hb2c⟩
    exact ⟨a₁, b₁, a₂, b₂,
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1).1, ha1S⟩,
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).1, hb1S⟩,
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha2).1, ha2S⟩,
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb2).1, hb2S⟩,
      hab1, hab2, ha1c.trans hb1c.symm, ha2c.trans hb2c.symm,
      by rw [ha1c, ha2c]; exact hc12⟩
  have hpart := partition_blocks_spec M
  have hpick_ex : ∃ (pickC : Finset V → Finset V) (pickU : Finset V → V),
      ∀ S ∈ nearSets G Δ, pickC S ∈ domCliques G Δ ∧ pickU S ∉ pickC S ∧
        S = insert (pickU S) (pickC S) ∧
        (4 * Δ) / 5 ≤ (G.neighborFinset (pickU S) ∩ pickC S).card := by
    have h1 : ∀ S : Finset V, ∃ C : Finset V, ∃ u : V,
        S ∈ nearSets G Δ → C ∈ domCliques G Δ ∧ u ∉ C ∧ S = insert u C ∧
          (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ C).card := fun S => by
      by_cases hS : S ∈ nearSets G Δ
      · rcases hpart.1 S hS with ⟨C, hC, u, hu, heq, hd⟩
        exact ⟨C, u, fun _ => ⟨hC, hu, heq, hd⟩⟩
      · exact ⟨∅, Classical.choose (Finset.univ_nonempty (α := V)), fun h => absurd h hS⟩
    refine ⟨fun S => Classical.choose (h1 S),
      fun S => Classical.choose (Classical.choose_spec (h1 S)), fun S hS => ?_⟩
    exact Classical.choose_spec (Classical.choose_spec (h1 S)) hS
  rcases hpick_ex with ⟨pickC, pickU, hpick_spec⟩
  let allCliques : Finset (Finset V) := isoCliques G Δ ∪ (nearSets G Δ).image pickC
  let U_u : Finset V := ((nearSets G Δ).image pickU) \ S₀
  let C_union : Finset V := allCliques.biUnion id
  let R_u : Finset V := C_union \ S₀
  have hpick_big : ∀ S ∈ nearSets G Δ, pickC S ∈ bigCliques G Δ := fun S hS =>
    (Finset.mem_filter.mp (hpick_spec S hS).1).1
  have hdisj_uC : Disjoint U_u C_union := by
    refine Finset.disjoint_left.mpr fun z hzU hzC => ?_
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hzU).1 with ⟨S₁, hS1, rfl⟩
    have h1 := hpick_spec S₁ hS1
    have h1b := hpick_big S₁ hS1
    have hS1_all : S₁ ∈ isoCliques G Δ ∪ nearSets G Δ := Finset.mem_union_right _ hS1
    have hpu_S1 : pickU S₁ ∈ S₁ := by
      have hm : pickU S₁ ∈ insert (pickU S₁) (pickC S₁) := Finset.mem_insert_self _ _
      rwa [← h1.2.2.1] at hm
    rcases Finset.mem_biUnion.mp hzC with ⟨C₂, hC2, hzC2⟩
    rcases Finset.mem_union.mp hC2 with hI2 | hN2
    · have hS2_all : C₂ ∈ isoCliques G Δ ∪ nearSets G Δ := Finset.mem_union_left _ hI2
      by_cases heq : S₁ = C₂
      · have hpu_C2 : pickU S₁ ∈ C₂ := heq ▸ hpu_S1
        have hspec2 := (Finset.mem_filter.mp hI2).2
        have hC1_sub : pickC S₁ ⊆ C₂ := by
          have : insert (pickU S₁) (pickC S₁) = C₂ := h1.2.2.1.symm.trans heq
          rw [← this]; exact Finset.subset_insert _ _
        have hinter_C : (pickC S₁ ∩ C₂).Nonempty := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (by have := (Finset.mem_filter.mp h1b).2.2.1; have := M.hΔ; omega :
              0 < (pickC S₁).card)
          exact ⟨w, Finset.mem_inter.mpr ⟨hw, hC1_sub hw⟩⟩
        by_cases hC12 : pickC S₁ = C₂
        · exact h1.2.1 (hC12 ▸ hzC2)
        · obtain ⟨w, hw⟩ := hinter_C
          exact Finset.disjoint_left.mp (hspec2 (pickC S₁) h1b hC12)
            (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
      · exact Finset.disjoint_left.mp (hpart.2.1 S₁ hS1_all C₂ hS2_all heq) hpu_S1 hzC2
    · rcases Finset.mem_image.mp hN2 with ⟨S₂, hS2, rfl⟩
      have h2 := hpick_spec S₂ hS2
      have hzS2 : pickU S₁ ∈ S₂ := by
        rw [h2.2.2.1]; exact Finset.mem_insert_of_mem hzC2
      by_cases heq : S₁ = S₂
      · rw [heq] at hzC2
        exact h2.2.1 hzC2
      · exact Finset.disjoint_left.mp (hpart.2.1 S₁ hS1_all S₂
          (Finset.mem_union_right _ hS2) heq) hpu_S1 hzS2
  have hRu_disj_Uu : Disjoint R_u U_u := Finset.disjoint_left.mpr fun z hzR hzU =>
    Finset.disjoint_right.mp hdisj_uC (Finset.mem_sdiff.mp hzR).1 hzU
  have hRu_disj_S₀ : Disjoint R_u S₀ := disjoint_sdiff_self_left
  have hUu_nbrs : ∀ u ∈ U_u, 2 ≤ (G.neighborFinset u ∩ R_u).card := fun u hu => by
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1 with ⟨S, hS, rfl⟩
    have hs := hpick_spec S hS
    have hsb := hpick_big S hS
    have h2 := hnear S hS (pickC S) hsb (pickU S) hs.2.1 hs.2.2.1
    refine h2.trans (Finset.card_le_card fun z hz => ?_)
    have hzn := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).1
    have hzC := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).2
    have hnone := (Finset.mem_filter.mp hz).2
    refine Finset.mem_inter.mpr ⟨hzn, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨pickC S, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩), hzC⟩, ?_⟩⟩
    intro hzS0
    have h_is := (Finset.mem_filter.mp hzS0).2
    rw [hnone] at h_is
    exact Bool.false_ne_true h_is
  rcases greedy_color_avoiding_two G M.hmax S₀ U_u R_u hRu_disj_Uu
      hRu_disj_S₀ hUu_nbrs col₀ hprop₀ with ⟨col₁, hprop₁, heq₁⟩
  let S₁ := S₀ ∪ U_u
  have hall_in_dom : ∀ C ∈ allCliques, C ∈ domCliques G Δ := fun C hCm => by
    rcases Finset.mem_union.mp hCm with hI | hN
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1,
        Or.inl (Finset.mem_filter.mp hI).2⟩
    · rcases Finset.mem_image.mp hN with ⟨S, hS, rfl⟩; exact (hpick_spec S hS).1
  have hall_in_big : ∀ C ∈ allCliques, C ∈ bigCliques G Δ := fun C hCm =>
    (Finset.mem_filter.mp (hall_in_dom C hCm)).1
  have hres_ex : ∃ pickRes : Finset V → V × V, ∀ C ∈ allCliques,
      let (w, x) := pickRes C
      w ∈ C ∧ x ∈ C ∧ w ≠ x ∧ pcol w = none ∧ pcol x = none ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset w).filter fun z => pcol z = some c₁).card ∧
        2 ≤ ((G.neighborFinset w).filter fun z => pcol z = some c₂).card) ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset x).filter fun z => pcol z = some c₁).card ∧
        2 ≤ ((G.neighborFinset x).filter fun z => pcol z = some c₂).card) := by
    have h1 : ∀ C : Finset V, ∃ p : V × V,
        C ∈ domCliques G Δ →
          p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ pcol p.1 = none ∧ pcol p.2 = none ∧
          (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
            2 ≤ ((G.neighborFinset p.1).filter fun z => pcol z = some c₁).card ∧
            2 ≤ ((G.neighborFinset p.1).filter fun z => pcol z = some c₂).card) ∧
          (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
            2 ≤ ((G.neighborFinset p.2).filter fun z => pcol z = some c₁).card ∧
            2 ≤ ((G.neighborFinset p.2).filter fun z => pcol z = some c₂).card) := fun C => by
      by_cases hCd : C ∈ domCliques G Δ
      · rcases hC C hCd with ⟨w, x, hw, hx, hne, hwn, hxn, hrw, hrx⟩
        exact ⟨(w, x), fun _ => ⟨hw, hx, hne, hwn, hxn, hrw, hrx⟩⟩
      · let v0 := Classical.choose (Finset.univ_nonempty (α := V))
        exact ⟨(v0, v0), fun h => absurd h hCd⟩
    refine ⟨fun C => Classical.choose (h1 C), fun C hCm => ?_⟩
    dsimp only
    exact Classical.choose_spec (h1 C) (hall_in_dom C hCm)
  rcases hres_ex with ⟨pickRes, hres_spec⟩
  let R_C : Finset V := allCliques.biUnion fun C => {(pickRes C).1, (pickRes C).2}
  let U_C : Finset V := (C_union \ S₁) \ R_C
  have hRC_sub_C : R_C ⊆ C_union := fun z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨C, hCm, hzm⟩
    have hs := hres_spec C hCm
    refine Finset.mem_biUnion.mpr ⟨C, hCm, ?_⟩
    rcases Finset.mem_insert.mp hzm with rfl | hzm2
    · exact hs.1
    · rw [show z = (pickRes C).2 from by simpa using hzm2]; exact hs.2.1
  have hRC_disj_S₁ : Disjoint R_C S₁ := Finset.disjoint_left.mpr fun z hzR hzS1 => by
    rcases Finset.mem_biUnion.mp hzR with ⟨C, hCm, hzm⟩
    have hs := hres_spec C hCm
    have hzn : pcol z = none := by
      rcases Finset.mem_insert.mp hzm with rfl | hzm2
      · exact hs.2.2.2.1
      · rw [show z = (pickRes C).2 from by simpa using hzm2]; exact hs.2.2.2.2.1
    rcases Finset.mem_union.mp hzS1 with hzS0 | hzU
    · have h_is := (Finset.mem_filter.mp hzS0).2
      rw [hzn] at h_is
      exact Bool.false_ne_true h_is
    · exact Finset.disjoint_right.mp hdisj_uC (hRC_sub_C hzR) hzU
  have hRC_disj_UC : Disjoint R_C U_C := disjoint_sdiff_self_right
  have hUC_nbrs : ∀ v ∈ U_C, 2 ≤ (G.neighborFinset v ∩ R_C).card := fun v hv => by
    have hvCu := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
    have hvnRC := (Finset.mem_sdiff.mp hv).2
    rcases Finset.mem_biUnion.mp hvCu with ⟨C, hCm, hvC⟩
    have hCb := hall_in_big C hCm
    have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hCb).2.1
    have hs := hres_spec C hCm
    have hne1 : v ≠ (pickRes C).1 := fun h =>
      hvnRC (Finset.mem_biUnion.mpr ⟨C, hCm, h ▸ Finset.mem_insert_self _ _⟩)
    have hne2 : v ≠ (pickRes C).2 := fun h =>
      hvnRC (Finset.mem_biUnion.mpr
        ⟨C, hCm, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    have hsub : ({(pickRes C).1, (pickRes C).2} : Finset V) ⊆ G.neighborFinset v ∩ R_C :=
      fun z hz => by
        refine Finset.mem_inter.mpr ⟨(mem_neighborFinset_iff G).mpr ?_,
          Finset.mem_biUnion.mpr ⟨C, hCm, hz⟩⟩
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hC_cl hvC hs.1 hne1
        · rw [show z = (pickRes C).2 from by simpa using hz2]
          exact hC_cl hvC hs.2.1 hne2
    have hcr : ({(pickRes C).1, (pickRes C).2} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hs.2.2.1
    exact hcr ▸ Finset.card_le_card hsub
  rcases greedy_color_avoiding_two G M.hmax S₁ U_C R_C hRC_disj_UC hRC_disj_S₁ hUC_nbrs
    col₁ hprop₁ with ⟨col₂, hprop₂, heq₂⟩
  let S₂ := S₁ ∪ U_C
  have hcol2_S₀ : ∀ v ∈ S₀, col₂ v = col₀ v := fun v hv => by
    rw [heq₂ v (Finset.mem_union_left _ hv), heq₁ v hv]
  have hRC_rep : ∀ v ∈ R_C, ∃ a₁ b₁ a₂ b₂,
      a₁ ∈ G.neighborFinset v ∩ S₂ ∧ b₁ ∈ G.neighborFinset v ∩ S₂ ∧
      a₂ ∈ G.neighborFinset v ∩ S₂ ∧ b₂ ∈ G.neighborFinset v ∩ S₂ ∧
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ col₂ a₁ = col₂ b₁ ∧ col₂ a₂ = col₂ b₂ ∧ col₂ a₁ ≠ col₂ a₂ :=
    fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨C, hCm, hzm⟩
      have hs := hres_spec C hCm
      have hhex : ∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
          2 ≤ ((G.neighborFinset v).filter fun z => pcol z = some c₁).card ∧
          2 ≤ ((G.neighborFinset v).filter fun z => pcol z = some c₂).card := by
        rcases Finset.mem_insert.mp hzm with rfl | hzm2
        · exact hs.2.2.2.2.2.1
        · rw [show v = (pickRes C).2 from by simpa using hzm2]; exact hs.2.2.2.2.2.2
      rcases hrep_lift col₂ hcol2_S₀ v hhex with
        ⟨a₁, b₁, a₂, b₂, ha1, hb1, ha2, hb2, hab1, hab2, h1, h2, hne⟩
      have hsub : G.neighborFinset v ∩ S₀ ⊆ G.neighborFinset v ∩ S₂ :=
        Finset.inter_subset_inter Subset.rfl
          (Finset.subset_union_left.trans Finset.subset_union_left : S₀ ⊆ S₂)
      exact ⟨a₁, b₁, a₂, b₂, hsub ha1, hsub hb1, hsub ha2, hsub hb2, hab1, hab2, h1, h2, hne⟩
  rcases greedy_color_repeated G M.hmax S₂ R_C col₂ hRC_rep hprop₂ with ⟨col₃, hprop₃, heq₃⟩
  let S₃ := S₂ ∪ R_C
  have hcol3_S₀ : ∀ v ∈ S₀, col₃ v = col₀ v := fun v hv => by
    have hv1 : v ∈ S₁ := Finset.mem_union_left _ hv
    have hv2 : v ∈ S₂ := Finset.mem_union_left _ hv1
    rw [heq₃ v hv2, hcol2_S₀ v hv]
  let U_L := L_verts G Δ \ S₃
  have hUL_rep : ∀ v ∈ U_L, ∃ a₁ b₁ a₂ b₂,
      a₁ ∈ G.neighborFinset v ∩ S₃ ∧ b₁ ∈ G.neighborFinset v ∩ S₃ ∧
      a₂ ∈ G.neighborFinset v ∩ S₃ ∧ b₂ ∈ G.neighborFinset v ∩ S₃ ∧
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ col₃ a₁ = col₃ b₁ ∧ col₃ a₂ = col₃ b₂ ∧ col₃ a₁ ≠ col₃ a₂ :=
    fun v hv => by
      rcases hrep_lift col₃ hcol3_S₀ v (hL v (Finset.mem_sdiff.mp hv).1) with
        ⟨a₁, b₁, a₂, b₂, ha1, hb1, ha2, hb2, hab1, hab2, h1, h2, hne⟩
      have hsub : G.neighborFinset v ∩ S₀ ⊆ G.neighborFinset v ∩ S₃ :=
        Finset.inter_subset_inter Subset.rfl
          ((Finset.subset_union_left.trans Finset.subset_union_left).trans
            Finset.subset_union_left : S₀ ⊆ S₃)
      exact ⟨a₁, b₁, a₂, b₂, hsub ha1, hsub hb1, hsub ha2, hsub hb2, hab1, hab2, h1, h2, hne⟩
  rcases greedy_color_repeated G M.hmax S₃ U_L col₃ hUL_rep hprop₃ with ⟨col₄, hprop₄, _⟩
  have hcov : S₃ ∪ U_L = Finset.univ := by
    have hS1_cov : ∀ x ∈ S₁, x ∈ S₃ ∪ U_L := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hCu_cov : ∀ x ∈ C_union, x ∈ S₃ ∪ U_L := fun x hxC => by
      by_cases hx1 : x ∈ S₁
      · exact hS1_cov x hx1
      · by_cases hxR : x ∈ R_C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxR)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hxC, hx1⟩, hxR⟩)))
    refine Finset.Subset.antisymm (Finset.subset_univ _) fun v _ => ?_
    by_cases hvL : v ∈ L_verts G Δ
    · by_cases hv3 : v ∈ S₃
      · exact Finset.mem_union_left _ hv3
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvL, hv3⟩)
    · have hv_bu : v ∈ (isoCliques G Δ ∪ nearSets G Δ).biUnion id := by
        by_contra hnv
        exact hvL (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩)
      rcases Finset.mem_biUnion.mp hv_bu with ⟨S, hS, hvS⟩
      rcases Finset.mem_union.mp hS with hI | hN
      · exact hCu_cov v (Finset.mem_biUnion.mpr ⟨S, Finset.mem_union_left _ hI, hvS⟩)
      · have hs := hpick_spec S hN
        rw [hs.2.2.1] at hvS
        rcases Finset.mem_insert.mp hvS with hvu | hvC
        · by_cases hv0 : pickU S ∈ S₀
          · exact hS1_cov v (hvu ▸ Finset.mem_union_left _ hv0)
          · exact hS1_cov v (hvu ▸ Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨S, hN, rfl⟩, hv0⟩))
        · exact hCu_cov v (Finset.mem_biUnion.mpr
            ⟨pickC S, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hN, rfl⟩), hvC⟩)
  rw [hcov] at hprop₄
  exact M.hnot (colorable_of_properOn_univ G col₄ hprop₄)

section Section3

lemma avgL_sum {V ι : Type} [DecidableEq V] (q : ℕ) (L : List V)
    (S : Finset ι) (F : ι → (V → Fin q) → ℝ) (φ : V → Fin q) :
    avgL q L (fun ψ => ∑ i ∈ S, F i ψ) φ = ∑ i ∈ S, avgL q L (F i) φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avgL, sumL_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [avgL_add, ih]

lemma avgL_eq_sublist {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L L' : List V) (hnd : L.Nodup) (hnd' : L'.Nodup) (hsub : L'.toFinset ⊆ L.toFinset)
    (F : (V → Fin q) → ℝ)
    (hF : ∀ v ∉ L'.toFinset, ∀ ψ c, F (Function.update ψ v c) = F ψ)
    (φ : V → Fin q) :
    avgL q L F φ = avgL q L' F φ := by
  let L₁ := L.filter (fun v => decide (v ∈ L'.toFinset))
  let L₂ := L.filter (fun v => !decide (v ∈ L'.toFinset))
  have hp : L.Perm (L₁ ++ L₂) := list_perm_filter (fun v => decide (v ∈ L'.toFinset)) L
  have hnd₁ : L₁.Nodup := List.Nodup.filter _ hnd
  have hp₁ : L₁.Perm L' := by
    refine (List.perm_ext_iff_of_nodup hnd₁ hnd').mpr fun x => ?_
    simp only [L₁, List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
    constructor
    · rintro ⟨_, hx⟩; exact hx
    · intro hx; exact ⟨List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hx)), hx⟩
  have hinv : ∀ ψ, avgL q L₂ F ψ = F ψ := fun ψ => by
    refine avgL_invariant q hq L₂ F (fun v hv => ?_) ψ
    simp only [L₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    exact hF v hv.2
  rw [avgL_perm q hp, avgL_append]
  simp_rw [hinv]
  exact avgL_perm q hp₁ F φ

lemma avgL_cond_le {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L L₁ L₂ : List V) (hnd : L.Nodup) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hdisj : Disjoint L₁.toFinset L₂.toFinset)
    (hsub₁ : L₁.toFinset ⊆ L.toFinset) (hsub₂ : L₂.toFinset ⊆ L.toFinset)
    (E Bad₁ Bad₂ : (V → Fin q) → Prop)
    [DecidablePred E] [DecidablePred Bad₁] [DecidablePred Bad₂]
    (himp : ∀ ψ, E ψ → Bad₁ ψ ∨ (¬ Bad₁ ψ ∧ Bad₂ ψ))
    (hE : ∀ v ∉ L₁.toFinset ∪ L₂.toFinset, ∀ ψ c, E (Function.update ψ v c) ↔ E ψ)
    (hB1_only : ∀ v ∉ L₁.toFinset, ∀ ψ c, Bad₁ (Function.update ψ v c) ↔ Bad₁ ψ)
    (φ : V → Fin q) {p₁ p₂ : ℝ} (hp20 : 0 ≤ p₂)
    (hp1 : avgL q L₁ (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) φ ≤ p₁)
    (hp2 : ∀ ψ₁, ¬ Bad₁ ψ₁ → avgL q L₂ (fun ψ => if Bad₂ ψ then (1 : ℝ) else 0) ψ₁ ≤ p₂) :
    avgL q L (fun ψ => if E ψ then (1 : ℝ) else 0) φ ≤ p₁ + p₂ := by
  have hnd12 : (L₁ ++ L₂).Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb heq => by
    subst heq
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)⟩
  have hsub12 : (L₁ ++ L₂).toFinset ⊆ L.toFinset := by
    rw [List.toFinset_append]
    exact Finset.union_subset hsub₁ hsub₂
  have hred : avgL q L (fun ψ => if E ψ then (1 : ℝ) else 0) φ =
      avgL q (L₁ ++ L₂) (fun ψ => if E ψ then (1 : ℝ) else 0) φ := by
    refine avgL_eq_sublist q hq L (L₁ ++ L₂) hnd hnd12 hsub12 _ (fun v hv ψ c => ?_) φ
    rw [List.toFinset_append] at hv
    simp [hE v hv ψ c]
  rw [hred]
  have hsplit_pw : ∀ ψ, (if E ψ then (1 : ℝ) else 0) ≤
      (if Bad₁ ψ then (1 : ℝ) else 0) +
        (if ¬ Bad₁ ψ ∧ Bad₂ ψ then (1 : ℝ) else 0) := fun ψ => by
    by_cases hEψ : E ψ
    · rcases himp ψ hEψ with h1 | ⟨hn1, h2⟩
      · simp [hEψ, h1]
      · simp [hEψ, hn1, h2]
    · simp only [hEψ, ↓reduceIte]; positivity
  have hle_sum : avgL q (L₁ ++ L₂) (fun ψ => if E ψ then (1 : ℝ) else 0) φ ≤
      avgL q (L₁ ++ L₂) (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) φ +
        avgL q (L₁ ++ L₂) (fun ψ => if ¬ Bad₁ ψ ∧ Bad₂ ψ then (1 : ℝ) else 0) φ :=
    (avgL_le_avgL q hq (L₁ ++ L₂) hsplit_pw φ).trans_eq (avgL_add _ _ _ _ _)
  have h1_eq : avgL q (L₁ ++ L₂) (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) φ =
      avgL q L₁ (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) φ := by
    refine avgL_eq_sublist q hq (L₁ ++ L₂) L₁ hnd12 hnd₁ ?_ _ (fun v hv ψ c => ?_) φ
    · rw [List.toFinset_append]; exact Finset.subset_union_left
    · simp [hB1_only v hv ψ c]
  have hB1_out : ∀ v ∈ L₂.toFinset, ∀ ψ c, Bad₁ (Function.update ψ v c) ↔ Bad₁ ψ :=
    fun v hv => hB1_only v (Finset.disjoint_right.mp hdisj hv)
  have h2_le : avgL q (L₁ ++ L₂) (fun ψ => if ¬ Bad₁ ψ ∧ Bad₂ ψ then (1 : ℝ) else 0) φ ≤ p₂ := by
    rw [avgL_append]
    have hpt : ∀ ψ₁,
        avgL q L₂ (fun ψ => if ¬ Bad₁ ψ ∧ Bad₂ ψ then (1 : ℝ) else 0) ψ₁ ≤ p₂ := fun ψ₁ => by
      have hcongr : avgL q L₂ (fun ψ => if ¬ Bad₁ ψ ∧ Bad₂ ψ then (1 : ℝ) else 0) ψ₁ =
          avgL q L₂ (fun ψ => if ¬ Bad₁ ψ₁ ∧ Bad₂ ψ then (1 : ℝ) else 0) ψ₁ := by
        refine avgL_congr_on q L₂ ψ₁ fun ψ hψ => ?_
        have hiff : Bad₁ ψ ↔ Bad₁ ψ₁ := by
          have : avgL q L₂ (fun χ => if Bad₁ χ then (1 : ℝ) else 0) ψ =
              if Bad₁ ψ then (1 : ℝ) else 0 :=
            avgL_invariant q hq L₂ _ (fun v hv χ c => by
              simp [hB1_out v (List.mem_toFinset.mpr hv) χ c]) ψ
          have : avgL q L₂ (fun χ => if Bad₁ χ then (1 : ℝ) else 0) ψ₁ =
              if Bad₁ ψ₁ then (1 : ℝ) else 0 :=
            avgL_invariant q hq L₂ _ (fun v hv χ c => by
              simp [hB1_out v (List.mem_toFinset.mpr hv) χ c]) ψ₁
          rw [avgL_eq_of_eq_outside q L₂ _ hψ] at *
          by_cases h1 : Bad₁ ψ <;> by_cases h2 : Bad₁ ψ₁ <;> simp_all
        simp [hiff]
      rw [hcongr]
      by_cases hn : Bad₁ ψ₁
      · simpa [hn, avgL_const q hq] using hp20
      · have hsimp : (fun ψ => if ¬ Bad₁ ψ₁ ∧ Bad₂ ψ then (1 : ℝ) else 0) =
            (fun ψ => if Bad₂ ψ then (1 : ℝ) else 0) := by
          ext ψ; simp [hn]
        rw [hsimp]
        exact hp2 ψ₁ hn
    exact (avgL_le_avgL q hq L₁ hpt φ).trans_eq (avgL_const q hq L₁ p₂ φ)
  linarith

lemma bernoulli_one_sub_ge (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hkn : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    calc
      1 - ((k + 1 : ℕ) : ℝ) * x ≤ 1 - ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 := by linarith
      _ = (1 - (k : ℝ) * x) * (1 - x) := by push_cast; ring
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := (pow_succ (1 - x) k).symm

lemma pow_one_sub_inv_ge (q n k m : ℕ) (hq : 0 < q) (hn : n ≤ k * m) (hm : m ≤ q) :
    (1 - (m : ℝ) / q) ^ k ≤ (1 - (1 : ℝ) / q) ^ n := by
  have hqpos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hqpos]; exact_mod_cast hq
  have hm_nonneg : 0 ≤ 1 - (m : ℝ) / q := by
    have : (m : ℝ) / q ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hm)
    linarith
  have h1 : 1 - (m : ℝ) * ((1 : ℝ) / q) ≤ (1 - (1 : ℝ) / q) ^ m :=
    bernoulli_one_sub_ge ((1 : ℝ) / q) (by positivity) hq1 m
  have h1' : 1 - (m : ℝ) / q ≤ (1 - (1 : ℝ) / q) ^ m := by
    rwa [mul_one_div] at h1
  have h2 : (1 - (m : ℝ) / q) ^ k ≤ ((1 - (1 : ℝ) / q) ^ m) ^ k :=
    pow_le_pow_left₀ hm_nonneg h1' k
  rw [← pow_mul] at h2
  have hbase : 0 ≤ 1 - (1 : ℝ) / q ∧ 1 - (1 : ℝ) / q ≤ 1 :=
    ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / q by positivity]⟩
  exact h2.trans (pow_le_pow_of_le_one hbase.1 hbase.2 (by rwa [mul_comm]))

lemma one_sub_pow_Δ_ge {q Δ : ℕ} (hΔ : 10 ^ 14 ≤ Δ) (hq : q = Δ - 1) :
    (35 / 100 : ℝ) ≤ (1 - (1 : ℝ) / q) ^ Δ := by
  have hqpos : 0 < q := by omega
  let m := Δ / 16 + 1
  have hn : Δ ≤ 16 * m := by dsimp only [m]; omega
  have hm : m ≤ q := by dsimp only [m]; omega
  have h1 := pow_one_sub_inv_ge q Δ 16 m hqpos hn hm
  have hqposR : (0 : ℝ) < q := by positivity
  have hm_le : (m : ℝ) / q ≤ 63 / 1000 := by
    rw [div_le_iff₀ hqposR]
    have h16m : 1000 * m ≤ 63 * q := by dsimp only [m]; omega
    have h16mR : (1000 : ℝ) * m ≤ 63 * q := by exact_mod_cast h16m
    linarith
  have hbase : (937 / 1000 : ℝ) ≤ 1 - (m : ℝ) / q := by linarith
  have hpow : (35 / 100 : ℝ) ≤ (937 / 1000 : ℝ) ^ 16 := by norm_num
  exact hpow.trans ((pow_le_pow_left₀ (by norm_num) hbase 16).trans h1)

lemma one_sub_pow_two_three_Δ_ge {q Δ : ℕ} (hΔ : 10 ^ 14 ≤ Δ) (hq : q = Δ - 1) :
    (1 / 700 : ℝ) ≤ (1 - (2 : ℝ) / q) ^ (3 * Δ) := by
  have hqpos : 0 < q := by omega
  have hqposR : (0 : ℝ) < q := by positivity
  let m := (3 * Δ) / 100 + 1
  have hn : 3 * Δ ≤ 100 * m := by dsimp only [m]; omega
  have hmq : 2 * m ≤ q := by dsimp only [m]; omega
  have h0 : 0 ≤ 1 - (2 : ℝ) * m / q := by
    have : (2 : ℝ) * m / q ≤ 1 := by
      rw [div_le_one hqposR]; exact_mod_cast hmq
    linarith
  have h2q : (2 : ℝ) / q ≤ 1 := by
    rw [div_le_one hqposR]; have : 2 ≤ q := by omega
    exact_mod_cast this
  have hber : 1 - (m : ℝ) * ((2 : ℝ) / q) ≤ (1 - (2 : ℝ) / q) ^ m :=
    bernoulli_one_sub_ge ((2 : ℝ) / q) (by positivity) h2q m
  have hber' : 1 - (2 : ℝ) * m / q ≤ (1 - (2 : ℝ) / q) ^ m := by
    convert hber using 2; ring
  have hpow1 : (1 - (2 : ℝ) * m / q) ^ 100 ≤ (1 - (2 : ℝ) / q) ^ (100 * m) := by
    rw [mul_comm 100 m, pow_mul]
    exact pow_le_pow_left₀ h0 hber' 100
  have hpow2 : (1 - (2 : ℝ) / q) ^ (100 * m) ≤ (1 - (2 : ℝ) / q) ^ (3 * Δ) :=
    pow_le_pow_of_le_one (by linarith) (by linarith [show (0 : ℝ) ≤ 2 / q by positivity]) hn
  have hm_le : (2 : ℝ) * m / q ≤ 1 / 16 := by
    rw [div_le_iff₀ hqposR]
    have h100m : 16 * (2 * m) ≤ q := by dsimp only [m]; omega
    have h100mR : (16 : ℝ) * (2 * m) ≤ q := by exact_mod_cast h100m
    linarith
  have hbase : (15 / 16 : ℝ) ≤ 1 - (2 : ℝ) * m / q := by linarith
  have hnum : (1 / 700 : ℝ) ≤ (15 / 16 : ℝ) ^ 100 := by norm_num
  exact hnum.trans ((pow_le_pow_left₀ (by norm_num) hbase 100).trans (hpow1.trans hpow2))

lemma one_sub_pow_ge_4_5_le_half {q n : ℕ} (hΔ : 10 ^ 14 ≤ q + 1) (hn : (4 * (q + 1)) / 5 ≤ n) :
    (1 - (1 : ℝ) / q) ^ n ≤ 1 / 2 := by
  have hqpos : 0 < q := by omega
  have hqposR : (0 : ℝ) < q := by positivity
  have h1 : (1 - (1 : ℝ) / q) ^ n ≤ Real.exp (-(1 : ℝ) / q) ^ n :=
    pow_le_pow_left₀ (by
      have : (1 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast hqpos)
      linarith)
      (by simpa [neg_div] using one_sub_le_exp_neg ((1 : ℝ) / q)) n
  rw [← Real.exp_nat_mul] at h1
  have h45 : (4 / 5 : ℝ) ≤ (n : ℝ) / q := by
    rw [le_div_iff₀ hqposR]
    have h5n : 4 * q ≤ 5 * n := by omega
    linarith [show (4 : ℝ) * q ≤ 5 * n from by exact_mod_cast h5n]
  have hexp_le : Real.exp ((n : ℝ) * (-(1 : ℝ) / q)) ≤ Real.exp (-(4 / 5 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have heq : (n : ℝ) * (-(1 : ℝ) / q) = -((n : ℝ) / q) := by ring
    rw [heq, neg_le_neg_iff]
    exact h45
  have hsum : ∑ i ∈ Finset.range 4, (4 / 5 : ℝ) ^ i / i.factorial ≤ Real.exp (4 / 5 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hge2 : (2 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
    have hval : (2 : ℝ) ≤ ∑ i ∈ Finset.range 4, (4 / 5 : ℝ) ^ i / i.factorial := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    exact hval.trans hsum
  have hhalf : Real.exp (-(4 / 5 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hge2).trans (by norm_num)
  exact h1.trans (hexp_le.trans hhalf)

lemma avgL_prod_avoid {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (kills : V → Finset (Fin q))
    (hk : ∀ v ∈ L, (kills v).card ≤ q) (φ : V → Fin q) :
    avgL q L (fun ψ => ∏ v ∈ L.toFinset, if ψ v ∈ kills v then (0 : ℝ) else 1) φ =
      ∏ v ∈ L.toFinset, (1 - ((kills v).card : ℝ) / q) := by
  induction L generalizing φ with
  | nil => simp [avgL, sumL]
  | cons v rest ih =>
    have hnd_p := List.nodup_cons.mp hnd
    have hv_not : v ∉ rest := hnd_p.1
    have hnd_r := hnd_p.2
    have hqpos : (0 : ℝ) < q := by positivity
    simp only [avgL, sumL, List.length_cons, pow_succ', List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hv_not)]
    have hcongr : ∀ c : Fin q,
        sumL q rest (fun ψ => ∏ w ∈ insert v rest.toFinset,
          if ψ w ∈ kills w then (0 : ℝ) else 1) (Function.update φ v c) =
          (if c ∈ kills v then (0 : ℝ) else 1) *
            sumL q rest (fun ψ => ∏ w ∈ rest.toFinset,
              if ψ w ∈ kills w then (0 : ℝ) else 1) (Function.update φ v c) := fun c => by
      have h1 : ∀ ψ : V → Fin q, (∀ u ∉ rest, ψ u = Function.update φ v c u) →
          (∏ w ∈ insert v rest.toFinset, if ψ w ∈ kills w then (0 : ℝ) else 1) =
            (if c ∈ kills v then (0 : ℝ) else 1) *
              (∏ w ∈ rest.toFinset, if ψ w ∈ kills w then (0 : ℝ) else 1) := fun ψ hψ => by
        have hvv : ψ v = c := (hψ v hv_not).trans (Function.update_self v c φ)
        rw [Finset.prod_insert (by simpa using hv_not), hvv]
      have hsc := sumL_congr_on q rest (Function.update φ v c)
        (G := fun ψ => (if c ∈ kills v then (0 : ℝ) else 1) *
          ∏ w ∈ rest.toFinset, if ψ w ∈ kills w then (0 : ℝ) else 1) h1
      rw [hsc, sumL_smul]
    simp_rw [hcongr]
    have hih_sum : ∀ c : Fin q,
        sumL q rest (fun ψ => ∏ w ∈ rest.toFinset, if ψ w ∈ kills w then (0 : ℝ) else 1)
          (Function.update φ v c) =
          (q : ℝ) ^ rest.length * ∏ w ∈ rest.toFinset, (1 - ((kills w).card : ℝ) / q) :=
      fun c => by
        have hc := ih hnd_r (fun w hw => hk w (by simp [hw])) (Function.update φ v c)
        simp only [avgL] at hc
        have hpow_ne : (q : ℝ) ^ rest.length ≠ 0 := pow_ne_zero _ hqpos.ne'
        exact ((div_eq_iff hpow_ne).mp hc).trans (mul_comm _ _)
    simp_rw [hih_sum, ← Finset.sum_mul]
    have hsum_c : (∑ c : Fin q, if c ∈ kills v then (0 : ℝ) else 1) =
        (q : ℝ) - ((kills v).card : ℝ) := by
      have hc1 : ∑ c : Fin q, (if c ∈ kills v then (1 : ℝ) else 0) = ((kills v).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
      have hc01 : ∀ c : Fin q, (if c ∈ kills v then (0 : ℝ) else 1) +
          (if c ∈ kills v then (1 : ℝ) else 0) = 1 := fun c => by split_ifs <;> norm_num
      have hc2 : ∑ c : Fin q, ((if c ∈ kills v then (0 : ℝ) else 1) +
          (if c ∈ kills v then (1 : ℝ) else 0)) = (q : ℝ) := by
        simp [hc01]
      rw [Finset.sum_add_distrib, hc1] at hc2
      linarith
    rw [hsum_c]
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    have hpow_ne : (q : ℝ) ^ rest.length ≠ 0 := pow_ne_zero _ hqne
    field_simp [hqne, hpow_ne]

lemma avgL_avoid_eq {V : Type} [DecidableEq V] (q : ℕ) (hq : 0 < q)
    (L : List V) (hnd : L.Nodup) (c : Fin q) (φ : V → Fin q) :
    avgL q L (fun ψ => if ∀ v ∈ L, ψ v ≠ c then (1 : ℝ) else 0) φ =
      (1 - (1 : ℝ) / q) ^ L.length := by
  have hk : ∀ v ∈ L, ({c} : Finset (Fin q)).card ≤ q := fun _ _ => by simp; omega
  have h1 := avgL_prod_avoid q hq L hnd (fun _ => {c}) hk φ
  have hcongr : (fun ψ : V → Fin q => if ∀ v ∈ L, ψ v ≠ c then (1 : ℝ) else 0) =
      (fun ψ => ∏ v ∈ L.toFinset, if ψ v ∈ ({c} : Finset (Fin q)) then (0 : ℝ) else 1) := by
    ext ψ
    by_cases h : ∀ v ∈ L, ψ v ≠ c
    · simp only [eq_true h, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun v hv => by
        have hvL : v ∈ L := List.mem_toFinset.mp hv
        by_cases hvc : ψ v = c
        · exact absurd hvc (h v hvL)
        · simp [hvc]
    · simp only [h, ↓reduceIte]
      push Not at h
      rcases h with ⟨w, hwL, hwc⟩
      symm
      exact Finset.prod_eq_zero (List.mem_toFinset.mpr hwL) (by simp [hwc])
  rw [hcongr, h1]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.prod_const,
    List.toFinset_card_of_nodup hnd]

lemma avgL_avoid_pair {V : Type} [DecidableEq V] (q : ℕ) (hq2 : 2 ≤ q)
    (L : List V) (hnd : L.Nodup) {c₁ c₂ : Fin q} (hc12 : c₁ ≠ c₂) (φ : V → Fin q) :
    avgL q L (fun ψ => if ∀ v ∈ L, ψ v ≠ c₁ ∧ ψ v ≠ c₂ then (1 : ℝ) else 0) φ =
      (1 - (2 : ℝ) / q) ^ L.length := by
  have hq : 0 < q := by omega
  have hc2 : ({c₁, c₂} : Finset (Fin q)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hc12
  have hk : ∀ v ∈ L, ({c₁, c₂} : Finset (Fin q)).card ≤ q := fun _ _ => by omega
  have h1 := avgL_prod_avoid q hq L hnd (fun _ => {c₁, c₂}) hk φ
  have hcongr : (fun ψ : V → Fin q =>
      if ∀ v ∈ L, ψ v ≠ c₁ ∧ ψ v ≠ c₂ then (1 : ℝ) else 0) =
      (fun ψ => ∏ v ∈ L.toFinset, if ψ v ∈ ({c₁, c₂} : Finset (Fin q)) then (0 : ℝ) else 1) := by
    ext ψ
    by_cases h : ∀ v ∈ L, ψ v ≠ c₁ ∧ ψ v ≠ c₂
    · simp only [eq_true h, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun v hv => by
        have hvc := h v (List.mem_toFinset.mp hv)
        split_ifs with hmem
        · rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact absurd h1 hvc.1
          · exact absurd (Finset.mem_singleton.mp h2) hvc.2
        · rfl
    · simp only [h, ↓reduceIte]
      push Not at h
      rcases h with ⟨w, hwL, hwc⟩
      symm
      refine Finset.prod_eq_zero (List.mem_toFinset.mpr hwL) ?_
      by_cases h1w : ψ w = c₁
      · simp [h1w]
      · have h2w : ψ w = c₂ := by by_contra h2; exact h2 (hwc h1w)
        simp [h2w]
  rw [hcongr, h1]
  simp only [hc2, Nat.cast_ofNat, Finset.prod_const, List.toFinset_card_of_nodup hnd]

lemma prob_near_bad {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) (hC : C ∈ bigCliques G Δ)
    (u : V) (hu_ge : (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ C).card) :
    let q := Δ - 1
    let hq : 0 < q := by have := M.hΔ; omega
    let R := G.neighborFinset u ∩ C
    avgL q Finset.univ.toList
      (fun ψ : V → Fin q => if R.card ≤ (R.image ψ).card then (1 : ℝ) else 0)
      (fun _ => ⟨0, hq⟩) ≤ Real.exp (-(Δ : ℝ) / 800) := by
  intro q hq R
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC).2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  have hR_le : R.card ≤ Δ := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  let L := R.toList
  have hnd : L.Nodup := Finset.nodup_toList R
  have hsub : L.toFinset ⊆ Finset.univ.toList.toFinset := by simp
  have hred : avgL q Finset.univ.toList
      (fun ψ => if R.card ≤ (R.image ψ).card then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) =
      avgL q L (fun ψ => if R.card ≤ (R.image ψ).card then (1 : ℝ) else 0)
        (fun _ => ⟨0, hq⟩) := by
    refine avgL_eq_sublist q hq _ L (Finset.nodup_toList _) hnd hsub _ (fun v hv ψ c => ?_) _
    have hvR : v ∉ R := by simpa [L] using hv
    have him : R.image (Function.update ψ v c) = R.image ψ :=
      Finset.image_congr fun x hx =>
        Function.update_of_ne (fun h : x = v => hvR (h ▸ hx)) c ψ
    rw [him]
  rw [hred]
  let F : (V → Fin q) → ℝ := fun ψ => -((R.image ψ).card : ℝ)
  have hlip : ∀ v ∈ L, ∀ ψ a b, |F (Function.update ψ v a) - F (Function.update ψ v b)| ≤ 1 :=
    fun v hv ψ a b => by
      have hvR : v ∈ R := by
        dsimp only [L] at hv
        exact Finset.mem_toList.mp hv
      have hcard_bnd : ∀ d : Fin q,
          ((R.erase v).image ψ).card ≤ (R.image (Function.update ψ v d)).card ∧
          (R.image (Function.update ψ v d)).card ≤ ((R.erase v).image ψ).card + 1 := fun d => by
        have h1 : R = insert v (R.erase v) := (Finset.insert_erase hvR).symm
        have him : R.image (Function.update ψ v d) =
            insert d ((R.erase v).image ψ) := by
          conv_lhs => rw [h1]
          rw [Finset.image_insert, Function.update_self]
          congr 1
          exact Finset.image_congr fun x hx =>
            Function.update_of_ne (Finset.mem_erase.mp hx).1 d ψ
        rw [him]
        by_cases hd : d ∈ (R.erase v).image ψ
        · rw [Finset.insert_eq_of_mem hd]; exact ⟨le_rfl, Nat.le_succ _⟩
        · rw [Finset.card_insert_of_notMem hd]; exact ⟨Nat.le_succ _, le_rfl⟩
      have hda := hcard_bnd a
      have hdb := hcard_bnd b
      have h1 : ((R.erase v).image ψ).card ≤ (R.image (Function.update ψ v a)).card := hda.1
      have h2 : (R.image (Function.update ψ v a)).card ≤ ((R.erase v).image ψ).card + 1 := hda.2
      have h3 : ((R.erase v).image ψ).card ≤ (R.image (Function.update ψ v b)).card := hdb.1
      have h4 : (R.image (Function.update ψ v b)).card ≤ ((R.erase v).image ψ).card + 1 := hdb.2
      dsimp only [F]
      rw [abs_le]
      constructor <;> linarith [show (((R.erase v).image ψ).card : ℝ) ≤
        ((R.image (Function.update ψ v a)).card : ℝ) from by exact_mod_cast h1,
        show ((R.image (Function.update ψ v a)).card : ℝ) ≤
          (((R.erase v).image ψ).card : ℝ) + 1 from by exact_mod_cast h2,
        show (((R.erase v).image ψ).card : ℝ) ≤
          ((R.image (Function.update ψ v b)).card : ℝ) from by exact_mod_cast h3,
        show ((R.image (Function.update ψ v b)).card : ℝ) ≤
          (((R.erase v).image ψ).card : ℝ) + 1 from by exact_mod_cast h4]
  have havg_im : avgL q L (fun ψ => ((R.image ψ).card : ℝ)) (fun _ => ⟨0, hq⟩) ≤
      (65 / 100 : ℝ) * Δ := by
    have heq : (fun ψ : V → Fin q => ((R.image ψ).card : ℝ)) =
        fun ψ => ∑ c : Fin q, (1 - if ∀ w ∈ L, ψ w ≠ c then (1 : ℝ) else 0) := by
      ext ψ
      have hcard_eq : (R.image ψ).card =
          (Finset.univ.filter fun c : Fin q => c ∈ R.image ψ).card := by
        congr 1; ext c; simp
      rw [hcard_eq, Finset.card_eq_sum_ones, Nat.cast_sum]
      have hstep1 : (∑ c : Fin q, (if c ∈ R.image ψ then (1 : ℝ) else 0)) =
          ∑ c : Fin q, (1 - if ∀ w ∈ L, ψ w ≠ c then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c ∈ R.image ψ
        · have hex : ¬ ∀ w ∈ L, ψ w ≠ c := by
            rcases Finset.mem_image.mp hc with ⟨w, hw, hwc⟩
            exact fun hall => hall w (Finset.mem_toList.mpr hw) hwc
          split_ifs; norm_num
        · have hall : ∀ w ∈ L, ψ w ≠ c := fun w hw hwc =>
            hc (Finset.mem_image.mpr ⟨w, Finset.mem_toList.mp hw, hwc⟩)
          split_ifs; norm_num
      have hstep0 : (∑ x ∈ (Finset.univ.filter fun c : Fin q => c ∈ R.image ψ), (1 : ℝ)) =
          ∑ c : Fin q, if c ∈ R.image ψ then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]
      simpa using hstep0.trans hstep1
    rw [heq, avgL_sum]
    have hterm : ∀ c : Fin q,
        avgL q L (fun ψ => (1 : ℝ) - if ∀ w ∈ L, ψ w ≠ c then (1 : ℝ) else 0)
          (fun _ => ⟨0, hq⟩) = 1 - (1 - (1 : ℝ) / q) ^ R.card := fun c => by
      have hav : avgL q L (fun ψ => if ∀ w ∈ L, ψ w ≠ c then (1 : ℝ) else 0)
          (fun _ => ⟨0, hq⟩) = (1 - (1 : ℝ) / q) ^ L.length := by
        convert avgL_avoid_eq q hq L hnd c (fun _ => ⟨0, hq⟩)
      rw [avgL_sub, avgL_const q hq, hav]
      simp [L]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_ge : (35 / 100 : ℝ) ≤ (1 - (1 : ℝ) / q) ^ R.card := by
      have hΔ1 := one_sub_pow_Δ_ge M.hΔ (rfl : q = Δ - 1)
      have hqposR : (0 : ℝ) < q := by positivity
      have hb0 : 0 ≤ 1 - (1 : ℝ) / q := by
        have : (1 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast hq)
        linarith
      have hb1 : 1 - (1 : ℝ) / q ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / q by positivity]
      exact hΔ1.trans (pow_le_pow_of_le_one hb0 hb1 hR_le)
    have hq_le_Δ : (q : ℝ) ≤ Δ := by exact_mod_cast Nat.sub_le Δ 1
    nlinarith [show (0 : ℝ) ≤ q from by positivity]
  have havg_F : -(65 / 100 : ℝ) * Δ ≤ avgL q L F (fun _ => ⟨0, hq⟩) := by
    have hneg : avgL q L F (fun _ => ⟨0, hq⟩) =
        -avgL q L (fun ψ => ((R.image ψ).card : ℝ)) (fun _ => ⟨0, hq⟩) := by
      have heqF : F = fun ψ => (-1 : ℝ) * ((R.image ψ).card : ℝ) := by ext ψ; simp [F]
      rw [heqF, avgL_smul]; ring
    linarith
  have hR_pos : 0 < (R.card : ℝ) := by
    dsimp only [R]
    have := M.hΔ
    have : 0 < (G.neighborFinset u ∩ C).card := by omega
    exact_mod_cast this
  let s : ℝ := (Δ : ℝ) / 10
  have hs0 : 0 ≤ s := by positivity
  have hvar : ∑ _v ∈ L.toFinset, (1 : ℝ) ^ 2 ≤ (R.card : ℝ) := by
    simp [L]
  have hstep : ∀ _v ∈ L, (s / (4 * (R.card : ℝ))) * 1 ≤ 1 / 2 := fun _ _ => by
    have hR_geR : (7 / 10 : ℝ) * Δ ≤ R.card := by
      dsimp only [R]
      have h5R : 7 * Δ ≤ 10 * (G.neighborFinset u ∩ C).card := by have := M.hΔ; omega
      have h5RR : (7 : ℝ) * Δ ≤ 10 * ((G.neighborFinset u ∩ C).card : ℝ) := by
        exact_mod_cast h5R
      linarith
    have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
    rw [mul_one, div_le_iff₀ (by positivity)]
    dsimp only [s]
    linarith
  have hmc := mcdiarmid_lower q hq L hnd F (fun _ => 1) (fun _ _ => zero_le_one) hlip
    hs0 hR_pos hvar hstep (fun _ => ⟨0, hq⟩)
  have hdom : avgL q L (fun ψ => if R.card ≤ (R.image ψ).card then (1 : ℝ) else 0)
      (fun _ => ⟨0, hq⟩) ≤
      avgL q L (fun ψ => if F ψ ≤ avgL q L F (fun _ => ⟨0, hq⟩) - s then (1 : ℝ) else 0)
        (fun _ => ⟨0, hq⟩) := by
    refine avgL_le_avgL q hq L (fun ψ => ?_) _
    by_cases hrc : R.card ≤ (R.image ψ).card
    · have hF_le : F ψ ≤ avgL q L F (fun _ => ⟨0, hq⟩) - s := by
        have h1 : (79 / 100 : ℝ) * Δ ≤ R.card := by
          dsimp only [R]
          have h5 : 79 * Δ ≤ 100 * (G.neighborFinset u ∩ C).card := by have := M.hΔ; omega
          have h5R : (79 : ℝ) * Δ ≤ 100 * ((G.neighborFinset u ∩ C).card : ℝ) := by
            exact_mod_cast h5
          linarith
        have h2 : (R.card : ℝ) ≤ ((R.image ψ).card : ℝ) := by exact_mod_cast hrc
        dsimp only [F, s] at *; linarith
      simp [hrc, hF_le]
    · simp only [hrc, ↓reduceIte]; split_ifs <;> norm_num
  have hexp_le : Real.exp (-s ^ 2 / (8 * (R.card : ℝ))) ≤ Real.exp (-(Δ : ℝ) / 800) := by
    refine Real.exp_le_exp.mpr ?_
    have hR_leR : (R.card : ℝ) ≤ Δ := by exact_mod_cast hR_le
    have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [s]
    nlinarith
  exact hdom.trans (hmc.trans hexp_le)

def lvertBall2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v) ∪ (G.neighborFinset v).biUnion fun w => G.neighborFinset w

lemma mem_lvertBall2_of_nbr {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v w z : V} (hw : w ∈ G.neighborFinset v) (hz : z ∈ G.neighborFinset w) :
    z ∈ lvertBall2 G v :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)

lemma card_lvertBall2_le {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmax : G.maxDegree ≤ Δ) (v : V) :
    (lvertBall2 G v).card ≤ 1 + Δ + Δ ^ 2 := by
  have h1 : (insert v (G.neighborFinset v)).card ≤ 1 + Δ := by
    have hd := (G.degree_le_maxDegree v).trans hmax
    rw [← G.card_neighborFinset_eq_degree] at hd
    exact (Finset.card_insert_le _ _).trans (by omega)
  have h2 : ((G.neighborFinset v).biUnion fun w => G.neighborFinset w).card ≤ Δ ^ 2 := by
    have hu := Finset.card_biUnion_le (s := G.neighborFinset v) (t := fun w => G.neighborFinset w)
    have hs : ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).card ≤
        ∑ _w ∈ G.neighborFinset v, Δ := Finset.sum_le_sum fun w _ => by
      rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree w).trans hmax
    rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree] at hs
    have hd := (G.degree_le_maxDegree v).trans hmax
    calc
      ((G.neighborFinset v).biUnion fun w => G.neighborFinset w).card ≤ (G.degree v) * Δ :=
        hu.trans hs
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ hd
      _ = Δ ^ 2 := (sq Δ).symm
  exact (Finset.card_union_le _ _).trans (by omega)

lemma prob_lvert_bad {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (v : V) (hv : v ∈ L_verts G Δ) :
    let q := Δ - 1
    let hq : 0 < q := by have := M.hΔ; omega
    avgL q Finset.univ.toList
      (fun ψ : V → Fin q =>
        if ¬ (∃ c₁ c₂ : Fin q, c₁ ≠ c₂ ∧
          2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₁).card ∧
          2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₂).card)
        then (1 : ℝ) else 0)
      (fun _ => ⟨0, hq⟩) ≤ 2 * Real.exp (-(Δ : ℝ) / 3000000) := by
  intro q hq
  rcases lemma_3_4 M hv with ⟨P, hP_sub, hP_na, hP_card⟩
  let Nv := G.neighborFinset v
  let B2 := lvertBall2 G v
  let Out := B2 \ Nv
  let L₁ := Nv.toList
  let L₂ := Out.toList
  have hnd₁ : L₁.Nodup := Finset.nodup_toList Nv
  have hnd₂ : L₂.Nodup := Finset.nodup_toList Out
  have hdisj12 : Disjoint L₁.toFinset L₂.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [L₁, L₂, Out, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff] at hx1 hx2
    exact hx2.2 hx1
  have hNv_le : Nv.card ≤ Δ := by
    dsimp only [Nv]; rw [G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree v).trans M.hmax
  have hNv_pos : 0 < Nv.card := by
    dsimp only [Nv]; rw [G.card_neighborFinset_eq_degree]
    have := mince_min_degree M v; have := M.hΔ; omega
  let goodCols : (V → Fin q) → Finset (Fin q) := fun ψ =>
    Finset.univ.filter fun c => ∃ e ∈ P, (Nv.filter fun w => ψ w = c) = e
  let Bad₁ : (V → Fin q) → Prop := fun ψ => (goodCols ψ).card ≤ Δ / 300
  let Bad₂ : (V → Fin q) → Prop := fun ψ =>
    ¬ (∃ c₁ c₂ : Fin q, c₁ ≠ c₂ ∧
      2 ≤ (Nv.filter fun w => unconflict G ψ w = some c₁).card ∧
      2 ≤ (Nv.filter fun w => unconflict G ψ w = some c₂).card)
  have hB1_only : ∀ u ∉ L₁.toFinset, ∀ ψ c, Bad₁ (Function.update ψ u c) ↔ Bad₁ ψ := by
    intro u hu ψ c
    have huN : u ∉ Nv := by simpa [L₁] using hu
    have heq : goodCols (Function.update ψ u c) = goodCols ψ := by
      ext col
      simp only [goodCols, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf : Nv.filter (fun w => Function.update ψ u c w = col) =
          Nv.filter (fun w => ψ w = col) :=
        Finset.filter_congr fun w hw => by
          have hwu : w ≠ u := fun h => huN (h ▸ hw)
          rw [Function.update_of_ne hwu]
      rw [hf]
    simp [Bad₁, heq]
  have hE_supp : ∀ u ∉ L₁.toFinset ∪ L₂.toFinset, ∀ ψ c,
      Bad₂ (Function.update ψ u c) ↔ Bad₂ ψ := by
    intro u hu ψ c
    have huB : u ∉ B2 := fun h => by
      have hu' : u ∉ Nv ∪ Out := by simpa [L₁, L₂] using hu
      by_cases huN : u ∈ Nv
      · exact hu' (Finset.mem_union_left _ huN)
      · exact hu' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, huN⟩))
    have hunc : ∀ w ∈ Nv, unconflict G (Function.update ψ u c) w = unconflict G ψ w :=
      fun w hw => by
        have hwB : w ∈ B2 := Finset.mem_union_left _ (Finset.mem_insert_of_mem hw)
        have huw : u ≠ w := fun h => huB (h ▸ hwB)
        have h1 : (∃ z ∈ G.neighborFinset w, Function.update ψ u c z =
            Function.update ψ u c w) ↔ ∃ z ∈ G.neighborFinset w, ψ z = ψ w := by
          constructor
          · rintro ⟨z, hz, heq⟩
            have hzB : z ∈ B2 := mem_lvertBall2_of_nbr G hw hz
            have huz : u ≠ z := fun h => huB (h ▸ hzB)
            rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm] at heq
            exact ⟨z, hz, heq⟩
          · rintro ⟨z, hz, heq⟩
            have hzB : z ∈ B2 := mem_lvertBall2_of_nbr G hw hz
            have huz : u ≠ z := fun h => huB (h ▸ hzB)
            exact ⟨z, hz, by
              rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm]; exact heq⟩
        by_cases hcnd : ∃ z ∈ G.neighborFinset w, ψ z = ψ w
        · have hcnd' := h1.mpr hcnd
          rw [(unconflict_eq_none_iff G _ w).mpr hcnd',
            (unconflict_eq_none_iff G ψ w).mpr hcnd]
        · have hcnd' : ¬ ∃ z ∈ G.neighborFinset w,
              Function.update ψ u c z = Function.update ψ u c w := fun h => hcnd (h1.mp h)
          have hs1 : unconflict G ψ w = some (ψ w) :=
            (unconflict_eq_some_iff G ψ w (ψ w)).mpr ⟨rfl, fun z hz heq => hcnd ⟨z, hz, heq⟩⟩
          have hs2 : unconflict G (Function.update ψ u c) w = some (ψ w) :=
            (unconflict_eq_some_iff G (Function.update ψ u c) w (ψ w)).mpr
              ⟨(Function.update_of_ne huw.symm c ψ).symm,
                fun z hz heq => hcnd' ⟨z, hz, heq⟩⟩
          rw [hs1, hs2]
    have heq_f : ∀ col : Fin q,
        Nv.filter (fun w => unconflict G (Function.update ψ u c) w = some col) =
          Nv.filter (fun w => unconflict G ψ w = some col) := fun col =>
      Finset.filter_congr fun w hw => by rw [hunc w hw]
    simp [Bad₂, heq_f]
  have hp1 : avgL q L₁ (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤
      Real.exp (-(Δ : ℝ) / 2880000) := by
    let F : (V → Fin q) → ℝ := fun ψ => ((goodCols ψ).card : ℝ)
    have hlip : ∀ u ∈ L₁, ∀ ψ a b, |F (Function.update ψ u a) - F (Function.update ψ u b)| ≤ 2 :=
      fun u _ ψ a b => by
        let G₁ := goodCols (Function.update ψ u a)
        let G₂ := goodCols (Function.update ψ u b)
        have hdiff : ∀ col, col ∈ G₁ → col ∉ G₂ → col = a ∨ col = b := fun col hc1 hc2 => by
          by_contra hnab
          push Not at hnab
          apply hc2
          have h1 := (Finset.mem_filter.mp hc1).2
          have hfeq : Nv.filter (fun w => Function.update ψ u b w = col) =
              Nv.filter (fun w => Function.update ψ u a w = col) := by
            ext w
            simp only [Finset.mem_filter]
            by_cases hwu : w = u
            · subst hwu; simp only [Function.update_self, hnab.1.symm, hnab.2.symm]
            · simp [Function.update_of_ne hwu]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ h1⟩
        have hdiff' : ∀ col, col ∈ G₂ → col ∉ G₁ → col = a ∨ col = b := fun col hc2 hc1 => by
          by_contra hnab
          push Not at hnab
          apply hc1
          have h2 := (Finset.mem_filter.mp hc2).2
          have hfeq : Nv.filter (fun w => Function.update ψ u a w = col) =
              Nv.filter (fun w => Function.update ψ u b w = col) := by
            ext w
            simp only [Finset.mem_filter]
            by_cases hwu : w = u
            · subst hwu; simp only [Function.update_self, hnab.1.symm, hnab.2.symm]
            · simp [Function.update_of_ne hwu]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq ▸ h2⟩
        have hs12 : (G₁ \ G₂).card ≤ 2 := by
          have hs : G₁ \ G₂ ⊆ {a, b} := fun col hc => by
            rcases hdiff col (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2 with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _ |>.trans (by simp))
        have hs21 : (G₂ \ G₁).card ≤ 2 := by
          have hs : G₂ \ G₁ ⊆ {a, b} := fun col hc => by
            rcases hdiff' col (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2 with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _ |>.trans (by simp))
        have hi1 := Finset.card_sdiff_add_card_inter G₁ G₂
        have hi2 := Finset.card_sdiff_add_card_inter G₂ G₁
        rw [Finset.inter_comm] at hi2
        dsimp only [F]
        have heq_sub : (G₁.card : ℝ) - (G₂.card : ℝ) =
            ((G₁ \ G₂).card : ℝ) - ((G₂ \ G₁).card : ℝ) := by
          have h1R : ((G₁ \ G₂).card : ℝ) + ((G₁ ∩ G₂).card : ℝ) = (G₁.card : ℝ) := by
            exact_mod_cast hi1
          have h2R : ((G₂ \ G₁).card : ℝ) + ((G₁ ∩ G₂).card : ℝ) = (G₂.card : ℝ) := by
            exact_mod_cast hi2
          linarith
        rw [heq_sub, abs_le]
        have h10 : ((G₁ \ G₂).card : ℝ) ≤ 2 := by exact_mod_cast hs12
        have h20 : ((G₂ \ G₁).card : ℝ) ≤ 2 := by exact_mod_cast hs21
        constructor <;> linarith [show (0 : ℝ) ≤ (G₁ \ G₂).card from by positivity,
          show (0 : ℝ) ≤ (G₂ \ G₁).card from by positivity]
    let hitP : Finset V → (V → Fin q) → Prop := fun e ψ =>
      ∃ c : Fin q, (∀ z ∈ e, ψ z = c) ∧ (∀ z ∈ Nv \ e, ψ z ≠ c)
    have hhit_le : ∀ ψ, ∑ e ∈ P, (if hitP e ψ then (1 : ℝ) else 0) ≤ F ψ := fun ψ => by
      have hsub_inj : ∀ e ∈ P, hitP e ψ → ∃ c ∈ goodCols ψ, (Nv.filter fun w => ψ w = c) = e :=
        fun e he ⟨c, hc1, hc2⟩ => by
          have hfeq : Nv.filter (fun w => ψ w = c) = e := by
            ext w
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hwN, hwc⟩
              by_contra hwe
              exact hc2 w (Finset.mem_sdiff.mpr ⟨hwN, hwe⟩) hwc
            · intro hwe
              exact ⟨Finset.mem_powersetCard.mp (hP_sub he) |>.1 hwe, hc1 w hwe⟩
          exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, hfeq⟩⟩, hfeq⟩
      have h_ex : ∀ e : Finset V, ∃ c : Fin q,
          e ∈ P ∧ hitP e ψ → c ∈ goodCols ψ ∧ (Nv.filter fun w => ψ w = c) = e := fun e => by
        by_cases h : e ∈ P ∧ hitP e ψ
        · obtain ⟨c, hc1, hc2⟩ := hsub_inj e h.1 h.2
          exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
        · exact ⟨⟨0, hq⟩, fun h' => absurd h' h⟩
      let pick : Finset V → Fin q := fun e => Classical.choose (h_ex e)
      have hpick : ∀ e ∈ P, hitP e ψ →
          pick e ∈ goodCols ψ ∧ (Nv.filter fun w => ψ w = pick e) = e := fun e heP hh =>
        Classical.choose_spec (h_ex e) ⟨heP, hh⟩
      have hcard_le : (P.filter fun e => hitP e ψ).card ≤ (goodCols ψ).card := by
        refine Finset.card_le_card_of_injOn pick
          (fun e he => by
            have he' := Finset.mem_filter.mp he
            exact (hpick e he'.1 he'.2).1)
          (fun e₁ he1 e₂ he2 hfeq => by
            have h1 := Finset.mem_filter.mp he1
            have h2 := Finset.mem_filter.mp he2
            have hs1 := (hpick e₁ h1.1 h1.2).2
            have hs2 := (hpick e₂ h2.1 h2.2).2
            rw [← hs1, hfeq, hs2])
      have hsum_eq : (∑ e ∈ P, (if hitP e ψ then (1 : ℝ) else 0)) =
          ((P.filter fun e => hitP e ψ).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
      rw [hsum_eq]
      dsimp only [F]
      exact_mod_cast hcard_le
    have hhit_avg : ∀ e ∈ P,
        (35 / 100 : ℝ) / Δ ≤ avgL q L₁ (fun ψ => if hitP e ψ then (1 : ℝ) else 0)
          (fun _ => ⟨0, hq⟩) := fun e he => by
      have he_card : e.card = 2 := (Finset.mem_powersetCard.mp (hP_sub he)).2
      have he_sub : e ⊆ Nv := (Finset.mem_powersetCard.mp (hP_sub he)).1
      let L_e := e.toList
      let L_r := (Nv \ e).toList
      have hnd_e : L_e.Nodup := Finset.nodup_toList e
      have hnd_r : L_r.Nodup := Finset.nodup_toList (Nv \ e)
      have hnd_er : (L_e ++ L_r).Nodup :=
          List.nodup_append.mpr ⟨hnd_e, hnd_r, fun a ha b hb heq => by
        subst heq
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)⟩
      have hperm : L₁.Perm (L_e ++ L_r) := by
        refine (List.perm_ext_iff_of_nodup hnd₁ hnd_er).mpr fun x => ?_
        simp only [L₁, L_e, L_r, List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hxe : x ∈ e; exact Or.inl hxe; exact Or.inr ⟨hx, hxe⟩
        · rintro (h1 | ⟨h1, _⟩); exact he_sub h1; exact h1
      rw [avgL_perm q hperm, avgL_append]
      rcases Finset.card_eq_two.mp he_card with ⟨x, y, hxy, he_eq⟩
      have hx_e : x ∈ e := by rw [he_eq]; exact Finset.mem_insert_self x {y}
      have hy_e : y ∈ e := by
        rw [he_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hperm_e : L_e.Perm [x, y] := by
        refine (List.perm_ext_iff_of_nodup hnd_e (by simp [hxy])).mpr fun z => ?_
        simp only [L_e, Finset.mem_toList]
        rw [he_eq]
        simp
      have hx_nr : x ∉ L_r := by
        simp only [L_r, Finset.mem_toList, Finset.mem_sdiff]
        exact fun h => h.2 hx_e
      have hy_nr : y ∉ L_r := by
        simp only [L_r, Finset.mem_toList, Finset.mem_sdiff]
        exact fun h => h.2 hy_e
      have hxy_sub : ∀ ψ₁ : V → Fin q,
          avgL q L_r (fun ψ => if hitP e ψ then (1 : ℝ) else 0) ψ₁ =
            if ψ₁ x = ψ₁ y then (1 - (1 : ℝ) / q) ^ (Nv \ e).card else 0 := fun ψ₁ => by
        by_cases hsame : ψ₁ x = ψ₁ y
        · have hcongr : avgL q L_r (fun ψ => if hitP e ψ then (1 : ℝ) else 0) ψ₁ =
              avgL q L_r (fun ψ => if ∀ z ∈ L_r, ψ z ≠ ψ₁ x then (1 : ℝ) else 0) ψ₁ := by
            refine avgL_congr_on q L_r ψ₁ fun ψ hψ => ?_
            have hx_eq : ψ x = ψ₁ x := hψ x hx_nr
            have hy_eq : ψ y = ψ₁ x := (hψ y hy_nr).trans hsame.symm
            have he_all : ∀ z ∈ e, ψ z = ψ₁ x := fun z hz => by
              rw [he_eq] at hz
              rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact hx_eq
              · rw [Finset.mem_singleton.mp hz2]; exact hy_eq
            have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
            have hiff : hitP e ψ ↔ ∀ z ∈ L_r, ψ z ≠ ψ₁ x := by
              constructor
              · rintro ⟨c, hc1, hc2⟩ z hz
                have hc_eq : c = ψ₁ x := by
                  rcases he_ne with ⟨z0, hz0⟩
                  exact (hc1 z0 hz0).symm.trans (he_all z0 hz0)
                subst hc_eq
                exact hc2 z (Finset.mem_toList.mp hz)
              · intro hall
                exact ⟨ψ₁ x, he_all, fun z hz => hall z (Finset.mem_toList.mpr hz)⟩
            by_cases hh : hitP e ψ
            · have hh2 := hiff.mp hh
              split_ifs; rfl
            · have hh2 : ¬ ∀ z ∈ L_r, ψ z ≠ ψ₁ x := fun h => hh (hiff.mpr h)
              split_ifs; rfl
          have hav : avgL q L_r (fun ψ => if ∀ z ∈ L_r, ψ z ≠ ψ₁ x then (1 : ℝ) else 0) ψ₁ =
              (1 - (1 : ℝ) / q) ^ (Nv \ e).card := by
            have h1 := avgL_avoid_eq q hq L_r hnd_r (ψ₁ x) ψ₁
            have h2 : avgL q L_r (fun ψ => if ∀ z ∈ L_r, ψ z ≠ ψ₁ x then (1 : ℝ) else 0) ψ₁ =
                (1 - (1 : ℝ) / q) ^ L_r.length := by convert h1
            rw [h2]
            simp [L_r]
          rw [hcongr, hav]
          split_ifs; rfl
        · have hcongr : avgL q L_r (fun ψ => if hitP e ψ then (1 : ℝ) else 0) ψ₁ = 0 := by
            have h0 : avgL q L_r (fun ψ => if hitP e ψ then (1 : ℝ) else 0) ψ₁ =
                avgL q L_r (fun _ => (0 : ℝ)) ψ₁ := by
              refine avgL_congr_on q L_r ψ₁ fun ψ hψ => ?_
              have hno : ¬ hitP e ψ := by
                rintro ⟨c, hc1, _⟩
                exact hsame ((hψ x hx_nr).symm.trans
                  ((hc1 x hx_e).trans (hc1 y hy_e).symm) |>.trans (hψ y hy_nr))
              split_ifs; rfl
            rw [h0, avgL_const q hq]
          rw [hcongr]
          split_ifs; rfl
      simp_rw [hxy_sub]
      rw [avgL_perm q hperm_e]
      simp only [avgL, sumL, List.length_cons, List.length_nil, zero_add]
      have hsum_xy : ∑ c₁ : Fin q, ∑ c₂ : Fin q,
          (if Function.update (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ x =
              Function.update (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ y then
            (1 - (1 : ℝ) / q) ^ (Nv \ e).card else 0) =
          (q : ℝ) * (1 - (1 : ℝ) / q) ^ (Nv \ e).card := by
        have hstep : ∀ c₁ : Fin q,
            (∑ c₂ : Fin q,
              (if Function.update (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ x =
                  Function.update
                    (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ y then
                (1 - (1 : ℝ) / q) ^ (Nv \ e).card else 0)) =
              (1 - (1 : ℝ) / q) ^ (Nv \ e).card := fun c₁ => by
          have hin : ∀ c₂ : Fin q,
              (if Function.update (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ x =
                  Function.update
                    (Function.update (fun _ : V => (⟨0, hq⟩ : Fin q)) x c₁) y c₂ y then
                (1 - (1 : ℝ) / q) ^ (Nv \ e).card else 0) =
              if c₁ = c₂ then (1 - (1 : ℝ) / q) ^ (Nv \ e).card else 0 := fun c₂ => by
            rw [Function.update_of_ne hxy, Function.update_self, Function.update_self]
          simp_rw [hin]
          simp
        simp_rw [hstep]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_xy]
      have hqposR : (0 : ℝ) < q := by positivity
      have hpow_ge : (35 / 100 : ℝ) ≤ (1 - (1 : ℝ) / q) ^ (Nv \ e).card := by
        have hΔ1 := one_sub_pow_Δ_ge M.hΔ (rfl : q = Δ - 1)
        have hsub_le : (Nv \ e).card ≤ Δ := (Finset.card_le_card Finset.sdiff_subset).trans hNv_le
        have hb0 : 0 ≤ 1 - (1 : ℝ) / q := by
          have : (1 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast hq)
          linarith
        have hb1 : 1 - (1 : ℝ) / q ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / q by positivity]
        exact hΔ1.trans (pow_le_pow_of_le_one hb0 hb1 hsub_le)
      have hq_le_Δ : (q : ℝ) ≤ Δ := by exact_mod_cast Nat.sub_le Δ 1
      have hdiv_ge : (35 / 100 : ℝ) / Δ ≤
          (q : ℝ) * (1 - (1 : ℝ) / q) ^ (Nv \ e).card / (q : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by have := M.hΔ; positivity) (by positivity)]
        have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
        calc
          (35 / 100 : ℝ) * (q : ℝ) ^ 2 ≤
              (1 - (1 : ℝ) / q) ^ (Nv \ e).card * (q : ℝ) * (q : ℝ) := by nlinarith
          _ ≤ (q : ℝ) * (1 - (1 : ℝ) / q) ^ (Nv \ e).card * Δ := by
            have h0 : 0 ≤ (1 - (1 : ℝ) / q) ^ (Nv \ e).card * (q : ℝ) := by positivity
            nlinarith
      simpa using hdiv_ge
    have havg_F : (Δ : ℝ) / 150 ≤ avgL q L₁ F (fun _ => ⟨0, hq⟩) := by
      have h1 := avgL_le_avgL q hq L₁ hhit_le (fun _ => ⟨0, hq⟩)
      rw [avgL_sum] at h1
      have h2 : (P.card : ℝ) * ((35 / 100 : ℝ) / Δ) ≤
          ∑ e ∈ P, avgL q L₁ (fun ψ => if hitP e ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) := by
        have hs := Finset.sum_le_sum fun e he => hhit_avg e he
        simpa [Finset.sum_const, nsmul_eq_mul] using hs
      have hP_geR : (Δ : ℝ) ^ 2 / 51 ≤ (P.card : ℝ) := by
        have hΔ := M.hΔ
        have h1' : Δ ^ 2 ≤ 50 * P.card + 50 * Δ + 49 := by omega
        have h1R : (Δ : ℝ) ^ 2 ≤ 50 * (P.card : ℝ) + 50 * Δ + 49 := by exact_mod_cast h1'
        have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        nlinarith
      have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
      have h3 : (Δ : ℝ) / 150 ≤ (P.card : ℝ) * ((35 / 100 : ℝ) / Δ) := by
        have hmul : ((Δ : ℝ) ^ 2 / 51) * ((35 / 100 : ℝ) / Δ) ≤
            (P.card : ℝ) * ((35 / 100 : ℝ) / Δ) :=
          mul_le_mul_of_nonneg_right hP_geR (by positivity)
        have hnum : (Δ : ℝ) / 150 ≤ ((Δ : ℝ) ^ 2 / 51) * ((35 / 100 : ℝ) / Δ) := by
          field_simp [hΔpos.ne']; norm_num
        exact hnum.trans hmul
      exact h3.trans (h2.trans h1)
    let s : ℝ := (Δ : ℝ) / 300
    have hs0 : 0 ≤ s := by positivity
    let σ2 : ℝ := 4 * (Nv.card : ℝ)
    have hσ2 : 0 < σ2 := by dsimp only [σ2]; positivity
    have hvar : ∑ _w ∈ L₁.toFinset, (2 : ℝ) ^ 2 ≤ σ2 := by
      have hlen : L₁.toFinset.card = Nv.card := by simp [L₁]
      rw [Finset.sum_const, nsmul_eq_mul, hlen]
      dsimp only [σ2]
      linarith
    have hstep_mc : ∀ _w ∈ L₁, (s / (4 * σ2)) * 2 ≤ 1 / 2 := fun _ _ => by
      have hNv_geR : (7 / 10 : ℝ) * Δ ≤ Nv.card := by
        have := mince_min_degree M v; have := M.hΔ
        have h10 : 7 * Δ ≤ 10 * Nv.card := by
          dsimp only [Nv]; rw [G.card_neighborFinset_eq_degree]; omega
        have h10R : (7 : ℝ) * Δ ≤ 10 * (Nv.card : ℝ) := by exact_mod_cast h10
        linarith
      have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
      dsimp only [s, σ2]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hmc := mcdiarmid_lower q hq L₁ hnd₁ F (fun _ => 2) (fun _ _ => by norm_num) hlip
      hs0 hσ2 hvar hstep_mc (fun _ => ⟨0, hq⟩)
    have hdom : avgL q L₁ (fun ψ => if Bad₁ ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤
        avgL q L₁ (fun ψ => if F ψ ≤ avgL q L₁ F (fun _ => ⟨0, hq⟩) - s then (1 : ℝ) else 0)
          (fun _ => ⟨0, hq⟩) := by
      refine avgL_le_avgL q hq L₁ (fun ψ => ?_) _
      by_cases hb1 : Bad₁ ψ
      · have hb1R : (goodCols ψ).card ≤ Δ / 300 := hb1
        have h300 : 300 * (goodCols ψ).card ≤ Δ := by omega
        have h300R : (300 : ℝ) * ((goodCols ψ).card : ℝ) ≤ Δ := by exact_mod_cast h300
        have h1 : F ψ ≤ (Δ : ℝ) / 300 := by dsimp only [F]; linarith
        have hF_le : F ψ ≤ avgL q L₁ F (fun _ => ⟨0, hq⟩) - s := by
          dsimp only [s] at *; linarith
        simp [hb1, hF_le]
      · simp only [hb1, ↓reduceIte]; split_ifs <;> norm_num
    have hexp_le : Real.exp (-s ^ 2 / (8 * σ2)) ≤ Real.exp (-(Δ : ℝ) / 2880000) := by
      refine Real.exp_le_exp.mpr ?_
      have hNv_leR : (Nv.card : ℝ) ≤ Δ := by exact_mod_cast hNv_le
      have hΔpos : (0 : ℝ) < Δ := by have := M.hΔ; positivity
      dsimp only [s, σ2]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hdom.trans (hmc.trans hexp_le)
  have hp2 : ∀ ψ₁, ¬ Bad₁ ψ₁ →
      avgL q L₂ (fun ψ => if Bad₂ ψ then (1 : ℝ) else 0) ψ₁ ≤ Real.exp (-(Δ : ℝ) / 3000000) := by
    intro ψ₁ hnB1
    have hR_ge : Δ / 300 < (goodCols ψ₁).card := Nat.lt_of_not_le hnB1
    let R := goodCols ψ₁
    have he_ex : ∀ c ∈ R, ∃ e ∈ P, (Nv.filter fun w => ψ₁ w = c) = e := fun c hc =>
      (Finset.mem_filter.mp hc).2
    let eOf : Fin q → Finset V := fun c => Nv.filter fun w => ψ₁ w = c
    let kills : V → Fin q → Finset (Fin q) := fun u c =>
      if u ∈ B2 \ Nv ∧ ∃ w ∈ eOf c, u ∈ G.neighborFinset w then {c} else ∅
    have hdisj_k : ∀ u ∈ L₂, ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ →
        Disjoint (kills u c₁) (kills u c₂) := fun u _ c₁ _ c₂ _ h12 => by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      dsimp only [kills] at hx1 hx2
      split_ifs at hx1 <;> split_ifs at hx2 <;> simp_all
    have hprod_ge : ∀ c ∈ R,
        (1 / 10 : ℝ) ≤ ∏ u ∈ L₂.toFinset, (1 - ((kills u c).card : ℝ) / q) := fun c hc => by
      let ec := eOf c
      have hec_P : ec ∈ P := by
        rcases he_ex c hc with ⟨e, heP, he_eq⟩
        dsimp only [ec, eOf]; rw [he_eq]; exact heP
      have hec_card : ec.card = 2 := (Finset.mem_powersetCard.mp (hP_sub hec_P)).2
      let U := L₂.toFinset.filter fun u => (kills u c).Nonempty
      have hU_sub : U ⊆ ec.biUnion fun w => G.neighborFinset w := fun u hu => by
        have hk_ne := (Finset.mem_filter.mp hu).2
        dsimp only [kills] at hk_ne
        split_ifs at hk_ne with hcnd
        · exact Finset.mem_biUnion.mpr hcnd.2
        · simp at hk_ne
      have hU_le : U.card ≤ 2 * Δ := by
        have hu1 : (ec.biUnion fun w => G.neighborFinset w).card ≤
            ∑ w ∈ ec, (G.neighborFinset w).card := Finset.card_biUnion_le
        have hu2 : ∑ w ∈ ec, (G.neighborFinset w).card ≤ ∑ _w ∈ ec, Δ :=
          Finset.sum_le_sum fun w _ => by
            rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree w).trans M.hmax
        rw [Finset.sum_const, smul_eq_mul, hec_card] at hu2
        exact (Finset.card_le_card hU_sub).trans (hu1.trans hu2)
      have hprod_U : (∏ u ∈ L₂.toFinset, (1 - ((kills u c).card : ℝ) / q)) =
          ∏ u ∈ U, (1 - ((kills u c).card : ℝ) / q) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun u huL huU => ?_
        have hemp : kills u c = ∅ := Finset.not_nonempty_iff_eq_empty.mp
          (fun h => huU (Finset.mem_filter.mpr ⟨huL, h⟩))
        simp [hemp]
      have hfac_ge : ∀ u ∈ U, (1 - (1 : ℝ) / q) ≤ 1 - ((kills u c).card : ℝ) / q := fun u _ => by
        have hcle : (kills u c).card ≤ 1 := by dsimp only [kills]; split_ifs <;> simp
        have hcleR : ((kills u c).card : ℝ) ≤ 1 := by exact_mod_cast hcle
        have hqposR : (0 : ℝ) < q := by positivity
        nlinarith [div_le_div_of_nonneg_right hcleR hqposR.le]
      have hqposR : (0 : ℝ) < q := by positivity
      have hb0 : 0 ≤ 1 - (1 : ℝ) / q := by
        have : (1 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast hq)
        linarith
      have hU_ge : (1 - (1 : ℝ) / q) ^ U.card ≤
          ∏ u ∈ U, (1 - ((kills u c).card : ℝ) / q) := by
        suffices h : ∀ S : Finset V, (∀ u ∈ S, 1 - (1 : ℝ) / q ≤ 1 - ((kills u c).card : ℝ) / q) →
            (1 - (1 : ℝ) / q) ^ S.card ≤ ∏ u ∈ S, (1 - ((kills u c).card : ℝ) / q) from
          h U hfac_ge
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert u s hu ih =>
          rw [Finset.card_insert_of_notMem hu, pow_succ', Finset.prod_insert hu]
          have h1 := hS u (Finset.mem_insert_self u s)
          have h2 := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
          exact mul_le_mul h1 h2 (pow_nonneg hb0 _) (hb0.trans h1)
      have h2Δ_ge : (1 / 10 : ℝ) ≤ (1 - (1 : ℝ) / q) ^ (2 * Δ) := by
        have h1 := one_sub_pow_Δ_ge M.hΔ (rfl : q = Δ - 1)
        have h2 : (35 / 100 : ℝ) ^ 2 ≤ ((1 - (1 : ℝ) / q) ^ Δ) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        rw [← pow_mul, mul_comm] at h2
        exact (by norm_num : (1 / 10 : ℝ) ≤ (35 / 100 : ℝ) ^ 2).trans h2
      have hb1 : 1 - (1 : ℝ) / q ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / q by positivity]
      rw [hprod_U]
      exact h2Δ_ge.trans ((pow_le_pow_of_le_one hb0 hb1 hU_le).trans hU_ge)
    let μ : ℝ := (Δ : ℝ) / 3000
    have hμ : μ ≤ ∑ c ∈ R, ∏ u ∈ L₂.toFinset, (1 - ((kills u c).card : ℝ) / q) := by
      have h1 : (R.card : ℝ) * (1 / 10 : ℝ) ≤
          ∑ c ∈ R, ∏ u ∈ L₂.toFinset, (1 - ((kills u c).card : ℝ) / q) := by
        have hs := Finset.sum_le_sum fun c hc => hprod_ge c hc
        simpa [Finset.sum_const, nsmul_eq_mul] using hs
      have h2 : μ ≤ (R.card : ℝ) * (1 / 10 : ℝ) := by
        have h10 : Δ ≤ 300 * (goodCols ψ₁).card := by omega
        have h10R : (Δ : ℝ) ≤ 300 * (R.card : ℝ) := by exact_mod_cast h10
        dsimp only [μ]; linarith
      exact h2.trans h1
    have hoh := onehot_chernoff q hq L₂ hnd₂ R kills hdisj_k hμ ψ₁
    have hdom : avgL q L₂ (fun ψ => if Bad₂ ψ then (1 : ℝ) else 0) ψ₁ ≤
        avgL q L₂ (fun ψ => if ∑ c ∈ R, surv kills L₂ c ψ < 2 then (1 : ℝ) else 0) ψ₁ := by
      have hcongr : avgL q L₂ (fun ψ => if Bad₂ ψ then (1 : ℝ) else 0) ψ₁ =
          avgL q L₂ (fun ψ => if (∀ w ∈ Nv, ψ w = ψ₁ w) ∧ Bad₂ ψ then (1 : ℝ) else 0) ψ₁ := by
        refine avgL_congr_on q L₂ ψ₁ fun ψ hψ => ?_
        have hagree : ∀ w ∈ Nv, ψ w = ψ₁ w := fun w hw => by
          refine hψ w ?_
          simp only [L₂, Out, Finset.mem_toList, Finset.mem_sdiff]
          exact fun h => h.2 hw
        by_cases hb : Bad₂ ψ
        · have ha : (∀ w ∈ Nv, ψ w = ψ₁ w) ∧ Bad₂ ψ := ⟨hagree, hb⟩
          split_ifs; rfl
        · have nha : ¬ ((∀ w ∈ Nv, ψ w = ψ₁ w) ∧ Bad₂ ψ) := fun h => hb h.2
          split_ifs; rfl
      rw [hcongr]
      refine avgL_le_avgL q hq L₂ (fun ψ => ?_) ψ₁
      by_cases hcond : (∀ w ∈ Nv, ψ w = ψ₁ w) ∧ Bad₂ ψ
      · have hlt2 : ∑ c ∈ R, surv kills L₂ c ψ < 2 := by
          by_contra hge2
          push Not at hge2
          have hsurv01 : ∀ c, surv kills L₂ c ψ = 0 ∨ surv kills L₂ c ψ = 1 := fun c => by
            dsimp only [surv]
            induction L₂.toFinset using Finset.induction_on with
            | empty => simp
            | @insert u s hu ih =>
              rw [Finset.prod_insert hu]
              by_cases hu_k : ψ u ∈ kills u c
              · simp [hu_k]
              · simp only [hu_k, ↓reduceIte, one_mul]; exact ih
          let S_surv := R.filter fun c => surv kills L₂ c ψ = 1
          have hsum_eq : ∑ c ∈ R, surv kills L₂ c ψ = (S_surv.card : ℝ) := by
            dsimp only [S_surv]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rcases hsurv01 c with h0 | h1
            · simp [h0]
            · simp [h1]
          have hcard2 : 1 < S_surv.card := by
            have : (2 : ℝ) ≤ (S_surv.card : ℝ) := hsum_eq ▸ hge2
            have : 2 ≤ S_surv.card := by exact_mod_cast this
            omega
          obtain ⟨c₁, hc1, c₂, hc2, hc12⟩ := Finset.one_lt_card.mp hcard2
          have hgood_c : ∀ c ∈ S_surv,
              2 ≤ (Nv.filter fun w => unconflict G ψ w = some c).card := fun c hc => by
            have hcR : c ∈ R := (Finset.mem_filter.mp hc).1
            have hsurv1 : surv kills L₂ c ψ = 1 := (Finset.mem_filter.mp hc).2
            rcases he_ex c hcR with ⟨ec, hecP, hec_eq⟩
            have hec_eq' : eOf c = ec := hec_eq
            have hec_card : ec.card = 2 := (Finset.mem_powersetCard.mp (hP_sub hecP)).2
            have hec_sub : ec ⊆ Nv := (Finset.mem_powersetCard.mp (hP_sub hecP)).1
            have hall_u : ∀ u ∈ L₂.toFinset, ψ u ∉ kills u c := fun u hu hk => by
              dsimp only [surv] at hsurv1
              have hprod0 : (∏ v ∈ L₂.toFinset, if ψ v ∈ kills v c then (0 : ℝ) else 1) = 0 :=
                Finset.prod_eq_zero hu (by simp [hk])
              linarith
            have hsub_ec : ec ⊆ Nv.filter fun w => unconflict G ψ w = some c := fun w hw => by
              have hwN : w ∈ Nv := hec_sub hw
              refine Finset.mem_filter.mpr ⟨hwN, ?_⟩
              rw [unconflict_eq_some_iff]
              have hwc : ψ w = c := by
                have hw' : w ∈ Nv.filter fun z => ψ₁ z = c := hec_eq.symm ▸ hw
                exact (hcond.1 w hwN).trans (Finset.mem_filter.mp hw').2
              refine ⟨hwc.symm, fun z hz => ?_⟩
              by_cases hzN : z ∈ Nv
              · intro hzw
                have hz1 : ψ₁ z = c := (hcond.1 z hzN).symm.trans (hzw.trans hwc)
                have hzec : z ∈ ec := by
                  rw [← hec_eq]; exact Finset.mem_filter.mpr ⟨hzN, hz1⟩
                exact hP_na ec hecP w hw z hzec ((mem_neighborFinset_iff G).mp hz)
              · have hzB : z ∈ B2 := mem_lvertBall2_of_nbr G (hec_sub hw) hz
                have hzL2 : z ∈ L₂.toFinset := by
                  simp only [L₂, Out, List.mem_toFinset, Finset.mem_toList]
                  exact Finset.mem_sdiff.mpr ⟨hzB, hzN⟩
                have hk_eq : kills z c = {c} := by
                  have hcnd : z ∈ B2 \ Nv ∧ ∃ w ∈ eOf c, z ∈ G.neighborFinset w :=
                    ⟨Finset.mem_sdiff.mpr ⟨hzB, hzN⟩, w, hec_eq' ▸ hw, hz⟩
                  simp only [kills, hcnd, true_and, ↓reduceIte]
                have hne := hall_u z hzL2
                rw [hk_eq, Finset.mem_singleton] at hne
                rwa [hwc]
            exact hec_card ▸ Finset.card_le_card hsub_ec
          exact hcond.2 ⟨c₁, c₂, hc12, hgood_c c₁ hc1, hgood_c c₂ hc2⟩
        split_ifs; exact le_rfl
      · split_ifs <;> norm_num
    have hexp_le : Real.exp (1 / 2 - μ / 3) ≤ Real.exp (-(Δ : ℝ) / 3000000) := by
      refine Real.exp_le_exp.mpr ?_
      have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast M.hΔ
      dsimp only [μ]
      linarith
    exact hdom.trans (hoh.trans hexp_le)
  have hcomb := avgL_cond_le q hq Finset.univ.toList L₁ L₂ (Finset.nodup_toList _) hnd₁ hnd₂
    hdisj12 (by simp) (by simp) Bad₂ Bad₁ Bad₂
    (fun ψ h => by by_cases hb1 : Bad₁ ψ; exact Or.inl hb1; exact Or.inr ⟨hb1, h⟩)
    hE_supp hB1_only (fun _ => ⟨0, hq⟩) (Real.exp_pos _).le hp1 hp2
  have hexp_cmb : Real.exp (-(Δ : ℝ) / 2880000) ≤ Real.exp (-(Δ : ℝ) / 3000000) := by
    refine Real.exp_le_exp.mpr ?_
    have hΔpos : (0 : ℝ) ≤ Δ := by positivity
    linarith
  exact hcomb.trans (by linarith)

lemma card_sdiff_le_two_of_pairwise_eq {V : Type} [DecidableEq V] {A B : Finset V} (x : V)
    (hpair : ∀ u ∈ A \ B, ∀ v ∈ A \ B, u ≠ x → v ≠ x → u = v) :
    (A \ B).card ≤ 2 := by
  by_cases hx : x ∈ A \ B
  · have hc1 : ((A \ B).erase x).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv =>
      hpair u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
        (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1
    rw [Finset.card_erase_of_mem hx] at hc1
    omega
  · have hc1 : (A \ B).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv =>
      hpair u hu v hv (fun h => hx (h ▸ hu)) (fun h => hx (h ▸ hv))
    omega

lemma triple_disj_ne {V : Type} [DecidableEq V] {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (h : Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ c₂ ∧ c₁ ≠ b₂ ∧ c₁ ≠ c₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1; exact Finset.disjoint_left.mp h (Finset.mem_insert_self a₁ _) (by simp [← h1])
  · intro h2; exact Finset.disjoint_left.mp h
      (Finset.mem_insert_of_mem (Finset.mem_insert_self b₁ _)) (by simp [← h2])
  · intro h3; exact Finset.disjoint_left.mp h
      (Finset.mem_insert_of_mem (Finset.mem_insert_self b₁ _)) (by simp [← h3])
  · intro h4; exact Finset.disjoint_left.mp h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)))
      (by simp [← h4])
  · intro h5; exact Finset.disjoint_left.mp h
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)))
      (by simp [← h5])

lemma domCliqueT_ex {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) :
    ∃ T : Finset (V × V × V),
      C ∈ domCliques G Δ →
      T.card = (Δ - 2) / 11 ∧
      (∀ t ∈ T, t.1 ∈ C ∧ t.2.1 ∉ C ∧ t.2.2 ∉ C ∧ t.2.1 ≠ t.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
        (G.neighborFinset t.2.1 ∩ C).card ≤ Δ - C.card + 3 ∧
        (G.neighborFinset t.2.2 ∩ C).card ≤ Δ - C.card + 3) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) {t₂.1, t₂.2.1, t₂.2.2}) := by
  by_cases hC : C ∈ domCliques G Δ
  · obtain ⟨T₀, hcard, hval, hdisj⟩ := lemma_3_2 M C hC
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T, fun _ => ⟨hTcard, fun t ht => hval t (hTsub ht),
      fun t₁ ht1 t₂ ht2 hne => hdisj t₁ (hTsub ht1) t₂ (hTsub ht2) hne⟩⟩
  · exact ⟨∅, fun h => absurd h hC⟩

noncomputable def domCliqueT {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) : Finset (V × V × V) :=
  Classical.choose (domCliqueT_ex M C)

lemma domCliqueT_spec {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ) :
    (domCliqueT M C).card = (Δ - 2) / 11 ∧
    (∀ t ∈ domCliqueT M C, t.1 ∈ C ∧ t.2.1 ∉ C ∧ t.2.2 ∉ C ∧ t.2.1 ≠ t.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
      (G.neighborFinset t.2.1 ∩ C).card ≤ Δ - C.card + 3 ∧
      (G.neighborFinset t.2.2 ∩ C).card ≤ Δ - C.card + 3) ∧
    (∀ t₁ ∈ domCliqueT M C, ∀ t₂ ∈ domCliqueT M C, t₁ ≠ t₂ →
      Disjoint ({t₁.1, t₁.2.1, t₁.2.2} : Finset V) {t₂.1, t₂.2.1, t₂.2.2}) :=
  Classical.choose_spec (domCliqueT_ex M C) hC

noncomputable def domBall2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) : Finset V :=
  let T := domCliqueT M C
  let A := C ∪ T.image (·.2.1) ∪ T.image (·.2.2)
  A ∪ A.biUnion fun w => G.neighborFinset w

lemma card_domBall2_le {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ) :
    (domBall2 M C).card ≤ 3 * Δ ^ 2 := by
  have hspec := domCliqueT_spec M hC
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC_big).2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  let T := domCliqueT M C
  let A := C ∪ T.image (·.2.1) ∪ T.image (·.2.2)
  have hT_le : T.card ≤ Δ / 11 := by rw [hspec.1]; omega
  have hA_le : A.card ≤ 2 * Δ := by
    dsimp only [A]
    have h1 := Finset.card_union_le (C ∪ T.image (·.2.1)) (T.image (·.2.2))
    have h2 := Finset.card_union_le C (T.image (·.2.1))
    have h3 : (T.image (·.2.1)).card ≤ T.card := Finset.card_image_le
    have h4 : (T.image (·.2.2)).card ≤ T.card := Finset.card_image_le
    have hΔ := M.hΔ
    omega
  have hbi_le : (A.biUnion fun w => G.neighborFinset w).card ≤ 2 * Δ ^ 2 := by
    have hu1 := Finset.card_biUnion_le (s := A) (t := fun w => G.neighborFinset w)
    have hu2 : ∑ w ∈ A, (G.neighborFinset w).card ≤ ∑ _w ∈ A, Δ :=
      Finset.sum_le_sum fun w _ => by
        rw [G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree w).trans M.hmax
    rw [Finset.sum_const, smul_eq_mul] at hu2
    calc
      (A.biUnion fun w => G.neighborFinset w).card ≤ A.card * Δ := hu1.trans hu2
      _ ≤ (2 * Δ) * Δ := Nat.mul_le_mul_right Δ hA_le
      _ = 2 * Δ ^ 2 := by ring
  have hΔ := M.hΔ
  have h2Δ : 2 * Δ ≤ Δ ^ 2 := by nlinarith
  have hB_le : (A ∪ A.biUnion fun w => G.neighborFinset w).card ≤ 3 * Δ ^ 2 :=
    (Finset.card_union_le _ _).trans (by omega)
  exact hB_le

lemma mem_domBall2_inter_lvertBall2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V}
    (hC : C ∈ domCliques G Δ) {u : V} (hu : u ∈ domBall2 M C) :
    (C ∩ lvertBall2 G u).Nonempty := by
  have hspec := domCliqueT_spec M hC
  let T := domCliqueT M C
  let A := C ∪ T.image (·.2.1) ∪ T.image (·.2.2)
  have hA_mem : ∀ w ∈ A, w ∈ insert u (G.neighborFinset u) → (C ∩ lvertBall2 G u).Nonempty :=
    fun w hw hwB => by
      have hwL : w ∈ lvertBall2 G u := Finset.mem_union_left _ hwB
      have nbr_case : ∀ t ∈ T, G.Adj t.1 w → (C ∩ lvertBall2 G u).Nonempty := fun t htT hadj => by
        have ht1 : t.1 ∈ C := (hspec.2.1 t htT).1
        have ht1N : t.1 ∈ G.neighborFinset w := (mem_neighborFinset_iff G).mpr hadj.symm
        rcases Finset.mem_insert.mp hwB with rfl | hwN
        · exact ⟨t.1, Finset.mem_inter.mpr
            ⟨ht1, Finset.mem_union_left _ (Finset.mem_insert_of_mem ht1N)⟩⟩
        · exact ⟨t.1, Finset.mem_inter.mpr ⟨ht1, mem_lvertBall2_of_nbr G hwN ht1N⟩⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_union.mp hw1 with hwC | hwT1
        · exact ⟨w, Finset.mem_inter.mpr ⟨hwC, hwL⟩⟩
        · rcases Finset.mem_image.mp hwT1 with ⟨t, htT, rfl⟩
          exact nbr_case t htT (hspec.2.1 t htT).2.2.2.2.1
      · rcases Finset.mem_image.mp hw2 with ⟨t, htT, rfl⟩
        exact nbr_case t htT (hspec.2.1 t htT).2.2.2.2.2.1
  rcases Finset.mem_union.mp hu with huA | huB
  · exact hA_mem u huA (Finset.mem_insert_self u _)
  · rcases Finset.mem_biUnion.mp huB with ⟨w, hwA, huN⟩
    have hwN : w ∈ G.neighborFinset u :=
      (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp huN).symm
    exact hA_mem w hwA (Finset.mem_insert_of_mem hwN)

def domGoodTriple {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (t : V × V × V) (ψ : V → Fin (Δ - 1)) : Prop :=
  t.1 ∈ C ∧ unconflict G ψ t.1 = none ∧
  ∃ y₁ ∈ C, ¬ G.Adj t.2.1 y₁ ∧ t.2.1 ≠ y₁ ∧
  ∃ y₂ ∈ C, ¬ G.Adj t.2.2 y₂ ∧ t.2.2 ≠ y₂ ∧ y₁ ≠ y₂ ∧
  ∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
    unconflict G ψ t.2.1 = some c₁ ∧ unconflict G ψ y₁ = some c₁ ∧
    unconflict G ψ t.2.2 = some c₂ ∧ unconflict G ψ y₂ = some c₂

noncomputable def domBadEvent {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V)
    (ψ : V → Fin (Δ - 1)) : Prop :=
  ¬ ∃ t₁ ∈ domCliqueT M C, ∃ t₂ ∈ domCliqueT M C, t₁ ≠ t₂ ∧
    domGoodTriple G C t₁ ψ ∧ domGoodTriple G C t₂ ψ

lemma domBadEvent_supp {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ)
    {u : V} (hu : u ∉ domBall2 M C) (ψ : V → Fin (Δ - 1)) (c : Fin (Δ - 1)) :
    domBadEvent M C (Function.update ψ u c) ↔ domBadEvent M C ψ := by
  let T := domCliqueT M C
  let A := C ∪ T.image (·.2.1) ∪ T.image (·.2.2)
  have hunc : ∀ w ∈ A, unconflict G (Function.update ψ u c) w = unconflict G ψ w := fun w hw => by
    have hwB : w ∈ domBall2 M C := Finset.mem_union_left _ hw
    have huw : u ≠ w := fun h => hu (h ▸ hwB)
    have h1 : (∃ z ∈ G.neighborFinset w, Function.update ψ u c z =
        Function.update ψ u c w) ↔ ∃ z ∈ G.neighborFinset w, ψ z = ψ w := by
      constructor
      · rintro ⟨z, hz, heq⟩
        have hzB : z ∈ domBall2 M C :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
        have huz : u ≠ z := fun h => hu (h ▸ hzB)
        rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm] at heq
        exact ⟨z, hz, heq⟩
      · rintro ⟨z, hz, heq⟩
        have hzB : z ∈ domBall2 M C :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
        have huz : u ≠ z := fun h => hu (h ▸ hzB)
        exact ⟨z, hz, by
          rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm]; exact heq⟩
    by_cases hcnd : ∃ z ∈ G.neighborFinset w, ψ z = ψ w
    · have hcnd' := h1.mpr hcnd
      rw [(unconflict_eq_none_iff G _ w).mpr hcnd', (unconflict_eq_none_iff G ψ w).mpr hcnd]
    · have hcnd' : ¬ ∃ z ∈ G.neighborFinset w,
          Function.update ψ u c z = Function.update ψ u c w := fun h => hcnd (h1.mp h)
      have hs1 : unconflict G ψ w = some (ψ w) :=
        (unconflict_eq_some_iff G ψ w (ψ w)).mpr ⟨rfl, fun z hz heq => hcnd ⟨z, hz, heq⟩⟩
      have hs2 : unconflict G (Function.update ψ u c) w = some (ψ w) :=
        (unconflict_eq_some_iff G (Function.update ψ u c) w (ψ w)).mpr
          ⟨(Function.update_of_ne huw.symm c ψ).symm, fun z hz heq => hcnd' ⟨z, hz, heq⟩⟩
      rw [hs1, hs2]
  have hgood : ∀ t ∈ T,
      domGoodTriple G C t (Function.update ψ u c) ↔ domGoodTriple G C t ψ := fun t ht => by
    have ht1 : t.1 ∈ A :=
      Finset.mem_union_left _ (Finset.mem_union_left _ ((domCliqueT_spec M hC).2.1 t ht).1)
    have ht21 : t.2.1 ∈ A :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
    have ht22 : t.2.2 ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
    simp only [domGoodTriple, hunc t.1 ht1, hunc t.2.1 ht21, hunc t.2.2 ht22]
    constructor <;> rintro ⟨a1, a2, y₁, hy1, hna1, hne1, y₂, hy2, hna2, hne2, h12, c₁, c₂, hc12,
        e1, e2, e3, e4⟩
    · have hy1A : y₁ ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ hy1)
      have hy2A : y₂ ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ hy2)
      rw [hunc y₁ hy1A] at e2; rw [hunc y₂ hy2A] at e4
      exact ⟨a1, a2, y₁, hy1, hna1, hne1, y₂, hy2, hna2, hne2, h12, c₁, c₂, hc12, e1, e2, e3, e4⟩
    · have hy1A : y₁ ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ hy1)
      have hy2A : y₂ ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ hy2)
      rw [← hunc y₁ hy1A] at e2; rw [← hunc y₂ hy2A] at e4
      exact ⟨a1, a2, y₁, hy1, hna1, hne1, y₂, hy2, hna2, hne2, h12, c₁, c₂, hc12, e1, e2, e3, e4⟩
  simp only [domBadEvent, not_iff_not]
  constructor
  · rintro ⟨t₁, ht1, t₂, ht2, h12, g1, g2⟩
    exact ⟨t₁, ht1, t₂, ht2, h12, (hgood t₁ ht1).mp g1, (hgood t₂ ht2).mp g2⟩
  · rintro ⟨t₁, ht1, t₂, ht2, h12, g1, g2⟩
    exact ⟨t₁, ht1, t₂, ht2, h12, (hgood t₁ ht1).mpr g1, (hgood t₂ ht2).mpr g2⟩

lemma domClique_cond_of_not_bad {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ)
    {ψ : V → Fin (Δ - 1)} (hgood : ¬ domBadEvent M C ψ) :
    ∃ w x : V, w ∈ C ∧ x ∈ C ∧ w ≠ x ∧
      unconflict G ψ w = none ∧ unconflict G ψ x = none ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset w).filter fun z => unconflict G ψ z = some c₁).card ∧
        2 ≤ ((G.neighborFinset w).filter fun z => unconflict G ψ z = some c₂).card) ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset x).filter fun z => unconflict G ψ z = some c₁).card ∧
        2 ≤ ((G.neighborFinset x).filter fun z => unconflict G ψ z = some c₂).card) := by
  have hspec := domCliqueT_spec M hC
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC_big).2.1
  dsimp only [domBadEvent] at hgood
  push Not at hgood
  rcases hgood with ⟨t₁, ht1, t₂, ht2, ht12, hg1, hg2⟩
  have hv_ne : t₁.1 ≠ t₂.1 := by
    intro heq
    have hd := hspec.2.2 t₁ ht1 t₂ ht2 ht12
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
      (by rw [heq]; exact Finset.mem_insert_self _ _)
  have hnbrs : ∀ t ∈ domCliqueT M C, domGoodTriple G C t ψ →
      ∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset t.1).filter fun z => unconflict G ψ z = some c₁).card ∧
        2 ≤ ((G.neighborFinset t.1).filter fun z => unconflict G ψ z = some c₂).card :=
    fun t ht ⟨ht1C, _, y₁, hy1, hna1, _, y₂, hy2, hna2, _, _, c₁, c₂, hc12, ea, ey1, eb, ey2⟩ => by
      have hts := hspec.2.1 t ht
      have hne_y1 : t.1 ≠ y₁ := fun heq => hna1 (heq ▸ hts.2.2.2.2.1.symm)
      have hne_y2 : t.1 ≠ y₂ := fun heq => hna2 (heq ▸ hts.2.2.2.2.2.1.symm)
      have haN : t.2.1 ∈ G.neighborFinset t.1 := (mem_neighborFinset_iff G).mpr hts.2.2.2.2.1
      have hbN : t.2.2 ∈ G.neighborFinset t.1 := (mem_neighborFinset_iff G).mpr hts.2.2.2.2.2.1
      have hy1N : y₁ ∈ G.neighborFinset t.1 :=
        (mem_neighborFinset_iff G).mpr (hC_cl ht1C hy1 hne_y1)
      have hy2N : y₂ ∈ G.neighborFinset t.1 :=
        (mem_neighborFinset_iff G).mpr (hC_cl ht1C hy2 hne_y2)
      have hay1 : t.2.1 ≠ y₁ := fun h => hts.2.1 (h ▸ hy1)
      have hby2 : t.2.2 ≠ y₂ := fun h => hts.2.2.1 (h ▸ hy2)
      have hsub1 : ({t.2.1, y₁} : Finset V) ⊆
          (G.neighborFinset t.1).filter fun z => unconflict G ψ z = some c₁ := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨haN, ea⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hy1N, ey1⟩
      have hsub2 : ({t.2.2, y₂} : Finset V) ⊆
          (G.neighborFinset t.1).filter fun z => unconflict G ψ z = some c₂ := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨hbN, eb⟩
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hy2N, ey2⟩
      have hc1 : ({t.2.1, y₁} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hay1), Finset.card_singleton]
      have hc2 : ({t.2.2, y₂} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hby2), Finset.card_singleton]
      exact ⟨c₁, c₂, hc12, hc1 ▸ Finset.card_le_card hsub1, hc2 ▸ Finset.card_le_card hsub2⟩
  exact ⟨t₁.1, t₂.1, hg1.1, hg2.1, hv_ne, hg1.2.1, hg2.2.1,
    hnbrs t₁ ht1 hg1, hnbrs t₂ ht2 hg2⟩

section Section3D

open Classical

noncomputable def domSingles {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (C : Finset V) (ψ : V → Fin (Δ - 1)) : Finset V :=
  by
    classical
    exact C.filter fun y => ∀ w ∈ C, w ≠ y → ψ w ≠ ψ y

noncomputable def domUset {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) (ψ : V → Fin (Δ - 1)) : Finset V :=
  by
    classical
    exact ((domCliqueT M C).image (·.1)).filter fun v => ∃ w ∈ C, w ≠ v ∧ ψ w = ψ v

noncomputable def domTab {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) : Finset V :=
  (domCliqueT M C).image (·.2.1) ∪ (domCliqueT M C).image (·.2.2)

def domGood2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C Tab : Finset V) (t : V × V × V) (ψ : V → Fin (Δ - 1)) : Prop :=
  ∃ y₁ ∈ domSingles C ψ \ G.neighborFinset t.2.1,
  ∃ y₂ ∈ domSingles C ψ \ G.neighborFinset t.2.2,
    y₁ ≠ y₂ ∧ ψ t.2.1 = ψ y₁ ∧ ψ t.2.2 = ψ y₂ ∧
    (∀ w ∈ Tab, w ≠ t.2.1 → ψ w ≠ ψ y₁) ∧ (∀ w ∈ Tab, w ≠ t.2.2 → ψ w ≠ ψ y₂)

noncomputable def domBad1 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) (ψ : V → Fin (Δ - 1)) : Prop :=
  (domUset M C ψ).card < Δ / 24 ∨ ((domSingles C ψ).card : ℝ) < (34 / 100 : ℝ) * (C.card : ℝ)

noncomputable def domBad2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) (C : Finset V) (ψ : V → Fin (Δ - 1)) : Prop :=
  ((domCliqueT M C).filter fun t => t.1 ∈ domUset M C ψ ∧ domGood2 G C (domTab M C) t ψ).card <
    Δ / 24000

lemma domSingles_eq_of_agree {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset V} {ψ ψ₁ : V → Fin (Δ - 1)} (h : ∀ w ∈ C, ψ w = ψ₁ w) :
    domSingles C ψ = domSingles C ψ₁ := by
  ext y
  simp only [domSingles, Finset.mem_filter]
  exact and_congr_right fun hy =>
    forall₂_congr fun w hw => forall_congr' fun _ => by rw [h w hw, h y hy]

lemma domUset_eq_of_agree {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ)
    {ψ ψ₁ : V → Fin (Δ - 1)} (h : ∀ w ∈ C, ψ w = ψ₁ w) :
    domUset M C ψ = domUset M C ψ₁ := by
  have hTC : (domCliqueT M C).image (·.1) ⊆ C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    exact ((domCliqueT_spec M hC).2.1 t ht).1
  ext v
  simp only [domUset, Finset.mem_filter]
  exact and_congr_right fun hv => exists_congr fun w =>
    and_congr_right fun hw => and_congr_right fun _ => by rw [h w hw, h v (hTC hv)]

lemma domSingles_injOn {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (C : Finset V) (ψ : V → Fin (Δ - 1)) :
    Set.InjOn ψ (domSingles C ψ : Set V) := by
  intro y₁ hy1 y₂ hy2 heq
  by_contra hne
  have h1 := (Finset.mem_filter.mp hy1).2
  have h2C := (Finset.mem_filter.mp hy2).1
  exact h1 y₂ h2C (Ne.symm hne) heq.symm

lemma prob_domClique_stage1 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ) :
    let q := Δ - 1
    let hq : 0 < q := by have := M.hΔ; omega
    avgL q C.toList (fun ψ : V → Fin q => if domBad1 M C ψ then (1 : ℝ) else 0)
      (fun _ => ⟨0, hq⟩) ≤ 2 * Real.exp (-(Δ : ℝ) / 10000000) := by
  intro q hq
  have hΔ := M.hΔ
  have hspec := domCliqueT_spec M hC
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC_big).2.1
  have hC_ge : (4 * Δ) / 5 + 1 ≤ C.card := (Finset.mem_filter.mp hC_big).2.2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  let T := domCliqueT M C
  let TC := T.image (·.1)
  have hTC_sub : TC ⊆ C := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    exact (hspec.2.1 t ht).1
  have hTC_card : TC.card = (Δ - 2) / 11 := by
    rw [← hspec.1]
    refine Finset.card_image_of_injOn fun t₁ ht1 t₂ ht2 heq => ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hspec.2.2 t₁ ht1 t₂ ht2 hne)
      (Finset.mem_insert_self _ _) (by rw [heq]; exact Finset.mem_insert_self _ _)
  let L₁ := C.toList
  have hnd₁ : L₁.Nodup := Finset.nodup_toList C
  let φ₀ : V → Fin q := fun _ => ⟨0, hq⟩
  let Bad₁a : (V → Fin q) → Prop := fun ψ => (domUset M C ψ).card < Δ / 24
  let Bad₁b : (V → Fin q) → Prop :=
    fun ψ => ((domSingles C ψ).card : ℝ) < (34 / 100 : ℝ) * (C.card : ℝ)
  have hp1a : avgL q L₁ (fun ψ => if Bad₁a ψ then (1 : ℝ) else 0) φ₀ ≤
      Real.exp (-(Δ : ℝ) / 10000000) := by
    let F : (V → Fin q) → ℝ := fun ψ => ((domUset M C ψ).card : ℝ)
    have hlip : ∀ x ∈ L₁, ∀ ψ a b,
        |F (Function.update ψ x a) - F (Function.update ψ x b)| ≤ 2 := fun x _ ψ a b => by
      let A₁ := domUset M C (Function.update ψ x a)
      let A₂ := domUset M C (Function.update ψ x b)
      have hpair : ∀ S₁ S₂ : Finset V, ∀ d₁ d₂ : Fin q,
          (∀ y ∈ S₁ \ S₂, y ≠ x → ∃ w ∈ C, w ≠ y ∧ Function.update ψ x d₁ w =
            Function.update ψ x d₁ y) →
          (∀ y ∈ S₁ \ S₂, y ≠ x → ∀ w ∈ C, w ≠ y → Function.update ψ x d₂ w ≠
            Function.update ψ x d₂ y) →
          (∀ y ∈ S₁ \ S₂, y ∈ C) → (S₁ \ S₂).card ≤ 2 := fun S₁ S₂ d₁ d₂ h1 h2 hC' => by
        refine card_sdiff_le_two_of_pairwise_eq x fun u hu v hv hux hvx => ?_
        have huc : ψ u = d₁ := by
          rcases h1 u hu hux with ⟨w, hwC, hwu, heq⟩
          by_cases hwx : w = x
          · subst hwx; simpa [Function.update_self, Function.update_of_ne hux] using heq.symm
          · exfalso
            refine h2 u hu hux w hwC hwu ?_
            simpa [Function.update_of_ne hwx, Function.update_of_ne hux] using heq
        have hvc : ψ v = d₁ := by
          rcases h1 v hv hvx with ⟨w, hwC, hwv, heq⟩
          by_cases hwx : w = x
          · subst hwx; simpa [Function.update_self, Function.update_of_ne hvx] using heq.symm
          · exfalso
            refine h2 v hv hvx w hwC hwv ?_
            simpa [Function.update_of_ne hwx, Function.update_of_ne hvx] using heq
        by_contra huv
        exact h2 u hu hux v (hC' v hv) (Ne.symm huv)
          (by rw [Function.update_of_ne hvx, Function.update_of_ne hux, hvc, huc])
      have hs12 : (A₁ \ A₂).card ≤ 2 := hpair A₁ A₂ a b
        (fun y hy _ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
        (fun y hy _ w hw hwy heq =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1, ⟨w, hw, hwy, heq⟩⟩))
        (fun y hy => hTC_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1)
      have hs21 : (A₂ \ A₁).card ≤ 2 := hpair A₂ A₁ b a
        (fun y hy _ => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
        (fun y hy _ w hw hwy heq =>
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1, ⟨w, hw, hwy, heq⟩⟩))
        (fun y hy => hTC_sub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1)
      have hi1 := Finset.card_sdiff_add_card_inter A₁ A₂
      have hi2 := Finset.card_sdiff_add_card_inter A₂ A₁
      rw [Finset.inter_comm] at hi2
      dsimp only [F]
      have heq_sub : (A₁.card : ℝ) - (A₂.card : ℝ) =
          ((A₁ \ A₂).card : ℝ) - ((A₂ \ A₁).card : ℝ) := by
        have h1R : ((A₁ \ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₁.card : ℝ) := by
          exact_mod_cast hi1
        have h2R : ((A₂ \ A₁).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₂.card : ℝ) := by
          exact_mod_cast hi2
        linarith
      rw [heq_sub, abs_le]
      have h10 : ((A₁ \ A₂).card : ℝ) ≤ 2 := by exact_mod_cast hs12
      have h20 : ((A₂ \ A₁).card : ℝ) ≤ 2 := by exact_mod_cast hs21
      constructor <;> linarith [show (0 : ℝ) ≤ (A₁ \ A₂).card from by positivity,
        show (0 : ℝ) ≤ (A₂ \ A₁).card from by positivity]
    have hF_sum : F = fun ψ => ∑ v ∈ TC, (1 - if ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v
        then (1 : ℝ) else 0) := by
      ext ψ
      dsimp only [F, domUset]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hiff : (∃ w ∈ C, w ≠ v ∧ ψ w = ψ v) ↔ ¬ ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v := by
        simp only [Finset.mem_toList, Finset.mem_erase, ne_eq, not_forall, not_not]
        exact ⟨fun ⟨w, hwC, hne, heq⟩ => ⟨w, ⟨hne, hwC⟩, heq⟩,
          fun ⟨w, ⟨hne, hwC⟩, heq⟩ => ⟨w, hwC, hne, heq⟩⟩
      by_cases hex : ∃ w ∈ C, w ≠ v ∧ ψ w = ψ v
      · have hno : ¬ ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v := hiff.mp hex
        have h1 : (if ∃ w ∈ C, w ≠ v ∧ ψ w = ψ v then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
        have h2 : (if ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v then (1 : ℝ) else 0) = 0 := by
          split_ifs; rfl
        rw [h1, h2]; norm_num
      · have hall : ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v := fun w hw heq =>
          hex ⟨w, (Finset.mem_erase.mp (Finset.mem_toList.mp hw)).2,
            (Finset.mem_erase.mp (Finset.mem_toList.mp hw)).1, heq⟩
        have h1 : (if ∃ w ∈ C, w ≠ v ∧ ψ w = ψ v then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
        have h2 : (if ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v then (1 : ℝ) else 0) = 1 := by
          split_ifs; rfl
        rw [h1, h2]; norm_num
    have hterm : ∀ v ∈ TC,
        (1 / 2 : ℝ) ≤ avgL q L₁ (fun ψ => 1 - if ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v
          then (1 : ℝ) else 0) φ₀ := fun v hv => by
      have hvC : v ∈ C := hTC_sub hv
      let L_er := (C.erase v).toList
      have hnd_er : L_er.Nodup := Finset.nodup_toList (C.erase v)
      have hv_ner : v ∉ L_er := by simp [L_er]
      have hperm : L₁.Perm (v :: L_er) := by
        refine (List.perm_ext_iff_of_nodup hnd₁ (List.nodup_cons.mpr ⟨hv_ner, hnd_er⟩)).mpr
          fun w => ?_
        simp only [L₁, L_er, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        constructor
        · intro hw
          by_cases hwv : w = v; exact Or.inl hwv; exact Or.inr ⟨hwv, hw⟩
        · rintro (rfl | ⟨_, hw⟩); exact hvC; exact hw
      rw [avgL_sub, avgL_const q hq, avgL_perm q hperm]
      have hsplit : avgL q (v :: L_er)
          (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ v then (1 : ℝ) else 0) φ₀ =
          (∑ c : Fin q, avgL q L_er
            (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ v then (1 : ℝ) else 0)
            (Function.update φ₀ v c)) / q := by
        simp only [avgL, sumL, List.length_cons, pow_succ', div_eq_mul_inv, Finset.sum_mul,
          mul_inv]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hinner : ∀ c : Fin q, avgL q L_er
          (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ v then (1 : ℝ) else 0) (Function.update φ₀ v c) =
          (1 - (1 : ℝ) / q) ^ (C.card - 1) := fun c => by
        have hc1 : avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ v then (1 : ℝ) else 0)
            (Function.update φ₀ v c) =
            avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ c then (1 : ℝ) else 0)
            (Function.update φ₀ v c) := by
          refine avgL_congr_on q L_er _ fun ψ hψ => ?_
          have hvv : ψ v = c := (hψ v hv_ner).trans (Function.update_self v c φ₀)
          rw [hvv]
        rw [hc1]
        have hav : avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ c then (1 : ℝ) else 0)
            (Function.update φ₀ v c) = (1 - (1 : ℝ) / q) ^ L_er.length := by
          convert avgL_avoid_eq q hq L_er hnd_er c (Function.update φ₀ v c)
        rw [hav]
        have hlen : L_er.length = C.card - 1 := by
          simp [L_er, Finset.card_erase_of_mem hvC]
        rw [hlen]
      rw [hsplit]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hqne : (q : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hqne]
      have hhalf := one_sub_pow_ge_4_5_le_half (q := q) (n := C.card - 1) (by omega) (by omega)
      linarith
    have havg_F : (Δ : ℝ) / 23 ≤ avgL q L₁ F φ₀ := by
      rw [hF_sum, avgL_sum]
      have hsum : (TC.card : ℝ) * (1 / 2 : ℝ) ≤
          ∑ v ∈ TC, avgL q L₁ (fun ψ => 1 - if ∀ w ∈ (C.erase v).toList, ψ w ≠ ψ v
            then (1 : ℝ) else 0) φ₀ := by
        have hs := Finset.sum_le_sum fun v hv => hterm v hv
        simpa [Finset.sum_const, nsmul_eq_mul] using hs
      have hTC_R : (Δ : ℝ) / 23 ≤ (TC.card : ℝ) * (1 / 2 : ℝ) := by
        rw [hTC_card]
        have h11 : 23 * ((Δ - 2) / 11) ≥ 2 * Δ - 30 := by omega
        have h23 : 2 * Δ ≤ 23 * ((Δ - 2) / 11) := by omega
        have h23R : (2 : ℝ) * Δ ≤ 23 * (((Δ - 2) / 11 : ℕ) : ℝ) := by exact_mod_cast h23
        linarith
      exact hTC_R.trans hsum
    let s : ℝ := (Δ : ℝ) / 552
    have hs0 : 0 ≤ s := by positivity
    let σ2 : ℝ := 4 * (C.card : ℝ)
    have hCpos : 0 < C.card := by omega
    have hσ2 : 0 < σ2 := by dsimp only [σ2]; positivity
    have hvar : ∑ _w ∈ L₁.toFinset, (2 : ℝ) ^ 2 ≤ σ2 := by
      have hlen : L₁.toFinset.card = C.card := by simp [L₁]
      rw [Finset.sum_const, nsmul_eq_mul, hlen]
      dsimp only [σ2]; linarith
    have hstep_mc : ∀ _w ∈ L₁, (s / (4 * σ2)) * 2 ≤ 1 / 2 := fun _ _ => by
      have hC_R : (4 / 5 : ℝ) * Δ ≤ C.card := by
        have h5 : 4 * Δ ≤ 5 * C.card := by omega
        have h5R : (4 : ℝ) * Δ ≤ 5 * (C.card : ℝ) := by exact_mod_cast h5
        linarith
      have hΔpos : (0 : ℝ) < Δ := by positivity
      dsimp only [s, σ2]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hmc := mcdiarmid_lower q hq L₁ hnd₁ F (fun _ => 2) (fun _ _ => by norm_num) hlip
      hs0 hσ2 hvar hstep_mc φ₀
    have hdom : avgL q L₁ (fun ψ => if Bad₁a ψ then (1 : ℝ) else 0) φ₀ ≤
        avgL q L₁ (fun ψ => if F ψ ≤ avgL q L₁ F φ₀ - s then (1 : ℝ) else 0) φ₀ := by
      refine avgL_le_avgL q hq L₁ (fun ψ => ?_) φ₀
      by_cases hb : Bad₁a ψ
      · have hbN : (domUset M C ψ).card < Δ / 24 := hb
        have h24 : 24 * (domUset M C ψ).card ≤ Δ := by omega
        have h24R : (24 : ℝ) * ((domUset M C ψ).card : ℝ) ≤ Δ := by exact_mod_cast h24
        have hF_le : F ψ ≤ avgL q L₁ F φ₀ - s := by dsimp only [F, s] at *; linarith
        split_ifs; exact le_rfl
      · split_ifs <;> norm_num
    have hexp_le : Real.exp (-s ^ 2 / (8 * σ2)) ≤ Real.exp (-(Δ : ℝ) / 10000000) := by
      refine Real.exp_le_exp.mpr ?_
      have hC_leR : (C.card : ℝ) ≤ Δ := by exact_mod_cast (hC_le.trans (Nat.sub_le Δ 1))
      have hΔpos : (0 : ℝ) < Δ := by positivity
      dsimp only [s, σ2]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hdom.trans (hmc.trans hexp_le)
  have hp1b : avgL q L₁ (fun ψ => if Bad₁b ψ then (1 : ℝ) else 0) φ₀ ≤
      Real.exp (-(Δ : ℝ) / 10000000) := by
    let F : (V → Fin q) → ℝ := fun ψ => ((domSingles C ψ).card : ℝ)
    have hlip : ∀ x ∈ L₁, ∀ ψ a b,
        |F (Function.update ψ x a) - F (Function.update ψ x b)| ≤ 2 := fun x _ ψ a b => by
      let S₁ := domSingles C (Function.update ψ x a)
      let S₂ := domSingles C (Function.update ψ x b)
      have hpair : ∀ A B : Finset V, ∀ d₁ d₂ : Fin q,
          (∀ y ∈ A \ B, ∀ w ∈ C, w ≠ y → Function.update ψ x d₁ w ≠
            Function.update ψ x d₁ y) →
          (∀ y ∈ A \ B, ∃ w ∈ C, w ≠ y ∧ Function.update ψ x d₂ w =
            Function.update ψ x d₂ y) →
          (∀ y ∈ A \ B, y ∈ C) → (A \ B).card ≤ 2 := fun A B d₁ d₂ h1 h2 hC' => by
        refine card_sdiff_le_two_of_pairwise_eq x fun u hu v hv hux hvx => ?_
        have huc : ψ u = d₂ := by
          rcases h2 u hu with ⟨w, hwC, hwu, heq⟩
          by_cases hwx : w = x
          · subst hwx; simpa [Function.update_self, Function.update_of_ne hux] using heq.symm
          · exfalso
            refine h1 u hu w hwC hwu ?_
            simpa [Function.update_of_ne hwx, Function.update_of_ne hux] using heq
        have hvc : ψ v = d₂ := by
          rcases h2 v hv with ⟨w, hwC, hwv, heq⟩
          by_cases hwx : w = x
          · subst hwx; simpa [Function.update_self, Function.update_of_ne hvx] using heq.symm
          · exfalso
            refine h1 v hv w hwC hwv ?_
            simpa [Function.update_of_ne hwx, Function.update_of_ne hvx] using heq
        by_contra huv
        exact h1 u hu v (hC' v hv) (Ne.symm huv)
          (by rw [Function.update_of_ne hvx, Function.update_of_ne hux, hvc, huc])
      have hs12 : (S₁ \ S₂).card ≤ 2 := hpair S₁ S₂ a b
        (fun y hy => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
        (fun y hy => by
          have hy1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
          have hns : y ∉ S₂ := (Finset.mem_sdiff.mp hy).2
          by_contra hnone
          exact hns (Finset.mem_filter.mpr ⟨hy1.1, fun w hw hwy heq => hnone ⟨w, hw, hwy, heq⟩⟩))
        (fun y hy => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1)
      have hs21 : (S₂ \ S₁).card ≤ 2 := hpair S₂ S₁ b a
        (fun y hy => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
        (fun y hy => by
          have hy2 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1
          have hns : y ∉ S₁ := (Finset.mem_sdiff.mp hy).2
          by_contra hnone
          exact hns (Finset.mem_filter.mpr ⟨hy2.1, fun w hw hwy heq => hnone ⟨w, hw, hwy, heq⟩⟩))
        (fun y hy => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1)
      have hi1 := Finset.card_sdiff_add_card_inter S₁ S₂
      have hi2 := Finset.card_sdiff_add_card_inter S₂ S₁
      rw [Finset.inter_comm] at hi2
      dsimp only [F]
      have heq_sub : (S₁.card : ℝ) - (S₂.card : ℝ) =
          ((S₁ \ S₂).card : ℝ) - ((S₂ \ S₁).card : ℝ) := by
        have h1R : ((S₁ \ S₂).card : ℝ) + ((S₁ ∩ S₂).card : ℝ) = (S₁.card : ℝ) := by
          exact_mod_cast hi1
        have h2R : ((S₂ \ S₁).card : ℝ) + ((S₁ ∩ S₂).card : ℝ) = (S₂.card : ℝ) := by
          exact_mod_cast hi2
        linarith
      rw [heq_sub, abs_le]
      have h10 : ((S₁ \ S₂).card : ℝ) ≤ 2 := by exact_mod_cast hs12
      have h20 : ((S₂ \ S₁).card : ℝ) ≤ 2 := by exact_mod_cast hs21
      constructor <;> linarith [show (0 : ℝ) ≤ (S₁ \ S₂).card from by positivity,
        show (0 : ℝ) ≤ (S₂ \ S₁).card from by positivity]
    have hF_sum : F = fun ψ => ∑ y ∈ C, (if ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y
        then (1 : ℝ) else 0) := by
      ext ψ
      dsimp only [F, domSingles]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : (∀ w ∈ C, w ≠ y → ψ w ≠ ψ y) ↔ ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y := by
        simp only [Finset.mem_toList, Finset.mem_erase, ne_eq, and_imp]
        exact ⟨fun h w hw1 hw2 => h w hw2 hw1, fun h w hw1 hw2 => h w hw2 hw1⟩
      by_cases hy : ∀ w ∈ C, w ≠ y → ψ w ≠ ψ y
      · have hy2 := hiff.mp hy
        have h1 : (if ∀ w ∈ C, w ≠ y → ψ w ≠ ψ y then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
        have h2 : (if ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y then (1 : ℝ) else 0) = 1 := by
          split_ifs; rfl
        rw [h1, h2]
      · have hy2 : ¬ ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y := fun h => hy (hiff.mpr h)
        have h1 : (if ∀ w ∈ C, w ≠ y → ψ w ≠ ψ y then (1 : ℝ) else 0) = 0 := by split_ifs; rfl
        have h2 : (if ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y then (1 : ℝ) else 0) = 0 := by
          split_ifs; rfl
        rw [h1, h2]
    have hterm : ∀ y ∈ C,
        (35 / 100 : ℝ) ≤ avgL q L₁ (fun ψ => if ∀ w ∈ (C.erase y).toList, ψ w ≠ ψ y
          then (1 : ℝ) else 0) φ₀ := fun y hy => by
      let L_er := (C.erase y).toList
      have hnd_er : L_er.Nodup := Finset.nodup_toList (C.erase y)
      have hy_ner : y ∉ L_er := by simp [L_er]
      have hperm : L₁.Perm (y :: L_er) := by
        refine (List.perm_ext_iff_of_nodup hnd₁ (List.nodup_cons.mpr ⟨hy_ner, hnd_er⟩)).mpr
          fun w => ?_
        simp only [L₁, L_er, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        constructor
        · intro hw
          by_cases hwy : w = y; exact Or.inl hwy; exact Or.inr ⟨hwy, hw⟩
        · rintro (rfl | ⟨_, hw⟩); exact hy; exact hw
      rw [avgL_perm q hperm]
      have hsplit : avgL q (y :: L_er)
          (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ y then (1 : ℝ) else 0) φ₀ =
          (∑ c : Fin q, avgL q L_er
            (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ y then (1 : ℝ) else 0)
            (Function.update φ₀ y c)) / q := by
        simp only [avgL, sumL, List.length_cons, pow_succ', div_eq_mul_inv, Finset.sum_mul,
          mul_inv]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hinner : ∀ c : Fin q, avgL q L_er
          (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ y then (1 : ℝ) else 0) (Function.update φ₀ y c) =
          (1 - (1 : ℝ) / q) ^ (C.card - 1) := fun c => by
        have hc1 : avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ ψ y then (1 : ℝ) else 0)
            (Function.update φ₀ y c) =
            avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ c then (1 : ℝ) else 0)
            (Function.update φ₀ y c) := by
          refine avgL_congr_on q L_er _ fun ψ hψ => ?_
          have hyy : ψ y = c := (hψ y hy_ner).trans (Function.update_self y c φ₀)
          rw [hyy]
        rw [hc1]
        have hav : avgL q L_er (fun ψ => if ∀ w ∈ L_er, ψ w ≠ c then (1 : ℝ) else 0)
            (Function.update φ₀ y c) = (1 - (1 : ℝ) / q) ^ L_er.length := by
          convert avgL_avoid_eq q hq L_er hnd_er c (Function.update φ₀ y c)
        rw [hav]
        have hlen : L_er.length = C.card - 1 := by
          simp [L_er, Finset.card_erase_of_mem hy]
        rw [hlen]
      rw [hsplit]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hqne : (q : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel_left₀ _ hqne]
      have hΔ1 := one_sub_pow_Δ_ge hΔ (rfl : q = Δ - 1)
      have hqposR : (0 : ℝ) < q := by positivity
      have hb0 : 0 ≤ 1 - (1 : ℝ) / q := by
        have : (1 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast hq)
        linarith
      have hb1 : 1 - (1 : ℝ) / q ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / q by positivity]
      exact hΔ1.trans (pow_le_pow_of_le_one hb0 hb1 (by omega))
    have havg_F : (35 / 100 : ℝ) * (C.card : ℝ) ≤ avgL q L₁ F φ₀ := by
      rw [hF_sum, avgL_sum]
      have hs := Finset.sum_le_sum fun y hy => hterm y hy
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
    let s : ℝ := (1 / 100 : ℝ) * (C.card : ℝ)
    have hs0 : 0 ≤ s := by positivity
    let σ2 : ℝ := 4 * (C.card : ℝ)
    have hCpos : 0 < C.card := by omega
    have hσ2 : 0 < σ2 := by dsimp only [σ2]; positivity
    have hvar : ∑ _w ∈ L₁.toFinset, (2 : ℝ) ^ 2 ≤ σ2 := by
      have hlen : L₁.toFinset.card = C.card := by simp [L₁]
      rw [Finset.sum_const, nsmul_eq_mul, hlen]
      dsimp only [σ2]; linarith
    have hstep_mc : ∀ _w ∈ L₁, (s / (4 * σ2)) * 2 ≤ 1 / 2 := fun _ _ => by
      have hC_pos : (0 : ℝ) < C.card := by positivity
      dsimp only [s, σ2]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hmc := mcdiarmid_lower q hq L₁ hnd₁ F (fun _ => 2) (fun _ _ => by norm_num) hlip
      hs0 hσ2 hvar hstep_mc φ₀
    have hdom : avgL q L₁ (fun ψ => if Bad₁b ψ then (1 : ℝ) else 0) φ₀ ≤
        avgL q L₁ (fun ψ => if F ψ ≤ avgL q L₁ F φ₀ - s then (1 : ℝ) else 0) φ₀ := by
      refine avgL_le_avgL q hq L₁ (fun ψ => ?_) φ₀
      by_cases hb : Bad₁b ψ
      · have hF_le : F ψ ≤ avgL q L₁ F φ₀ - s := by dsimp only [F, Bad₁b, s] at *; linarith
        split_ifs; exact le_rfl
      · split_ifs <;> norm_num
    have hexp_le : Real.exp (-s ^ 2 / (8 * σ2)) ≤ Real.exp (-(Δ : ℝ) / 10000000) := by
      refine Real.exp_le_exp.mpr ?_
      have hC_geR : (4 / 5 : ℝ) * Δ ≤ C.card := by
        have h5 : 4 * Δ ≤ 5 * C.card := by omega
        have h5R : (4 : ℝ) * Δ ≤ 5 * (C.card : ℝ) := by exact_mod_cast h5
        linarith
      have hC_pos : (0 : ℝ) < C.card := by positivity
      dsimp only [s, σ2]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hdom.trans (hmc.trans hexp_le)
  have hsum_le : avgL q L₁ (fun ψ => if domBad1 M C ψ then (1 : ℝ) else 0) φ₀ ≤
      avgL q L₁ (fun ψ => if Bad₁a ψ then (1 : ℝ) else 0) φ₀ +
      avgL q L₁ (fun ψ => if Bad₁b ψ then (1 : ℝ) else 0) φ₀ := by
    rw [← avgL_add]
    refine avgL_le_avgL q hq L₁ (fun ψ => ?_) φ₀
    by_cases h1 : domBad1 M C ψ
    · have h1' : Bad₁a ψ ∨ Bad₁b ψ := h1
      rcases h1' with ha | hb
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · have h1' : ¬ Bad₁a ψ ∧ ¬ Bad₁b ψ := not_or.mp h1
      have hna := h1'.1
      have hnb := h1'.2
      split_ifs; norm_num
  exact hsum_le.trans (add_le_add hp1a hp1b |>.trans_eq (by ring))

lemma domGood2_of_agree {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} {t : V × V × V}
    (ht : t ∈ domCliqueT M C) {ψ ψ₁ : V → Fin (Δ - 1)}
    (hagree : ∀ w ∈ C ∪ domTab M C, ψ w = ψ₁ w) :
    domGood2 G C (domTab M C) t ψ ↔ domGood2 G C (domTab M C) t ψ₁ := by
  have hC_sub : ∀ w ∈ C, ψ w = ψ₁ w := fun w hw => hagree w (Finset.mem_union_left _ hw)
  have ht21 : t.2.1 ∈ domTab M C :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
  have ht22 : t.2.2 ∈ domTab M C :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
  have hs := domSingles_eq_of_agree hC_sub
  simp only [domGood2, hs]
  constructor <;> rintro ⟨y₁, hy1, y₂, hy2, h12, e1, e2, a1, a2⟩
  · have hy1C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
    have hy2C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
    refine ⟨y₁, hy1, y₂, hy2, h12, ?_, ?_, ?_, ?_⟩
    · rw [← hagree _ (Finset.mem_union_right _ ht21), ← hC_sub y₁ hy1C]; exact e1
    · rw [← hagree _ (Finset.mem_union_right _ ht22), ← hC_sub y₂ hy2C]; exact e2
    · intro w hw hwt; rw [← hagree _ (Finset.mem_union_right _ hw), ← hC_sub y₁ hy1C]
      exact a1 w hw hwt
    · intro w hw hwt; rw [← hagree _ (Finset.mem_union_right _ hw), ← hC_sub y₂ hy2C]
      exact a2 w hw hwt
  · have hy1C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
    have hy2C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
    refine ⟨y₁, hy1, y₂, hy2, h12, ?_, ?_, ?_, ?_⟩
    · rw [hagree _ (Finset.mem_union_right _ ht21), hC_sub y₁ hy1C]; exact e1
    · rw [hagree _ (Finset.mem_union_right _ ht22), hC_sub y₂ hy2C]; exact e2
    · intro w hw hwt; rw [hagree _ (Finset.mem_union_right _ hw), hC_sub y₁ hy1C]
      exact a1 w hw hwt
    · intro w hw hwt; rw [hagree _ (Finset.mem_union_right _ hw), hC_sub y₂ hy2C]
      exact a2 w hw hwt

lemma prob_domClique_stage2 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ)
    (ψ₁ : V → Fin (Δ - 1)) (hgood1 : ¬ domBad1 M C ψ₁) :
    let q := Δ - 1
    avgL q (domTab M C).toList (fun ψ : V → Fin q => if domBad2 M C ψ then (1 : ℝ) else 0)
      ψ₁ ≤ Real.exp (-(Δ : ℝ) / 5000000000) := by
  intro q
  have hq : 0 < q := by have := M.hΔ; omega
  have hΔ := M.hΔ
  have hspec := domCliqueT_spec M hC
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC_big).2.1
  have hC_ge : (4 * Δ) / 5 + 1 ≤ C.card := (Finset.mem_filter.mp hC_big).2.2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  let T := domCliqueT M C
  let Tab := domTab M C
  let L₂ := Tab.toList
  have hnd₂ : L₂.Nodup := Finset.nodup_toList Tab
  have hdisj_CT : Disjoint C Tab := by
    rw [Finset.disjoint_left]
    intro x hxC hxTab
    rcases Finset.mem_union.mp hxTab with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact (hspec.2.1 t ht).2.1 hxC
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact (hspec.2.1 t ht).2.2.1 hxC
  have hg1 : Δ / 24 ≤ (domUset M C ψ₁).card ∧
      (34 / 100 : ℝ) * (C.card : ℝ) ≤ (domSingles C ψ₁).card := by
    dsimp only [domBad1] at hgood1
    push Not at hgood1
    exact hgood1
  let T_U := T.filter fun t => t.1 ∈ domUset M C ψ₁
  have hTU_card : (domUset M C ψ₁).card = T_U.card := by
    refine (Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_).symm
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · intro t₁ ht1 t₂ ht2 heq
      by_contra hne
      exact Finset.disjoint_left.mp
        (hspec.2.2 t₁ (Finset.mem_filter.mp ht1).1 t₂ (Finset.mem_filter.mp ht2).1 hne)
        (Finset.mem_insert_self _ _) (by rw [heq]; exact Finset.mem_insert_self _ _)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_img, _⟩
      rcases Finset.mem_image.mp hv_img with ⟨t, htT, rfl⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨htT, hv⟩, rfl⟩
  have hTU_ge : Δ / 24 ≤ T_U.card := by omega
  let S := domSingles C ψ₁
  let S_a : V × V × V → Finset V := fun t => S \ G.neighborFinset t.2.1
  let S_b : V × V × V → Finset V := fun t => S \ G.neighborFinset t.2.2
  have hS_minus : ∀ u : V, (G.neighborFinset u ∩ C).card ≤ Δ - C.card + 3 →
      (Δ : ℝ) / 15 ≤ (S \ G.neighborFinset u).card := fun u hu => by
    have hSC : S ⊆ C := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_inter S (G.neighborFinset u)
    have hinter : (S ∩ G.neighborFinset u).card ≤ (G.neighborFinset u ∩ C).card := by
      rw [Finset.inter_comm]
      exact Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hSC)
    have h1 : S.card ≤ (S \ G.neighborFinset u).card + (Δ - C.card + 3) := by omega
    have h1R : (S.card : ℝ) ≤ ((S \ G.neighborFinset u).card : ℝ) +
        ((Δ - C.card + 3 : ℕ) : ℝ) := by exact_mod_cast h1
    have hsubR : ((Δ - C.card + 3 : ℕ) : ℝ) = (Δ : ℝ) - C.card + 3 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : C.card ≤ Δ)]; norm_num
    have hC_geR : (4 / 5 : ℝ) * Δ ≤ C.card := by
      have h5 : 4 * Δ ≤ 5 * C.card := by omega
      have h5R : (4 : ℝ) * Δ ≤ 5 * (C.card : ℝ) := by exact_mod_cast h5
      linarith
    have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith [hg1.2]
  have hSa_ge : ∀ t ∈ T_U, (Δ : ℝ) / 15 ≤ (S_a t).card := fun t ht =>
    hS_minus t.2.1 (hspec.2.1 t (Finset.mem_filter.mp ht).1).2.2.2.2.2.2.1
  have hSb_ge : ∀ t ∈ T_U, (Δ : ℝ) / 15 ≤ (S_b t).card := fun t ht =>
    hS_minus t.2.2 (hspec.2.1 t (Finset.mem_filter.mp ht).1).2.2.2.2.2.2.2
  let Good₂ : V × V × V → (V → Fin q) → Prop := fun t ψ =>
    ∃ y₁ ∈ S_a t, ∃ y₂ ∈ S_b t, y₁ ≠ y₂ ∧ ψ t.2.1 = ψ₁ y₁ ∧ ψ t.2.2 = ψ₁ y₂ ∧
      (∀ w ∈ Tab, w ≠ t.2.1 → ψ w ≠ ψ₁ y₁) ∧ (∀ w ∈ Tab, w ≠ t.2.2 → ψ w ≠ ψ₁ y₂)
  have hcongr_b : avgL q L₂ (fun ψ => if domBad2 M C ψ then (1 : ℝ) else 0) ψ₁ =
      avgL q L₂ (fun ψ => if (T_U.filter fun t => Good₂ t ψ).card < Δ / 24000
        then (1 : ℝ) else 0) ψ₁ := by
    refine avgL_congr_on q L₂ ψ₁ fun ψ hψ => ?_
    have hC_ag : ∀ w ∈ C, ψ w = ψ₁ w := fun w hw =>
      hψ w (by simp only [L₂, Finset.mem_toList]; exact Finset.disjoint_left.mp hdisj_CT hw)
    have hu_eq : domUset M C ψ = domUset M C ψ₁ := domUset_eq_of_agree M hC hC_ag
    have hs_eq : domSingles C ψ = S := domSingles_eq_of_agree hC_ag
    have hf_eq : (T.filter fun t => t.1 ∈ domUset M C ψ ∧ domGood2 G C Tab t ψ) =
        (T_U.filter fun t => Good₂ t ψ) := by
      ext t
      simp only [T_U, Finset.mem_filter, hu_eq, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      dsimp only [domGood2, Good₂, S_a, S_b]
      rw [hs_eq]
      constructor <;> rintro ⟨y₁, hy1, y₂, hy2, h12, e1, e2, a1, a2⟩
      · have hy1C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
        have hy2C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
        refine ⟨y₁, hy1, y₂, hy2, h12, ?_, ?_, ?_, ?_⟩
        · rw [hC_ag y₁ hy1C] at e1; exact e1
        · rw [hC_ag y₂ hy2C] at e2; exact e2
        · intro w hw hwt; rw [← hC_ag y₁ hy1C]; exact a1 w hw hwt
        · intro w hw hwt; rw [← hC_ag y₂ hy2C]; exact a2 w hw hwt
      · have hy1C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
        have hy2C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
        refine ⟨y₁, hy1, y₂, hy2, h12, ?_, ?_, ?_, ?_⟩
        · rw [hC_ag y₁ hy1C]; exact e1
        · rw [hC_ag y₂ hy2C]; exact e2
        · intro w hw hwt; rw [hC_ag y₁ hy1C]; exact a1 w hw hwt
        · intro w hw hwt; rw [hC_ag y₂ hy2C]; exact a2 w hw hwt
    have hiff : domBad2 M C ψ ↔ (T_U.filter fun t => Good₂ t ψ).card < Δ / 24000 := by
      dsimp only [domBad2]
      rw [hf_eq]
    by_cases hb : domBad2 M C ψ
    · have hb2 := hiff.mp hb; split_ifs; rfl
    · have hb2 := mt hiff.mpr hb; split_ifs; rfl
  rw [hcongr_b]
  let F : (V → Fin q) → ℝ := fun ψ => ((T_U.filter fun t => Good₂ t ψ).card : ℝ)
  have hlip : ∀ z ∈ L₂, ∀ ψ a b,
      |F (Function.update ψ z a) - F (Function.update ψ z b)| ≤ 2 := fun z hz ψ a b => by
    have ht0_ex : ∃ t₀ : V × V × V, ∀ t ∈ T_U, z = t.2.1 ∨ z = t.2.2 → t = t₀ := by
      by_cases hex : ∃ t ∈ T_U, z = t.2.1 ∨ z = t.2.2
      · refine ⟨Classical.choose hex, fun t ht hzt => ?_⟩
        have hc := Classical.choose_spec hex
        by_contra hne
        have hd := triple_disj_ne (hspec.2.2 t (Finset.mem_filter.mp ht).1
          (Classical.choose hex) (Finset.mem_filter.mp hc.1).1 hne)
        rcases hzt with rfl | rfl <;> rcases hc.2 with h' | h'
        · exact absurd (Finset.disjoint_left.mp (hspec.2.2 t (Finset.mem_filter.mp ht).1
            (Classical.choose hex) (Finset.mem_filter.mp hc.1).1 hne)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (by rw [← h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            (fun x => x)
        · exact hd.2.2.1 h'
        · exact hd.2.2.2.1 h'
        · exact hd.2.2.2.2 h'
      · exact ⟨(z, z, z), fun t ht hzt => absurd ⟨t, ht, hzt⟩ hex⟩
    rcases ht0_ex with ⟨t₀, ht₀⟩
    let A₁ := T_U.filter fun t => Good₂ t (Function.update ψ z a)
    let A₂ := T_U.filter fun t => Good₂ t (Function.update ψ z b)
    have hdiff_le : ∀ d₁ d₂ : Fin q, ∀ B₁ B₂ : Finset (V × V × V),
        (∀ t ∈ B₁ \ B₂, t ∈ T_U ∧ Good₂ t (Function.update ψ z d₁) ∧
          ¬ Good₂ t (Function.update ψ z d₂)) → (B₁ \ B₂).card ≤ 2 := fun d₁ d₂ B₁ B₂ hB => by
      refine card_sdiff_le_two_of_pairwise_eq t₀ fun t₁ ht1 t₂ ht2 h1t0 h2t0 => ?_
      have hb1 := hB t₁ ht1
      have hb2 := hB t₂ ht2
      have hz11 : z ≠ t₁.2.1 := fun h => h1t0 (ht₀ t₁ hb1.1 (Or.inl h))
      have hz12 : z ≠ t₁.2.2 := fun h => h1t0 (ht₀ t₁ hb1.1 (Or.inr h))
      have hz21 : z ≠ t₂.2.1 := fun h => h2t0 (ht₀ t₂ hb2.1 (Or.inl h))
      have hz22 : z ≠ t₂.2.2 := fun h => h2t0 (ht₀ t₂ hb2.1 (Or.inr h))
      rcases hb1.2.1 with ⟨y₁₁, _, y₁₂, _, h12_1, e11, e12, all11, all12⟩
      rcases hb2.2.1 with ⟨y₂₁, _, y₂₂, _, h12_2, e21, e22, all21, all22⟩
      have hd1 : d₂ = ψ₁ y₁₁ ∨ d₂ = ψ₁ y₁₂ := by
        by_contra hnd
        push Not at hnd
        apply hb1.2.2
        refine ⟨y₁₁, ‹_›, y₁₂, ‹_›, h12_1, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hz11.symm]
          rw [Function.update_of_ne hz11.symm] at e11; exact e11
        · rw [Function.update_of_ne hz12.symm]
          rw [Function.update_of_ne hz12.symm] at e12; exact e12
        · intro w hw hwt
          by_cases hwz : w = z
          · subst hwz; rw [Function.update_self]; exact hnd.1
          · rw [Function.update_of_ne hwz]
            have ha := all11 w hw hwt
            rw [Function.update_of_ne hwz] at ha; exact ha
        · intro w hw hwt
          by_cases hwz : w = z
          · subst hwz; rw [Function.update_self]; exact hnd.2
          · rw [Function.update_of_ne hwz]
            have ha := all12 w hw hwt
            rw [Function.update_of_ne hwz] at ha; exact ha
      have hd2 : d₂ = ψ₁ y₂₁ ∨ d₂ = ψ₁ y₂₂ := by
        by_contra hnd
        push Not at hnd
        apply hb2.2.2
        refine ⟨y₂₁, ‹_›, y₂₂, ‹_›, h12_2, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hz21.symm]
          rw [Function.update_of_ne hz21.symm] at e21; exact e21
        · rw [Function.update_of_ne hz22.symm]
          rw [Function.update_of_ne hz22.symm] at e22; exact e22
        · intro w hw hwt
          by_cases hwz : w = z
          · subst hwz; rw [Function.update_self]; exact hnd.1
          · rw [Function.update_of_ne hwz]
            have ha := all21 w hw hwt
            rw [Function.update_of_ne hwz] at ha; exact ha
        · intro w hw hwt
          by_cases hwz : w = z
          · subst hwz; rw [Function.update_self]; exact hnd.2
          · rw [Function.update_of_ne hwz]
            have ha := all22 w hw hwt
            rw [Function.update_of_ne hwz] at ha; exact ha
      by_contra hne12
      have htd := triple_disj_ne (hspec.2.2 t₁ (Finset.mem_filter.mp hb1.1).1
        t₂ (Finset.mem_filter.mp hb2.1).1 hne12)
      have ht21_Tab : t₂.2.1 ∈ Tab :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb2.1).1)
      have ht22_Tab : t₂.2.2 ∈ Tab :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb2.1).1)
      have ha21 := all11 t₂.2.1 ht21_Tab htd.2.1.symm
      have ha22 := all11 t₂.2.2 ht22_Tab htd.2.2.1.symm
      have hb21 := all12 t₂.2.1 ht21_Tab htd.2.2.2.1.symm
      have hb22 := all12 t₂.2.2 ht22_Tab htd.2.2.2.2.symm
      rw [e21] at ha21 hb21
      rw [e22] at ha22 hb22
      rcases hd1 with rfl | rfl <;> rcases hd2 with h' | h'
      · exact ha21 h'.symm
      · exact ha22 h'.symm
      · exact hb21 h'.symm
      · exact hb22 h'.symm
    have hs12 : (A₁ \ A₂).card ≤ 2 := hdiff_le a b A₁ A₂ fun t ht => by
      have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1
      have h2 := (Finset.mem_sdiff.mp ht).2
      exact ⟨h1.1, h1.2, fun hg => h2 (Finset.mem_filter.mpr ⟨h1.1, hg⟩)⟩
    have hs21 : (A₂ \ A₁).card ≤ 2 := hdiff_le b a A₂ A₁ fun t ht => by
      have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1
      have h2 := (Finset.mem_sdiff.mp ht).2
      exact ⟨h1.1, h1.2, fun hg => h2 (Finset.mem_filter.mpr ⟨h1.1, hg⟩)⟩
    have hi1 := Finset.card_sdiff_add_card_inter A₁ A₂
    have hi2 := Finset.card_sdiff_add_card_inter A₂ A₁
    rw [Finset.inter_comm] at hi2
    dsimp only [F]
    have heq_sub : (A₁.card : ℝ) - (A₂.card : ℝ) = ((A₁ \ A₂).card : ℝ) - ((A₂ \ A₁).card : ℝ) := by
      have h1R : ((A₁ \ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₁.card : ℝ) := by
        exact_mod_cast hi1
      have h2R : ((A₂ \ A₁).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₂.card : ℝ) := by
        exact_mod_cast hi2
      linarith
    rw [heq_sub, abs_le]
    have h10 : ((A₁ \ A₂).card : ℝ) ≤ 2 := by exact_mod_cast hs12
    have h20 : ((A₂ \ A₁).card : ℝ) ≤ 2 := by exact_mod_cast hs21
    constructor <;> linarith [show (0 : ℝ) ≤ (A₁ \ A₂).card from by positivity,
      show (0 : ℝ) ≤ (A₂ \ A₁).card from by positivity]
  have hTab_le : Tab.card ≤ 2 * (Δ / 11) := by
    dsimp only [Tab, domTab, T]
    have h1 := Finset.card_union_le ((domCliqueT M C).image (·.2.1))
      ((domCliqueT M C).image (·.2.2))
    have h2 : ((domCliqueT M C).image (·.2.1)).card ≤ (domCliqueT M C).card := Finset.card_image_le
    have h3 : ((domCliqueT M C).image (·.2.2)).card ≤ (domCliqueT M C).card := Finset.card_image_le
    have hT_le : (domCliqueT M C).card ≤ Δ / 11 := by rw [hspec.1]; omega
    omega
  have hterm : ∀ t ∈ T_U,
      (1 / 460 : ℝ) ≤ avgL q L₂ (fun ψ => if Good₂ t ψ then (1 : ℝ) else 0) ψ₁ := fun t ht => by
    have htT := (Finset.mem_filter.mp ht).1
    have hts := hspec.2.1 t htT
    let a := t.2.1
    let b := t.2.2
    have hab : a ≠ b := hts.2.2.2.1
    have haTab : a ∈ Tab := Finset.mem_union_left _ (Finset.mem_image_of_mem _ htT)
    have hbTab : b ∈ Tab := Finset.mem_union_right _ (Finset.mem_image_of_mem _ htT)
    let L_r := (Tab \ {a, b}).toList
    have hnd_r : L_r.Nodup := Finset.nodup_toList (Tab \ {a, b})
    have ha_nr : a ∉ L_r := by simp [L_r]
    have hb_nr : b ∉ L_r := by simp [L_r]
    have hperm : L₂.Perm ([a, b] ++ L_r) := by
      have hnd_ab : ([a, b] ++ L_r).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hab, ha_nr], List.nodup_cons.mpr ⟨hb_nr, hnd_r⟩⟩
      refine (List.perm_ext_iff_of_nodup hnd₂ hnd_ab).mpr fun x => ?_
      simp only [L₂, L_r, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_cases hxab : x = a ∨ x = b; exact Or.inl hxab; exact Or.inr ⟨hx, hxab⟩
      · rintro ((rfl | rfl) | ⟨hx, _⟩); exact haTab; exact hbTab; exact hx
    rw [avgL_perm q hperm, avgL_append]
    let P_ab := (S_a t ×ˢ S_b t).filter fun p => p.1 ≠ p.2
    let PairCols := P_ab.image fun p => (ψ₁ p.1, ψ₁ p.2)
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - (2 : ℝ) / q) ^ L_r.length := by
      have hqposR : (0 : ℝ) < q := by positivity
      have h2q1 : (2 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast (by omega : 2 ≤ q))
      have hber := bernoulli_one_sub_ge ((2 : ℝ) / q) (by positivity) h2q1 L_r.length
      have hsub_le : L_r.length ≤ 2 * (Δ / 11) := by
        simpa [L_r] using (Finset.card_le_card Finset.sdiff_subset).trans hTab_le
      have h_lin : (1 / 2 : ℝ) ≤ 1 - (L_r.length : ℝ) * ((2 : ℝ) / q) := by
        have h4 : (L_r.length : ℝ) * ((2 : ℝ) / q) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hqposR]
          have h11 : 4 * L_r.length ≤ q := by omega
          have h11R : (4 : ℝ) * (L_r.length : ℝ) ≤ q := by exact_mod_cast h11
          linarith
        linarith
      exact h_lin.trans hber
    have hinner : ∀ ψ' : V → Fin q,
        (if (ψ' a, ψ' b) ∈ PairCols then (1 / 2 : ℝ) else 0) ≤
          avgL q L_r (fun ψ => if Good₂ t ψ then (1 : ℝ) else 0) ψ' := fun ψ' => by
      by_cases hpc : (ψ' a, ψ' b) ∈ PairCols
      · rcases Finset.mem_image.mp hpc with ⟨⟨y₁, y₂⟩, hyP, hy_eq⟩
        have hy1Sa : y₁ ∈ S_a t := (Finset.mem_product.mp (Finset.mem_filter.mp hyP).1).1
        have hy2Sb : y₂ ∈ S_b t := (Finset.mem_product.mp (Finset.mem_filter.mp hyP).1).2
        have h12 : y₁ ≠ y₂ := (Finset.mem_filter.mp hyP).2
        have hc1 : ψ' a = ψ₁ y₁ := (Prod.mk.inj hy_eq).1.symm
        have hc2 : ψ' b = ψ₁ y₂ := (Prod.mk.inj hy_eq).2.symm
        have hne_c : ψ' a ≠ ψ' b := by
          rw [hc1, hc2]
          exact fun h => h12 (domSingles_injOn C ψ₁
            (Finset.mem_sdiff.mp hy1Sa).1 (Finset.mem_sdiff.mp hy2Sb).1 h)
        have hav : avgL q L_r (fun ψ => if ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b
            then (1 : ℝ) else 0) ψ' = (1 - (2 : ℝ) / q) ^ L_r.length := by
          convert avgL_avoid_pair q (by omega) L_r hnd_r hne_c ψ'
        have hcongr : avgL q L_r (fun ψ => if ψ a = ψ' a ∧ ψ b = ψ' b ∧
            (∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b) then (1 : ℝ) else 0) ψ' =
            avgL q L_r (fun ψ => if ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b
              then (1 : ℝ) else 0) ψ' := by
          refine avgL_congr_on q L_r ψ' fun ψ hψ => ?_
          have hpa : ψ a = ψ' a := hψ a ha_nr
          have hpb : ψ b = ψ' b := hψ b hb_nr
          by_cases hll : ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b
          · have : ψ a = ψ' a ∧ ψ b = ψ' b ∧ ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b :=
              ⟨hpa, hpb, hll⟩
            split_ifs; rfl
          · have : ¬ (ψ a = ψ' a ∧ ψ b = ψ' b ∧ ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b) :=
              fun h => hll h.2.2
            split_ifs; rfl
        have hle : avgL q L_r (fun ψ => if ψ a = ψ' a ∧ ψ b = ψ' b ∧
            (∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b) then (1 : ℝ) else 0) ψ' ≤
            avgL q L_r (fun ψ => if Good₂ t ψ then (1 : ℝ) else 0) ψ' := by
          refine avgL_le_avgL q hq L_r (fun ψ => ?_) ψ'
          by_cases hcnd : ψ a = ψ' a ∧ ψ b = ψ' b ∧ ∀ w ∈ L_r, ψ w ≠ ψ' a ∧ ψ w ≠ ψ' b
          · have hgood : Good₂ t ψ := by
              refine ⟨y₁, hy1Sa, y₂, hy2Sb, h12, hcnd.1.trans hc1, hcnd.2.1.trans hc2, ?_, ?_⟩
              · intro w hw hwa
                by_cases hwb : w = b
                · subst hwb; rw [hcnd.2.1, ← hc1]; exact hne_c.symm
                · have hwL : w ∈ L_r := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
                    ⟨hw, fun h => by
                      rcases Finset.mem_insert.mp h with h1 | h2
                      · exact hwa h1
                      · exact hwb (Finset.mem_singleton.mp h2)⟩)
                  rw [← hc1]; exact (hcnd.2.2 w hwL).1
              · intro w hw hwb
                by_cases hwa : w = a
                · subst hwa; rw [hcnd.1, ← hc2]; exact hne_c
                · have hwL : w ∈ L_r := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
                    ⟨hw, fun h => by
                      rcases Finset.mem_insert.mp h with h1 | h2
                      · exact hwa h1
                      · exact hwb (Finset.mem_singleton.mp h2)⟩)
                  rw [← hc2]; exact (hcnd.2.2 w hwL).2
            split_ifs; exact le_rfl
          · split_ifs <;> norm_num
        have h12' : (if (ψ' a, ψ' b) ∈ PairCols then (1 / 2 : ℝ) else 0) = 1 / 2 := by
          split_ifs; rfl
        rw [h12']
        exact hpow_ge.trans (hav ▸ hcongr ▸ hle)
      · split_ifs
        exact avgL_nonneg q hq L_r (fun _ => by split_ifs <;> norm_num) ψ'
    have hlow := avgL_le_avgL q hq [a, b] hinner ψ₁
    have hcalc : (avgL q [a, b] (fun ψ' =>
        if (ψ' a, ψ' b) ∈ PairCols then (1 / 2 : ℝ) else 0) ψ₁) =
        ((PairCols.card : ℝ) * (1 / 2 : ℝ)) / (q : ℝ) ^ 2 := by
      simp only [avgL, sumL, List.length_cons, List.length_nil, zero_add]
      congr 1
      have hupd : ∀ c₁ c₂ : Fin q,
          (if ((Function.update (Function.update ψ₁ a c₁) b c₂) a,
              (Function.update (Function.update ψ₁ a c₁) b c₂) b) ∈ PairCols
            then (1 / 2 : ℝ) else 0) = if (c₁, c₂) ∈ PairCols then 1 / 2 else 0 :=
        fun c₁ c₂ => by rw [Function.update_of_ne hab, Function.update_self, Function.update_self]
      simp_rw [hupd]
      have hsum_prod : (∑ c₁ : Fin q, ∑ c₂ : Fin q,
          if (c₁, c₂) ∈ PairCols then (1 / 2 : ℝ) else 0) =
          ∑ p : Fin q × Fin q, if p ∈ PairCols then (1 / 2 : ℝ) else 0 :=
        (Fintype.sum_prod_type fun p : Fin q × Fin q =>
          if p ∈ PairCols then (1 / 2 : ℝ) else 0).symm
      rw [hsum_prod]
      have hsum_f : ∑ p : Fin q × Fin q, (if p ∈ PairCols then (1 / 2 : ℝ) else 0) =
          (PairCols.card : ℝ) * (1 / 2 : ℝ) := by
        have hsum_ite : (∑ p : Fin q × Fin q, if p ∈ PairCols then (1 / 2 : ℝ) else 0) =
            ∑ _p ∈ Finset.univ.filter (fun p : Fin q × Fin q => p ∈ PairCols), (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter]
        have h1 : Finset.univ.filter (fun p : Fin q × Fin q => p ∈ PairCols) = PairCols := by
          ext p; simp
        rw [hsum_ite, h1, Finset.sum_const, nsmul_eq_mul]
      exact hsum_f
    have hP_card : (Δ : ℝ) / 15 * ((Δ : ℝ) / 15 - 1) ≤ (PairCols.card : ℝ) := by
      have hinj : Set.InjOn (fun p : V × V => (ψ₁ p.1, ψ₁ p.2)) (P_ab : Set (V × V)) := by
        rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy heq
        have hxS1 : x₁ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hx).1).1).1
        have hxS2 : x₂ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hx).1).2).1
        have hyS1 : y₁ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hy).1).1).1
        have hyS2 : y₂ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hy).1).2).1
        have h1 := domSingles_injOn C ψ₁ hxS1 hyS1 (Prod.mk.inj heq).1
        have h2 := domSingles_injOn C ψ₁ hxS2 hyS2 (Prod.mk.inj heq).2
        ext <;> simp [h1, h2]
      have hpc_eq : PairCols.card = P_ab.card := Finset.card_image_of_injOn hinj
      have hsub_P : P_ab ⊆ S_a t ×ˢ S_b t := Finset.filter_subset _ _
      have hsdiff_eq := Finset.card_sdiff_add_card_inter (S_a t ×ˢ S_b t) P_ab
      rw [Finset.inter_eq_right.mpr hsub_P] at hsdiff_eq
      have hsdiff_sub : (S_a t ×ˢ S_b t) \ P_ab ⊆ (S_a t).image fun y => (y, y) := fun p hp => by
        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
        have hpeq : p.1 = p.2 := by
          by_contra hne
          exact hp2 (Finset.mem_filter.mpr ⟨hp1, hne⟩)
        exact Finset.mem_image.mpr ⟨p.1, (Finset.mem_product.mp hp1).1, by ext <;> simp [hpeq]⟩
      have hdiag_le : ((S_a t ×ˢ S_b t) \ P_ab).card ≤ (S_a t).card :=
        (Finset.card_le_card hsdiff_sub).trans Finset.card_image_le
      rw [Finset.card_product] at hsdiff_eq
      have hP_ge : (S_a t).card * (S_b t).card ≤ P_ab.card + (S_a t).card := by omega
      have hPR : ((S_a t).card : ℝ) * ((S_b t).card : ℝ) ≤ (PairCols.card : ℝ) + (S_a t).card := by
        rw [hpc_eq]; exact_mod_cast hP_ge
      have ha15 := hSa_ge t ht
      have hb15 := hSb_ge t ht
      have hmul : (Δ : ℝ) / 15 * ((Δ : ℝ) / 15 - 1) ≤ ((S_a t).card : ℝ) * ((S_b t).card - 1) := by
        have hΔ0 : 0 ≤ (Δ : ℝ) / 15 - 1 := by
          have : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
          linarith
        nlinarith
      linarith
    have hq_le : (q : ℝ) ≤ Δ := by exact_mod_cast Nat.sub_le Δ 1
    have hnum : (1 / 460 : ℝ) ≤ ((PairCols.card : ℝ) * (1 / 2 : ℝ)) / (q : ℝ) ^ 2 := by
      have hqposR : (0 : ℝ) < q := by positivity
      have hΔpos : (0 : ℝ) < Δ := by positivity
      have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      rw [le_div_iff₀ (by positivity)]
      have hq2_le : (q : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact hnum.trans (hcalc ▸ hlow)
  have havg_F : (Δ : ℝ) / 12000 ≤ avgL q L₂ F ψ₁ := by
    dsimp only [F]
    have hF_sum : (fun ψ => ((T_U.filter fun t => Good₂ t ψ).card : ℝ)) =
        fun ψ => ∑ t ∈ T_U, (if Good₂ t ψ then (1 : ℝ) else 0) := by
      ext ψ; rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hF_sum, avgL_sum]
    have hsum : (T_U.card : ℝ) * (1 / 460 : ℝ) ≤
        ∑ t ∈ T_U, avgL q L₂ (fun ψ => if Good₂ t ψ then (1 : ℝ) else 0) ψ₁ := by
      have hs := Finset.sum_le_sum fun t ht => hterm t ht
      simpa [Finset.sum_const, nsmul_eq_mul] using hs
    have hTU_R : (Δ : ℝ) / 12000 ≤ (T_U.card : ℝ) * (1 / 460 : ℝ) := by
      have h24 : 24 * T_U.card ≥ Δ - 23 := by omega
      have hTU_24 : (Δ - 23 : ℝ) / 24 ≤ (T_U.card : ℝ) := by
        have h1 : Δ ≤ 24 * T_U.card + 23 := by omega
        have h1R : (Δ : ℝ) ≤ 24 * (T_U.card : ℝ) + 23 := by exact_mod_cast h1
        linarith
      have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      linarith
    exact hTU_R.trans hsum
  have hTab_pos : 0 < Tab.card := by
    have hT_pos : 0 < T.card := by rw [hspec.1]; omega
    obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hT_pos
    exact Finset.card_pos.mpr ⟨t0.2.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht0)⟩
  let s : ℝ := (Δ : ℝ) / 24000
  have hs0 : 0 ≤ s := by positivity
  let σ2 : ℝ := 4 * (Tab.card : ℝ)
  have hσ2 : 0 < σ2 := by dsimp only [σ2]; positivity
  have hvar : ∑ _z ∈ L₂.toFinset, (2 : ℝ) ^ 2 ≤ σ2 := by
    have hlen : L₂.toFinset.card = Tab.card := by simp [L₂]
    rw [Finset.sum_const, nsmul_eq_mul, hlen]
    dsimp only [σ2]; linarith
  have hstep_mc : ∀ _z ∈ L₂, (s / (4 * σ2)) * 2 ≤ 1 / 2 := fun _ _ => by
    have hTab_geR : (Δ : ℝ) / 24 ≤ Tab.card := by
      have hT_inj : (T.image (·.2.1)).card = T.card := by
        refine Finset.card_image_of_injOn fun t₁ ht1 t₂ ht2 heq => ?_
        by_contra hne
        exact Finset.disjoint_left.mp (hspec.2.2 t₁ ht1 t₂ ht2 hne)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (by rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hle : T.card ≤ Tab.card := by
        rw [← hT_inj]; exact Finset.card_le_card Finset.subset_union_left
      have h1 : Δ ≤ 24 * Tab.card := by rw [hspec.1] at hle; omega
      have h1R : (Δ : ℝ) ≤ 24 * (Tab.card : ℝ) := by exact_mod_cast h1
      linarith
    have hΔpos : (0 : ℝ) < Δ := by positivity
    dsimp only [s, σ2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hmc := mcdiarmid_lower q hq L₂ hnd₂ F (fun _ => 2) (fun _ _ => by norm_num) hlip
    hs0 hσ2 hvar hstep_mc ψ₁
  have hdom : avgL q L₂ (fun ψ => if (T_U.filter fun t => Good₂ t ψ).card < Δ / 24000
      then (1 : ℝ) else 0) ψ₁ ≤
      avgL q L₂ (fun ψ => if F ψ ≤ avgL q L₂ F ψ₁ - s then (1 : ℝ) else 0) ψ₁ := by
    refine avgL_le_avgL q hq L₂ (fun ψ => ?_) ψ₁
    by_cases hb : (T_U.filter fun t => Good₂ t ψ).card < Δ / 24000
    · have h24 : 24000 * (T_U.filter fun t => Good₂ t ψ).card ≤ Δ := by omega
      have h24R : (24000 : ℝ) * ((T_U.filter fun t => Good₂ t ψ).card : ℝ) ≤ Δ := by
        exact_mod_cast h24
      have hF_le : F ψ ≤ avgL q L₂ F ψ₁ - s := by dsimp only [F, s] at *; linarith
      split_ifs; exact le_rfl
    · split_ifs <;> norm_num
  have hexp_le : Real.exp (-s ^ 2 / (8 * σ2)) ≤ Real.exp (-(Δ : ℝ) / 5000000000) := by
    refine Real.exp_le_exp.mpr ?_
    have hTab_leR : (Tab.card : ℝ) ≤ Δ / 5 := by
      have h5 : 5 * Tab.card ≤ Δ := by omega
      have h5R : (5 : ℝ) * (Tab.card : ℝ) ≤ Δ := by exact_mod_cast h5
      linarith
    have hΔpos : (0 : ℝ) < Δ := by positivity
    dsimp only [s, σ2]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact hdom.trans (hmc.trans hexp_le)

lemma prob_domClique_stage3 {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ)
    (ψ₂ : V → Fin (Δ - 1)) (hgood2 : ¬ domBad2 M C ψ₂) :
    let q := Δ - 1
    let L₃ := (domBall2 M C \ (C ∪ domTab M C)).toList
    avgL q L₃ (fun ψ : V → Fin q => if domBadEvent M C ψ then (1 : ℝ) else 0) ψ₂ ≤
      Real.exp (-(Δ : ℝ) / 5000000000) := by
  intro q L₃
  have hq : 0 < q := by have := M.hΔ; omega
  have hΔ := M.hΔ
  have hspec := domCliqueT_spec M hC
  have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
  have hC_cl : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC_big).2.1
  have hC_ge : (4 * Δ) / 5 + 1 ≤ C.card := (Finset.mem_filter.mp hC_big).2.2.1
  have hC_le : C.card ≤ Δ - 1 := by
    by_contra hgt
    obtain ⟨KΔ, hKΔs, hKΔc⟩ := Finset.exists_subset_card_eq (by omega : Δ ≤ C.card)
    exact M.hfree KΔ ((SimpleGraph.isNClique_iff G).mpr
      ⟨fun a ha b hb hab => hC_cl (hKΔs ha) (hKΔs hb) hab, hKΔc⟩)
  let T := domCliqueT M C
  let Tab := domTab M C
  have hnd₃ : L₃.Nodup := Finset.nodup_toList (domBall2 M C \ (C ∪ Tab))
  let R := T.filter fun t => t.1 ∈ domUset M C ψ₂ ∧ domGood2 G C Tab t ψ₂
  have hR_ge : Δ / 24000 ≤ R.card := by
    dsimp only [domBad2] at hgood2
    exact Nat.le_of_not_lt hgood2
  have h_y_ex : ∀ t : V × V × V, ∃ p : V × V,
      t ∈ R → p.1 ∈ domSingles C ψ₂ \ G.neighborFinset t.2.1 ∧
        p.2 ∈ domSingles C ψ₂ \ G.neighborFinset t.2.2 ∧
        p.1 ≠ p.2 ∧ ψ₂ t.2.1 = ψ₂ p.1 ∧ ψ₂ t.2.2 = ψ₂ p.2 ∧
        (∀ w ∈ Tab, w ≠ t.2.1 → ψ₂ w ≠ ψ₂ p.1) ∧
        (∀ w ∈ Tab, w ≠ t.2.2 → ψ₂ w ≠ ψ₂ p.2) := fun t => by
    by_cases htR : t ∈ R
    · rcases (Finset.mem_filter.mp htR).2.2 with ⟨y₁, hy1, y₂, hy2, h12, e1, e2, a1, a2⟩
      exact ⟨(y₁, y₂), fun _ => ⟨hy1, hy2, h12, e1, e2, a1, a2⟩⟩
    · exact ⟨(t.1, t.1), fun h => absurd h htR⟩
  let y₁Of : V × V × V → V := fun t => (Classical.choose (h_y_ex t)).1
  let y₂Of : V × V × V → V := fun t => (Classical.choose (h_y_ex t)).2
  let c₁Of : V × V × V → Fin q := fun t => ψ₂ (y₁Of t)
  let c₂Of : V × V × V → Fin q := fun t => ψ₂ (y₂Of t)
  have hy_spec : ∀ t ∈ R,
      y₁Of t ∈ domSingles C ψ₂ \ G.neighborFinset t.2.1 ∧
      y₂Of t ∈ domSingles C ψ₂ \ G.neighborFinset t.2.2 ∧
      y₁Of t ≠ y₂Of t ∧ ψ₂ t.2.1 = c₁Of t ∧ ψ₂ t.2.2 = c₂Of t ∧
      (∀ w ∈ Tab, w ≠ t.2.1 → ψ₂ w ≠ c₁Of t) ∧
      (∀ w ∈ Tab, w ≠ t.2.2 → ψ₂ w ≠ c₂Of t) := fun t ht =>
    Classical.choose_spec (h_y_ex t) ht
  have hc12 : ∀ t ∈ R, c₁Of t ≠ c₂Of t := fun t ht => fun heq =>
    (hy_spec t ht).2.2.1 (domSingles_injOn C ψ₂
      (Finset.mem_sdiff.mp (hy_spec t ht).1).1
      (Finset.mem_sdiff.mp (hy_spec t ht).2.1).1 heq)
  let killSet : V × V × V → Finset V := fun t =>
    L₃.toFinset ∩ (G.neighborFinset t.2.1 ∪ G.neighborFinset t.2.2 ∪
      G.neighborFinset (y₁Of t) ∪ G.neighborFinset (y₂Of t))
  let kills : V → V × V × V → Finset (Fin q) := fun u t =>
    if u ∈ killSet t then {c₁Of t, c₂Of t} else ∅
  have hdisj_k : ∀ u ∈ L₃, ∀ t₁ ∈ R, ∀ t₂ ∈ R, t₁ ≠ t₂ →
      Disjoint (kills u t₁) (kills u t₂) := fun u _ t₁ ht1 t₂ ht2 h12 => by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    dsimp only [kills] at hx1 hx2
    split_ifs at hx1 with hk1
    · split_ifs at hx2 with hk2
      · have hs1 := hy_spec t₁ ht1
        have hs2 := hy_spec t₂ ht2
        have ht21_Tab : t₂.2.1 ∈ Tab := Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht2).1)
        have ht22_Tab : t₂.2.2 ∈ Tab := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht2).1)
        have hdisj := hspec.2.2 t₁ (Finset.mem_filter.mp ht1).1 t₂ (Finset.mem_filter.mp ht2).1 h12
        have htd := triple_disj_ne hdisj
        have ha1 := hs1.2.2.2.2.2.1 t₂.2.1 ht21_Tab htd.2.1.symm
        have hb1 := hs1.2.2.2.2.2.1 t₂.2.2 ht22_Tab htd.2.2.1.symm
        have ha2 := hs1.2.2.2.2.2.2 t₂.2.1 ht21_Tab htd.2.2.2.1.symm
        have hb2 := hs1.2.2.2.2.2.2 t₂.2.2 ht22_Tab htd.2.2.2.2.symm
        rw [hs2.2.2.2.1] at ha1 ha2
        rw [hs2.2.2.2.2.1] at hb1 hb2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact ha1 h.symm
        · exact hb1 h.symm
        · exact ha2 h.symm
        · exact hb2 h.symm
      · simp at hx2
    · simp at hx1
  have hprod_ge : ∀ t ∈ R,
      (1 / 700 : ℝ) ≤ ∏ u ∈ L₃.toFinset, (1 - ((kills u t).card : ℝ) / q) := fun t ht => by
    have hs := hy_spec t ht
    have hkill_le : (killSet t).card ≤ 3 * Δ := by
      have hsub : killSet t ⊆ G.neighborFinset t.2.1 ∪ G.neighborFinset t.2.2 ∪
          (L₃.toFinset ∩ G.neighborFinset (y₁Of t)) ∪
          (L₃.toFinset ∩ G.neighborFinset (y₂Of t)) := fun u hu => by
        rcases Finset.mem_inter.mp hu with ⟨huL, huN⟩
        rcases Finset.mem_union.mp huN with h1 | h2
        · rcases Finset.mem_union.mp h1 with h11 | h12
          · rcases Finset.mem_union.mp h11 with ha | hb
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huL, h12⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huL, h2⟩)
      have ha_le : (G.neighborFinset t.2.1).card ≤ Δ := by
        rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree _).trans M.hmax
      have hb_le : (G.neighborFinset t.2.2).card ≤ Δ := by
        rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree _).trans M.hmax
      have hy_sdiff_le : ∀ y ∈ C, (L₃.toFinset ∩ G.neighborFinset y).card ≤ Δ - (4 * Δ) / 5 :=
        fun y hyC => by
          have hsub_s : L₃.toFinset ∩ G.neighborFinset y ⊆ G.neighborFinset y \ C := fun u hu => by
            rcases Finset.mem_inter.mp hu with ⟨huL, huN⟩
            have hu_nC : u ∉ C := by
              simp only [L₃, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff,
                Finset.mem_union] at huL
              exact fun h => huL.2 (Or.inl h)
            exact Finset.mem_sdiff.mpr ⟨huN, hu_nC⟩
          have hsub_c : C.erase y ⊆ G.neighborFinset y ∩ C := fun w hw => by
            have hne := (Finset.mem_erase.mp hw).1
            have hwC := (Finset.mem_erase.mp hw).2
            exact Finset.mem_inter.mpr
              ⟨(mem_neighborFinset_iff G).mpr (hC_cl hyC hwC hne.symm), hwC⟩
          have hc1 : C.card - 1 ≤ (G.neighborFinset y ∩ C).card := by
            simpa [Finset.card_erase_of_mem hyC] using Finset.card_le_card hsub_c
          have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset y) C
          have hdeg : (G.neighborFinset y).card ≤ Δ := by
            rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree _).trans M.hmax
          exact (Finset.card_le_card hsub_s).trans (by omega)
      have hy1C : y₁Of t ∈ C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs.1).1).1
      have hy2C : y₂Of t ∈ C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs.2.1).1).1
      have hy1_le := hy_sdiff_le (y₁Of t) hy1C
      have hy2_le := hy_sdiff_le (y₂Of t) hy2C
      have hu1 := Finset.card_union_le (G.neighborFinset t.2.1 ∪ G.neighborFinset t.2.2 ∪
        (L₃.toFinset ∩ G.neighborFinset (y₁Of t))) (L₃.toFinset ∩ G.neighborFinset (y₂Of t))
      have hu2 := Finset.card_union_le (G.neighborFinset t.2.1 ∪ G.neighborFinset t.2.2)
        (L₃.toFinset ∩ G.neighborFinset (y₁Of t))
      have hu3 := Finset.card_union_le (G.neighborFinset t.2.1) (G.neighborFinset t.2.2)
      exact (Finset.card_le_card hsub).trans (by omega)
    let U := L₃.toFinset.filter fun u => u ∈ killSet t
    have hU_le : U.card ≤ 3 * Δ :=
      (Finset.card_le_card fun u hu => (Finset.mem_filter.mp hu).2).trans hkill_le
    have hprod_U : (∏ u ∈ L₃.toFinset, (1 - ((kills u t).card : ℝ) / q)) =
        ∏ u ∈ U, (1 - ((kills u t).card : ℝ) / q) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun u huL huU => ?_
      have hnk : u ∉ killSet t := fun h => huU (Finset.mem_filter.mpr ⟨huL, h⟩)
      have hemp : kills u t = ∅ := by simp only [kills, hnk, ↓reduceIte]
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero]
    have hqposR : (0 : ℝ) < q := by positivity
    have hb0 : 0 ≤ 1 - (2 : ℝ) / q := by
      have : (2 : ℝ) / q ≤ 1 := (div_le_one hqposR).mpr (by exact_mod_cast (by omega : 2 ≤ q))
      linarith
    have hb1 : 1 - (2 : ℝ) / q ≤ 1 := by linarith [show (0 : ℝ) ≤ 2 / q by positivity]
    have hfac_ge : ∀ u ∈ U, 1 - (2 : ℝ) / q ≤ 1 - ((kills u t).card : ℝ) / q := fun u _ => by
      have hcle : (kills u t).card ≤ 2 := by
        dsimp only [kills]; split_ifs
        · exact (Finset.card_insert_le _ _).trans (by simp)
        · simp
      have hcleR : ((kills u t).card : ℝ) ≤ 2 := by exact_mod_cast hcle
      nlinarith [div_le_div_of_nonneg_right hcleR hqposR.le]
    have hU_ge : (1 - (2 : ℝ) / q) ^ U.card ≤ ∏ u ∈ U, (1 - ((kills u t).card : ℝ) / q) := by
      suffices h : ∀ S' : Finset V, (∀ u ∈ S', 1 - (2 : ℝ) / q ≤ 1 - ((kills u t).card : ℝ) / q) →
          (1 - (2 : ℝ) / q) ^ S'.card ≤ ∏ u ∈ S', (1 - ((kills u t).card : ℝ) / q) from
        h U hfac_ge
      intro S' hS'
      induction S' using Finset.induction_on with
      | empty => simp
      | @insert u s hu ih =>
        rw [Finset.card_insert_of_notMem hu, pow_succ', Finset.prod_insert hu]
        have h1 := hS' u (Finset.mem_insert_self u s)
        have h2 := ih (fun x hx => hS' x (Finset.mem_insert_of_mem hx))
        exact mul_le_mul h1 h2 (pow_nonneg hb0 _) (hb0.trans h1)
    have h3Δ := one_sub_pow_two_three_Δ_ge hΔ (rfl : q = Δ - 1)
    rw [hprod_U]
    exact h3Δ.trans ((pow_le_pow_of_le_one hb0 hb1 hU_le).trans hU_ge)
  let μ : ℝ := (Δ : ℝ) / 20000000
  have hμ : μ ≤ ∑ t ∈ R, ∏ u ∈ L₃.toFinset, (1 - ((kills u t).card : ℝ) / q) := by
    have h1 : (R.card : ℝ) * (1 / 700 : ℝ) ≤
        ∑ t ∈ R, ∏ u ∈ L₃.toFinset, (1 - ((kills u t).card : ℝ) / q) := by
      have hs := Finset.sum_le_sum fun t ht => hprod_ge t ht
      simpa [Finset.sum_const, nsmul_eq_mul] using hs
    have h2 : μ ≤ (R.card : ℝ) * (1 / 700 : ℝ) := by
      have h24 : Δ ≤ 24000 * R.card + 23999 := by omega
      have h24R : (Δ : ℝ) ≤ 24000 * (R.card : ℝ) + 23999 := by exact_mod_cast h24
      have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      dsimp only [μ]; linarith
    exact h2.trans h1
  have hoh := onehot_chernoff q hq L₃ hnd₃ R kills hdisj_k hμ ψ₂
  have hdom : avgL q L₃ (fun ψ => if domBadEvent M C ψ then (1 : ℝ) else 0) ψ₂ ≤
      avgL q L₃ (fun ψ => if ∑ t ∈ R, surv kills L₃ t ψ < 2 then (1 : ℝ) else 0) ψ₂ := by
    have hcongr : avgL q L₃ (fun ψ => if domBadEvent M C ψ then (1 : ℝ) else 0) ψ₂ =
        avgL q L₃ (fun ψ => if (∀ w ∈ C ∪ Tab, ψ w = ψ₂ w) ∧ domBadEvent M C ψ
          then (1 : ℝ) else 0) ψ₂ := by
      refine avgL_congr_on q L₃ ψ₂ fun ψ hψ => ?_
      have hag : ∀ w ∈ C ∪ Tab, ψ w = ψ₂ w := fun w hw => hψ w (by
        simp only [L₃, Finset.mem_toList, Finset.mem_sdiff]; exact fun h => h.2 hw)
      by_cases hb : domBadEvent M C ψ
      · have ha : (∀ w ∈ C ∪ Tab, ψ w = ψ₂ w) ∧ domBadEvent M C ψ := ⟨hag, hb⟩
        split_ifs; rfl
      · have nha : ¬ ((∀ w ∈ C ∪ Tab, ψ w = ψ₂ w) ∧ domBadEvent M C ψ) := fun h => hb h.2
        split_ifs; rfl
    rw [hcongr]
    refine avgL_le_avgL q hq L₃ (fun ψ => ?_) ψ₂
    by_cases hcond : (∀ w ∈ C ∪ Tab, ψ w = ψ₂ w) ∧ domBadEvent M C ψ
    · have hlt2 : ∑ t ∈ R, surv kills L₃ t ψ < 2 := by
        by_contra hge2
        push Not at hge2
        have hsurv01 : ∀ t, surv kills L₃ t ψ = 0 ∨ surv kills L₃ t ψ = 1 := fun t => by
          dsimp only [surv]
          induction L₃.toFinset using Finset.induction_on with
          | empty => simp
          | @insert u s hu ih =>
            rw [Finset.prod_insert hu]
            by_cases hu_k : ψ u ∈ kills u t
            · simp [hu_k]
            · simp only [hu_k, ↓reduceIte, one_mul]; exact ih
        let S_surv := R.filter fun t => surv kills L₃ t ψ = 1
        have hsum_eq : ∑ t ∈ R, surv kills L₃ t ψ = (S_surv.card : ℝ) := by
          dsimp only [S_surv]
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rcases hsurv01 t with h0 | h1
          · simp [h0]
          · simp [h1]
        have hcard2 : 1 < S_surv.card := by
          have : (2 : ℝ) ≤ (S_surv.card : ℝ) := hsum_eq ▸ hge2
          have : 2 ≤ S_surv.card := by exact_mod_cast this
          omega
        obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp hcard2
        have hgood_t : ∀ t ∈ S_surv, domGoodTriple G C t ψ := fun t ht => by
          have htR := (Finset.mem_filter.mp ht).1
          have htT := (Finset.mem_filter.mp htR).1
          have hsurv1 := (Finset.mem_filter.mp ht).2
          have hs := hy_spec t htR
          have hts := hspec.2.1 t htT
          have hy1S := (Finset.mem_sdiff.mp hs.1).1
          have hy2S := (Finset.mem_sdiff.mp hs.2.1).1
          have hy1N := (Finset.mem_sdiff.mp hs.1).2
          have hy2N := (Finset.mem_sdiff.mp hs.2.1).2
          have hy1C := (Finset.mem_filter.mp hy1S).1
          have hy2C := (Finset.mem_filter.mp hy2S).1
          have hy1Sing := (Finset.mem_filter.mp hy1S).2
          have hy2Sing := (Finset.mem_filter.mp hy2S).2
          have hall_u : ∀ u ∈ L₃.toFinset, ψ u ∉ kills u t := fun u hu hk => by
            dsimp only [surv] at hsurv1
            have hp0 : (∏ v ∈ L₃.toFinset, if ψ v ∈ kills v t then (0 : ℝ) else 1) = 0 :=
              Finset.prod_eq_zero hu (by simp [hk])
            linarith
          have hunc_t1 : unconflict G ψ t.1 = none := by
            rw [unconflict_eq_none_iff]
            have htU := (Finset.mem_filter.mp htR).2.1
            rcases (Finset.mem_filter.mp htU).2 with ⟨w, hwC, hwt, heq⟩
            refine ⟨w, (mem_neighborFinset_iff G).mpr (hC_cl hts.1 hwC hwt.symm), ?_⟩
            rw [hcond.1 w (Finset.mem_union_left _ hwC),
              hcond.1 t.1 (Finset.mem_union_left _ hts.1), heq]
          have hA_sub : ∀ x, x ∈ C ∪ Tab → ∀ z ∈ G.neighborFinset x,
              z ∈ C ∪ Tab ∨ z ∈ L₃.toFinset := fun x hx z hz => by
            by_cases hzCT : z ∈ C ∪ Tab
            · exact Or.inl hzCT
            · refine Or.inr ?_
              simp only [L₃, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff]
              refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, ?_, hz⟩), hzCT⟩
              rcases Finset.mem_union.mp hx with hC' | hTab'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hC')
              · rcases Finset.mem_union.mp hTab' with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
                · exact Finset.mem_union_right _ h2
          have haTab : t.2.1 ∈ Tab := Finset.mem_union_left _ (Finset.mem_image_of_mem _ htT)
          have hbTab : t.2.2 ∈ Tab := Finset.mem_union_right _ (Finset.mem_image_of_mem _ htT)
          have hunc_a : unconflict G ψ t.2.1 = some (c₁Of t) := by
            rw [unconflict_eq_some_iff]
            refine ⟨(hcond.1 _ (Finset.mem_union_right _ haTab) |>.trans hs.2.2.2.1).symm,
              fun z hz => ?_⟩
            have hcol : ψ t.2.1 = c₁Of t :=
              hcond.1 _ (Finset.mem_union_right _ haTab) |>.trans hs.2.2.2.1
            rw [hcol]
            rcases hA_sub t.2.1 (Finset.mem_union_right _ haTab) z hz with hCT | hzL3
            · rcases Finset.mem_union.mp hCT with hzC | hzTab
              · have hne : z ≠ y₁Of t := fun heq => hy1N (heq ▸ hz)
                rw [hcond.1 z (Finset.mem_union_left _ hzC)]
                exact hy1Sing z hzC hne
              · have hne : z ≠ t.2.1 := fun heq =>
                  G.loopless.irrefl _ (heq ▸ (mem_neighborFinset_iff G).mp hz)
                rw [hcond.1 z (Finset.mem_union_right _ hzTab)]
                exact hs.2.2.2.2.2.1 z hzTab hne
            · have hk_sub : {c₁Of t, c₂Of t} = kills z t := by
                have hcnd : z ∈ killSet t := Finset.mem_inter.mpr ⟨hzL3,
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))⟩
                simp [kills, hcnd]
              have hne := hall_u z hzL3
              rw [← hk_sub] at hne
              exact fun heq => hne (by simp [heq])
          have hunc_b : unconflict G ψ t.2.2 = some (c₂Of t) := by
            rw [unconflict_eq_some_iff]
            refine ⟨(hcond.1 _ (Finset.mem_union_right _ hbTab) |>.trans hs.2.2.2.2.1).symm,
              fun z hz => ?_⟩
            have hcol : ψ t.2.2 = c₂Of t :=
              hcond.1 _ (Finset.mem_union_right _ hbTab) |>.trans hs.2.2.2.2.1
            rw [hcol]
            rcases hA_sub t.2.2 (Finset.mem_union_right _ hbTab) z hz with hCT | hzL3
            · rcases Finset.mem_union.mp hCT with hzC | hzTab
              · have hne : z ≠ y₂Of t := fun heq => hy2N (heq ▸ hz)
                rw [hcond.1 z (Finset.mem_union_left _ hzC)]
                exact hy2Sing z hzC hne
              · have hne : z ≠ t.2.2 := fun heq =>
                  G.loopless.irrefl _ (heq ▸ (mem_neighborFinset_iff G).mp hz)
                rw [hcond.1 z (Finset.mem_union_right _ hzTab)]
                exact hs.2.2.2.2.2.2 z hzTab hne
            · have hk_sub : {c₁Of t, c₂Of t} = kills z t := by
                have hcnd : z ∈ killSet t := Finset.mem_inter.mpr ⟨hzL3,
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))⟩
                simp [kills, hcnd]
              have hne := hall_u z hzL3
              rw [← hk_sub] at hne
              exact fun heq => hne (by simp [heq])
          have hunc_y1 : unconflict G ψ (y₁Of t) = some (c₁Of t) := by
            rw [unconflict_eq_some_iff]
            refine ⟨(hcond.1 _ (Finset.mem_union_left _ hy1C)).symm, fun z hz => ?_⟩
            have hcol : ψ (y₁Of t) = c₁Of t := hcond.1 _ (Finset.mem_union_left _ hy1C)
            rw [hcol]
            rcases hA_sub (y₁Of t) (Finset.mem_union_left _ hy1C) z hz with hCT | hzL3
            · rcases Finset.mem_union.mp hCT with hzC | hzTab
              · have hne : z ≠ y₁Of t := fun heq =>
                  G.loopless.irrefl _ (heq ▸ (mem_neighborFinset_iff G).mp hz)
                rw [hcond.1 z (Finset.mem_union_left _ hzC)]
                exact hy1Sing z hzC hne
              · have hne : z ≠ t.2.1 := fun heq => hy1N (by
                  rw [← heq]
                  exact (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hz).symm)
                rw [hcond.1 z (Finset.mem_union_right _ hzTab)]
                exact hs.2.2.2.2.2.1 z hzTab hne
            · have hk_sub : {c₁Of t, c₂Of t} = kills z t := by
                have hcnd : z ∈ killSet t := Finset.mem_inter.mpr ⟨hzL3,
                  Finset.mem_union_left _ (Finset.mem_union_right _ hz)⟩
                simp [kills, hcnd]
              have hne := hall_u z hzL3
              rw [← hk_sub] at hne
              exact fun heq => hne (by simp [heq])
          have hunc_y2 : unconflict G ψ (y₂Of t) = some (c₂Of t) := by
            rw [unconflict_eq_some_iff]
            refine ⟨(hcond.1 _ (Finset.mem_union_left _ hy2C)).symm, fun z hz => ?_⟩
            have hcol : ψ (y₂Of t) = c₂Of t := hcond.1 _ (Finset.mem_union_left _ hy2C)
            rw [hcol]
            rcases hA_sub (y₂Of t) (Finset.mem_union_left _ hy2C) z hz with hCT | hzL3
            · rcases Finset.mem_union.mp hCT with hzC | hzTab
              · have hne : z ≠ y₂Of t := fun heq =>
                  G.loopless.irrefl _ (heq ▸ (mem_neighborFinset_iff G).mp hz)
                rw [hcond.1 z (Finset.mem_union_left _ hzC)]
                exact hy2Sing z hzC hne
              · have hne : z ≠ t.2.2 := fun heq => hy2N (by
                  rw [← heq]
                  exact (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hz).symm)
                rw [hcond.1 z (Finset.mem_union_right _ hzTab)]
                exact hs.2.2.2.2.2.2 z hzTab hne
            · have hk_sub : {c₁Of t, c₂Of t} = kills z t := by
                have hcnd : z ∈ killSet t := Finset.mem_inter.mpr ⟨hzL3,
                  Finset.mem_union_right _ hz⟩
                simp [kills, hcnd]
              have hne := hall_u z hzL3
              rw [← hk_sub] at hne
              exact fun heq => hne (by simp [heq])
          have hna1 : ¬ G.Adj t.2.1 (y₁Of t) := fun hadj =>
            hy1N ((mem_neighborFinset_iff G).mpr hadj)
          have hna2 : ¬ G.Adj t.2.2 (y₂Of t) := fun hadj =>
            hy2N ((mem_neighborFinset_iff G).mpr hadj)
          have hne_ay1 : t.2.1 ≠ y₁Of t := fun h => hts.2.1 (h ▸ hy1C)
          have hne_by2 : t.2.2 ≠ y₂Of t := fun h => hts.2.2.1 (h ▸ hy2C)
          exact ⟨hts.1, hunc_t1, y₁Of t, hy1C, hna1, hne_ay1, y₂Of t, hy2C, hna2, hne_by2,
            hs.2.2.1, c₁Of t, c₂Of t, hc12 t htR, hunc_a, hunc_y1, hunc_b, hunc_y2⟩
        exact hcond.2 ⟨t₁, (Finset.mem_filter.mp (Finset.mem_filter.mp ht1).1).1,
          t₂, (Finset.mem_filter.mp (Finset.mem_filter.mp ht2).1).1,
          ht12, hgood_t t₁ ht1, hgood_t t₂ ht2⟩
      split_ifs; exact le_rfl
    · split_ifs <;> norm_num
  have hexp_le : Real.exp (1 / 2 - μ / 3) ≤ Real.exp (-(Δ : ℝ) / 5000000000) := by
    refine Real.exp_le_exp.mpr ?_
    have hΔR : (10 ^ 14 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    dsimp only [μ]; linarith
  exact hdom.trans (hoh.trans hexp_le)

lemma prob_domClique_bad {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {C : Finset V} (hC : C ∈ domCliques G Δ) :
    let q := Δ - 1
    let hq : 0 < q := by have := M.hΔ; omega
    avgL q Finset.univ.toList
      (fun ψ : V → Fin q => if domBadEvent M C ψ then (1 : ℝ) else 0)
      (fun _ => ⟨0, hq⟩) ≤ 4 * Real.exp (-(Δ : ℝ) / 5000000000) := by
  intro q hq
  have hspec := domCliqueT_spec M hC
  let Tab := domTab M C
  let L₁ := C.toList
  let L₂ := Tab.toList
  let L₃ := (domBall2 M C \ (C ∪ Tab)).toList
  let L₁₂ := L₁ ++ L₂
  let B := domBall2 M C
  let φ₀ : V → Fin q := fun _ => ⟨0, hq⟩
  have hnd₁ : L₁.Nodup := Finset.nodup_toList C
  have hnd₂ : L₂.Nodup := Finset.nodup_toList Tab
  have hnd₃ : L₃.Nodup := Finset.nodup_toList (B \ (C ∪ Tab))
  have hdisj_CT : Disjoint C Tab := by
    rw [Finset.disjoint_left]
    intro x hxC hxTab
    rcases Finset.mem_union.mp hxTab with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact (hspec.2.1 t ht).2.1 hxC
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact (hspec.2.1 t ht).2.2.1 hxC
  have hdisj12 : Disjoint L₁.toFinset L₂.toFinset := by
    simpa [L₁, L₂] using hdisj_CT
  have hnd₁₂ : L₁₂.Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb heq =>
    Finset.disjoint_left.mp hdisj12 (List.mem_toFinset.mpr ha)
      (List.mem_toFinset.mpr (heq ▸ hb))⟩
  have hdisj123 : Disjoint L₁₂.toFinset L₃.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx12 hx3
    simp only [L₁₂, L₁, L₂, L₃, List.mem_toFinset, List.mem_append, Finset.mem_toList,
      Finset.mem_sdiff, Finset.mem_union] at hx12 hx3
    exact hx3.2 hx12
  have hCT_sub_B : C ∪ Tab ⊆ B := fun x hx => by
    refine Finset.mem_union_left _ ?_
    rcases Finset.mem_union.mp hx with hxC | hxTab
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
    · rcases Finset.mem_union.mp hxTab with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      · exact Finset.mem_union_right _ h2
  have hperm_B : B.toList.Perm (L₁₂ ++ L₃) := by
    have hnd_all : (L₁₂ ++ L₃).Nodup := List.nodup_append.mpr ⟨hnd₁₂, hnd₃, fun a ha b hb heq =>
      Finset.disjoint_left.mp hdisj123 (List.mem_toFinset.mpr ha)
        (List.mem_toFinset.mpr (heq ▸ hb))⟩
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList B) hnd_all).mpr fun x => ?_
    simp only [Finset.mem_toList, List.mem_append, L₁₂, L₁, L₂, L₃, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · intro hxB; by_cases hxCT : x ∈ C ∨ x ∈ Tab; exact Or.inl hxCT; exact Or.inr ⟨hxB, hxCT⟩
    · rintro (hxCT | ⟨hxB, _⟩); exact hCT_sub_B (Finset.mem_union.mpr hxCT); exact hxB
  have hB_red : avgL q Finset.univ.toList
      (fun ψ => if domBadEvent M C ψ then (1 : ℝ) else 0) φ₀ =
      avgL q (L₁₂ ++ L₃) (fun ψ => if domBadEvent M C ψ then (1 : ℝ) else 0) φ₀ := by
    rw [← avgL_perm q hperm_B]
    refine avgL_eq_sublist q hq _ B.toList (Finset.nodup_toList _) (Finset.nodup_toList _)
      (by simp) _ (fun v hv ψ c => ?_) φ₀
    have hvB : v ∉ B := by simpa using hv
    simp [domBadEvent_supp M hC hvB ψ c]
  rw [hB_red]
  let Bad₁₂ : (V → Fin q) → Prop := fun ψ => domBad1 M C ψ ∨ domBad2 M C ψ
  have hB1_only : ∀ u ∉ L₁.toFinset, ∀ ψ c,
      domBad1 M C (Function.update ψ u c) ↔ domBad1 M C ψ := fun u hu ψ c => by
    have huC : u ∉ C := by simpa [L₁] using hu
    have hag : ∀ w ∈ C, Function.update ψ u c w = ψ w := fun w hw => by
      have hwu : w ≠ u := fun h => huC (h ▸ hw)
      exact Function.update_of_ne hwu c ψ
    simp only [domBad1, domUset_eq_of_agree M hC hag, domSingles_eq_of_agree hag]
  have hB12_only : ∀ u ∉ L₁.toFinset ∪ L₂.toFinset, ∀ ψ c,
      Bad₁₂ (Function.update ψ u c) ↔ Bad₁₂ ψ := fun u hu ψ c => by
    have huC : u ∉ C := fun h => hu (Finset.mem_union_left _ (by simpa [L₁] using h))
    have huTab : u ∉ Tab := fun h => hu (Finset.mem_union_right _ (by simpa [L₂] using h))
    have hag : ∀ w ∈ C ∪ Tab, Function.update ψ u c w = ψ w := fun w hw => by
      have hwu : w ≠ u := fun h => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact huC (h ▸ h1)
        · exact huTab (h ▸ h2)
      exact Function.update_of_ne hwu c ψ
    have hC_ag : ∀ w ∈ C, Function.update ψ u c w = ψ w := fun w hw =>
      hag w (Finset.mem_union_left _ hw)
    have h1 := hB1_only u (by simpa [L₁] using huC) ψ c
    have h2 : domBad2 M C (Function.update ψ u c) ↔ domBad2 M C ψ := by
      simp only [domBad2, domUset_eq_of_agree M hC hC_ag]
      have hf : ((domCliqueT M C).filter fun t =>
          t.1 ∈ domUset M C ψ ∧ domGood2 G C Tab t (Function.update ψ u c)) =
          ((domCliqueT M C).filter fun t =>
            t.1 ∈ domUset M C ψ ∧ domGood2 G C Tab t ψ) := by
        ext t
        simp only [Finset.mem_filter]
        refine and_congr_right fun ht => and_congr_right fun _ => ?_
        exact domGood2_of_agree M ht hag
      rw [hf]
    simp only [Bad₁₂, h1, h2]
  have hp1_le : avgL q L₁ (fun ψ => if domBad1 M C ψ then (1 : ℝ) else 0) φ₀ ≤
      2 * Real.exp (-(Δ : ℝ) / 5000000000) := by
    refine (prob_domClique_stage1 M hC).trans ?_
    have hexp : Real.exp (-(Δ : ℝ) / 10000000) ≤ Real.exp (-(Δ : ℝ) / 5000000000) := by
      refine Real.exp_le_exp.mpr ?_
      have hΔpos : (0 : ℝ) ≤ Δ := by positivity
      linarith
    linarith
  have h12_bound : avgL q L₁₂ (fun ψ => if Bad₁₂ ψ then (1 : ℝ) else 0) φ₀ ≤
      3 * Real.exp (-(Δ : ℝ) / 5000000000) := by
    have hc1 := avgL_cond_le q hq L₁₂ L₁ L₂ hnd₁₂ hnd₁ hnd₂ hdisj12
      (fun x hx => by simp only [L₁₂, List.toFinset_append, Finset.mem_union]; exact Or.inl hx)
      (fun x hx => by simp only [L₁₂, List.toFinset_append, Finset.mem_union]; exact Or.inr hx)
      Bad₁₂ (domBad1 M C) (domBad2 M C)
      (fun ψ h => by
        by_cases hb1 : domBad1 M C ψ
        · exact Or.inl hb1
        · exact Or.inr ⟨hb1, h.resolve_left hb1⟩)
      hB12_only hB1_only φ₀ (Real.exp_pos _).le hp1_le
      (fun ψ₁ hn1 => prob_domClique_stage2 M hC ψ₁ hn1)
    linarith
  have hdom_supp : ∀ u ∉ L₁₂.toFinset ∪ L₃.toFinset, ∀ ψ c,
      domBadEvent M C (Function.update ψ u c) ↔ domBadEvent M C ψ := fun u hu ψ c => by
    have huB : u ∉ B := fun h => by
      have hu' : u ∈ L₁₂.toFinset ∪ L₃.toFinset := by
        have hmem := (List.perm_ext_iff_of_nodup (Finset.nodup_toList B)
          (List.nodup_append.mpr ⟨hnd₁₂, hnd₃, fun a ha b hb heq =>
            Finset.disjoint_left.mp hdisj123 (List.mem_toFinset.mpr ha)
              (List.mem_toFinset.mpr (heq ▸ hb))⟩)).mp hperm_B u
        simpa [Finset.mem_toList] using hmem.mp (Finset.mem_toList.mpr h)
      exact hu hu'
    exact domBadEvent_supp M hC huB ψ c
  have hcomb := avgL_cond_le q hq (L₁₂ ++ L₃) L₁₂ L₃
    (List.nodup_append.mpr ⟨hnd₁₂, hnd₃, fun a ha b hb heq =>
      Finset.disjoint_left.mp hdisj123 (List.mem_toFinset.mpr ha)
        (List.mem_toFinset.mpr (heq ▸ hb))⟩)
    hnd₁₂ hnd₃ hdisj123
    (by intro x hx; simp [hx]) (by intro x hx; simp [hx])
    (domBadEvent M C) Bad₁₂ (domBadEvent M C)
    (fun ψ h => by by_cases hb12 : Bad₁₂ ψ; exact Or.inl hb12; exact Or.inr ⟨hb12, h⟩)
    hdom_supp (fun u hu ψ c => hB12_only u (by simpa [L₁₂] using hu) ψ c)
    φ₀ (Real.exp_pos _).le h12_bound
    (fun ψ₂ hn12 => by
      have hn2 : ¬ domBad2 M C ψ₂ := fun h2 => hn12 (Or.inr h2)
      exact prob_domClique_stage3 M hC ψ₂ hn2)
  linarith

end Section3D

section Section3E

open Classical

lemma unconflict_update_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (w u : V) (huw : u ≠ w) (hun : ¬ G.Adj w u)
    (ψ : V → Fin q) (c : Fin q) :
    unconflict G (Function.update ψ u c) w = unconflict G ψ w := by
  have h1 : (∃ z ∈ G.neighborFinset w, Function.update ψ u c z =
      Function.update ψ u c w) ↔ ∃ z ∈ G.neighborFinset w, ψ z = ψ w := by
    constructor <;> rintro ⟨z, hz, heq⟩
    · have huz : u ≠ z := fun h => hun (h ▸ (mem_neighborFinset_iff G).mp hz)
      rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm] at heq
      exact ⟨z, hz, heq⟩
    · have huz : u ≠ z := fun h => hun (h ▸ (mem_neighborFinset_iff G).mp hz)
      exact ⟨z, hz, by
        rw [Function.update_of_ne huz.symm, Function.update_of_ne huw.symm]; exact heq⟩
  by_cases hcnd : ∃ z ∈ G.neighborFinset w, ψ z = ψ w
  · rw [(unconflict_eq_none_iff G _ w).mpr (h1.mpr hcnd), (unconflict_eq_none_iff G ψ w).mpr hcnd]
  · have hcnd' : ¬ ∃ z ∈ G.neighborFinset w,
        Function.update ψ u c z = Function.update ψ u c w := fun h => hcnd (h1.mp h)
    have hs1 : unconflict G ψ w = some (ψ w) :=
      (unconflict_eq_some_iff G ψ w (ψ w)).mpr ⟨rfl, fun z hz heq => hcnd ⟨z, hz, heq⟩⟩
    have hs2 : unconflict G (Function.update ψ u c) w = some (ψ w) :=
      (unconflict_eq_some_iff G (Function.update ψ u c) w (ψ w)).mpr
        ⟨(Function.update_of_ne huw.symm c ψ).symm, fun z hz heq => hcnd' ⟨z, hz, heq⟩⟩
    rw [hs1, hs2]

def lvertBadEvent {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (ψ : V → Fin (Δ - 1)) : Prop :=
  ¬ (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
    2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₁).card ∧
    2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₂).card)

lemma lvertBadEvent_supp {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v u : V} (hu : u ∉ lvertBall2 G v)
    (ψ : V → Fin (Δ - 1)) (c : Fin (Δ - 1)) :
    lvertBadEvent G v (Function.update ψ u c) ↔ lvertBadEvent G v ψ := by
  have hf : ∀ c₀ : Fin (Δ - 1),
      (G.neighborFinset v).filter (fun w => unconflict G (Function.update ψ u c) w = some c₀) =
      (G.neighborFinset v).filter fun w => unconflict G ψ w = some c₀ := fun c₀ => by
    refine Finset.filter_congr fun w hw => ?_
    have hwB : w ∈ lvertBall2 G v := Finset.mem_union_left _ (Finset.mem_insert_of_mem hw)
    have huw : u ≠ w := fun h => hu (h ▸ hwB)
    have hun : ¬ G.Adj w u := fun h =>
      hu (mem_lvertBall2_of_nbr G hw ((mem_neighborFinset_iff G).mpr h))
    rw [unconflict_update_eq G w u huw hun ψ c]
  simp only [lvertBadEvent, hf]

noncomputable def nearPairs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) : Finset (V × Finset V) :=
  by
    classical
    exact (Finset.univ.product (bigCliques G Δ)).filter fun p =>
      insert p.1 p.2 ∈ nearSets G Δ ∧ p.1 ∉ p.2

lemma nearPairs_spec {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) {u : V} {C : Finset V}
    (hp : (u, C) ∈ nearPairs G Δ) :
    C ∈ bigCliques G Δ ∧ u ∉ C ∧ insert u C ∈ nearSets G Δ ∧
      (4 * Δ) / 5 ≤ (G.neighborFinset u ∩ C).card := by
  rcases Finset.mem_filter.mp hp with ⟨hp', hS, huC⟩
  have hC : C ∈ bigCliques G Δ := (Finset.mem_product.mp hp').2
  refine ⟨hC, huC, hS, ?_⟩
  rcases (partition_blocks_spec M).1 (insert u C) hS with ⟨C₀, hC0_dom, u₀, hu0, heqS, hdeg0⟩
  by_cases hCC : C = C₀
  · subst hCC
    have huu0 : u = u₀ := by
      have hu_in : u ∈ insert u₀ C := by rw [← heqS]; exact Finset.mem_insert_self u C
      exact (Finset.mem_insert.mp hu_in).resolve_right huC
    rwa [huu0]
  · have hC0_big : C₀ ∈ bigCliques G Δ := (Finset.mem_filter.mp hC0_dom).1
    have hC0_cl : G.IsClique (C₀ : Set V) := (Finset.mem_filter.mp hC0_big).2.1
    have hC_ge : (4 * Δ) / 5 + 1 ≤ C.card := (Finset.mem_filter.mp hC).2.2.1
    have hu_mem : u ∈ insert u₀ C₀ := by rw [← heqS]; exact Finset.mem_insert_self u C
    have huu0 : u ≠ u₀ := fun h => by
      have h1 : C = (insert u C).erase u := (Finset.erase_insert huC).symm
      have h2 : C₀ = (insert u₀ C₀).erase u₀ := (Finset.erase_insert hu0).symm
      exact hCC (h1.trans (by rw [heqS, h]; exact h2.symm))
    have huC0 : u ∈ C₀ := (Finset.mem_insert.mp hu_mem).resolve_left huu0
    have hsub : C.erase u₀ ⊆ G.neighborFinset u ∩ C := fun w hw => by
      rcases Finset.mem_erase.mp hw with ⟨hwu0, hwC⟩
      have hwS : w ∈ insert u₀ C₀ := by rw [← heqS]; exact Finset.mem_insert_of_mem hwC
      have hwC0 : w ∈ C₀ := (Finset.mem_insert.mp hwS).resolve_left hwu0
      have hwu : w ≠ u := fun h => huC (h ▸ hwC)
      exact Finset.mem_inter.mpr
        ⟨(mem_neighborFinset_iff G).mpr (hC0_cl huC0 hwC0 hwu.symm), hwC⟩
    have hc_le : C.card - 1 ≤ (C.erase u₀).card := by
      by_cases hu0C : u₀ ∈ C
      · rw [Finset.card_erase_of_mem hu0C]
      · rw [Finset.erase_eq_self.mpr hu0C]; omega
    exact le_trans (by omega) (hc_le.trans (Finset.card_le_card hsub))

def nearBadEvent {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (C : Finset V) (ψ : V → Fin (Δ - 1)) : Prop :=
  (G.neighborFinset u ∩ C).card ≤ ((G.neighborFinset u ∩ C).image ψ).card

lemma nearBadEvent_supp {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} {C : Finset V} (hv : v ∉ G.neighborFinset u ∩ C)
    (ψ : V → Fin (Δ - 1)) (c : Fin (Δ - 1)) :
    nearBadEvent G u C (Function.update ψ v c) ↔ nearBadEvent G u C ψ := by
  have him : (G.neighborFinset u ∩ C).image (Function.update ψ v c) =
      (G.neighborFinset u ∩ C).image ψ :=
    Finset.image_congr fun x hx =>
      Function.update_of_ne (fun h : x = v => hv (h ▸ hx)) c ψ
  simp only [nearBadEvent, him]

lemma near_cond_of_not_bad {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} {C : Finset V} (hC_cl : G.IsClique (C : Set V))
    {ψ : V → Fin (Δ - 1)} (hgood : ¬ nearBadEvent G u C ψ) :
    2 ≤ ((G.neighborFinset u ∩ C).filter fun w => unconflict G ψ w = none).card := by
  let R := G.neighborFinset u ∩ C
  have hlt : (R.image ψ).card < R.card := Nat.lt_of_not_le hgood
  have hni : ¬ Set.InjOn ψ (R : Set V) := fun hinj => by
    have := Finset.card_image_of_injOn hinj
    omega
  rw [Set.InjOn] at hni
  push Not at hni
  rcases hni with ⟨w₁, hw1, w₂, hw2, heq, hne⟩
  have hw1R : w₁ ∈ R := hw1
  have hw2R : w₂ ∈ R := hw2
  have hw1C : w₁ ∈ C := (Finset.mem_inter.mp hw1R).2
  have hw2C : w₂ ∈ C := (Finset.mem_inter.mp hw2R).2
  have h12_adj : G.Adj w₁ w₂ := hC_cl hw1C hw2C hne
  have hunc1 : unconflict G ψ w₁ = none :=
    (unconflict_eq_none_iff G ψ w₁).mpr ⟨w₂, (mem_neighborFinset_iff G).mpr h12_adj, heq.symm⟩
  have hunc2 : unconflict G ψ w₂ = none :=
    (unconflict_eq_none_iff G ψ w₂).mpr ⟨w₁, (mem_neighborFinset_iff G).mpr h12_adj.symm, heq⟩
  have hsub : ({w₁, w₂} : Finset V) ⊆ R.filter fun w => unconflict G ψ w = none := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨hw1R, hunc1⟩
    · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hw2R, hunc2⟩
  have h2 : ({w₁, w₂} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
  exact h2 ▸ Finset.card_le_card hsub

lemma bigCliques_at_vertex_le_two {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinCE Δ V G) (v : V) :
    ((bigCliques G Δ).filter fun C => v ∈ C).card ≤ 2 := by
  by_contra hgt
  obtain ⟨S₃, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq
    (by omega : 3 ≤ ((bigCliques G Δ).filter fun C => v ∈ C).card)
  obtain ⟨C, hC_m⟩ := Finset.card_pos.mp (by omega : 0 < S₃.card)
  obtain ⟨D, hD_m⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hC_m]; omega : 0 < (S₃.erase C).card)
  obtain ⟨E, hE_m⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hD_m, Finset.card_erase_of_mem hC_m]; omega :
    0 < ((S₃.erase C).erase D).card)
  have hCD : C ≠ D := (Finset.mem_erase.mp hD_m).1.symm
  have hCE : C ≠ E := (Finset.mem_erase.mp (Finset.mem_erase.mp hE_m).2).1.symm
  have hDE : D ≠ E := (Finset.mem_erase.mp hE_m).1.symm
  have hCs := Finset.mem_filter.mp (hS3_sub hC_m)
  have hDs := Finset.mem_filter.mp (hS3_sub (Finset.mem_erase.mp hD_m).2)
  have hEs := Finset.mem_filter.mp (hS3_sub (Finset.mem_erase.mp (Finset.mem_erase.mp hE_m).2).2)
  exact (corollary_2_4 M).2 C hCs.1 D hDs.1 E hEs.1 hCD hCE hDE
    ⟨v, Finset.mem_inter.mpr ⟨hCs.2, hDs.2⟩⟩ ⟨v, Finset.mem_inter.mpr ⟨hCs.2, hEs.2⟩⟩

lemma mem_lvertBall2_symm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v w : V} (hw : w ∈ lvertBall2 G v) : v ∈ lvertBall2 G w := by
  rcases Finset.mem_union.mp hw with h1 | h2
  · rcases Finset.mem_insert.mp h1 with rfl | hvw
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · have hwv := (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hvw).symm
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hwv)
  · rcases Finset.mem_biUnion.mp h2 with ⟨x, hx1, hx2⟩
    have hwx : x ∈ G.neighborFinset w :=
      (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hx2).symm
    have hxv : v ∈ G.neighborFinset x :=
      (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hx1).symm
    exact mem_lvertBall2_of_nbr G hwx hxv

lemma factorial_le_pow_self (n : ℕ) : ∀ k ≤ n, k.factorial ≤ n ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkn
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hkn (ih (Nat.le_of_succ_le hkn))

lemma exp_taylor_lll_bound (Δ : ℕ) (hΔ : 10 ^ 14 ≤ Δ) :
    4 * (4 * Real.exp (-(Δ : ℝ) / 5000000000)) * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ) ≤ 1 := by
  let r : ℝ := (Δ : ℝ) / 5000000000
  have hr0 : 0 ≤ r := by positivity
  have hsum : ∑ i ∈ Finset.range 21, r ^ i / (Nat.factorial i : ℝ) ≤ Real.exp r :=
    Real.sum_le_exp_of_nonneg hr0 21
  have hterm : r ^ 20 / (Nat.factorial 20 : ℝ) ≤ Real.exp r := by
    refine le_trans (Finset.single_le_sum (f := fun i => r ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))) hsum
  have hΔR : (10 ^ 14 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ16 : (10 ^ 14 : ℝ) ^ 16 ≤ (Δ : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) hΔR 16
  have hfac20 : (Nat.factorial 20 : ℝ) ≤ (20 : ℝ) ^ 20 := by
    exact_mod_cast factorial_le_pow_self 20 20 le_rfl
  have hconst : (544 : ℝ) * (Nat.factorial 20 : ℝ) * (5000000000 : ℝ) ^ 20 ≤
      (10 ^ 14 : ℝ) ^ 16 := by
    have hmul1 : (Nat.factorial 20 : ℝ) * (5000000000 : ℝ) ^ 20 ≤
        (20 : ℝ) ^ 20 * (5000000000 : ℝ) ^ 20 :=
      mul_le_mul_of_nonneg_right hfac20 (by positivity)
    have hmul2 : (544 : ℝ) * ((20 : ℝ) ^ 20 * (5000000000 : ℝ) ^ 20) ≤
        (10 ^ 14 : ℝ) ^ 16 := by norm_num
    nlinarith
  have hr_ge : (16 : ℝ) * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ) ≤ r ^ 20 / (Nat.factorial 20 : ℝ) := by
    have hΔ4_pos : (0 : ℝ) ≤ (Δ : ℝ) ^ 4 := by positivity
    have hΔ4_1 : 1 ≤ Δ ^ 4 := Nat.one_le_pow 4 Δ (by omega)
    have h544 : (16 : ℝ) * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ) ≤ 544 * (Δ : ℝ) ^ 4 := by
      exact_mod_cast (by omega : 16 * (33 * Δ ^ 4 + 1) ≤ 544 * Δ ^ 4)
    have hpow20 : (Δ : ℝ) ^ 4 * (10 ^ 14 : ℝ) ^ 16 ≤ (Δ : ℝ) ^ 20 := by
      calc (Δ : ℝ) ^ 4 * (10 ^ 14 : ℝ) ^ 16 ≤ (Δ : ℝ) ^ 4 * (Δ : ℝ) ^ 16 :=
            mul_le_mul_of_nonneg_left hΔ16 hΔ4_pos
        _ = (Δ : ℝ) ^ 20 := by ring
    have hden : (0 : ℝ) < (Nat.factorial 20 : ℝ) * (5000000000 : ℝ) ^ 20 := by positivity
    have hnum : (544 : ℝ) * (Δ : ℝ) ^ 4 * ((Nat.factorial 20 : ℝ) * (5000000000 : ℝ) ^ 20) ≤
        (Δ : ℝ) ^ 20 := by
      have hmul := mul_le_mul_of_nonneg_left hconst hΔ4_pos
      nlinarith
    have hr20 : r ^ 20 / (Nat.factorial 20 : ℝ) =
        (Δ : ℝ) ^ 20 / ((Nat.factorial 20 : ℝ) * (5000000000 : ℝ) ^ 20) := by
      dsimp only [r]; ring
    rw [hr20, le_div_iff₀ hden]
    nlinarith
  have h16 : (16 : ℝ) * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ) ≤ Real.exp r := hr_ge.trans hterm
  have hexp_pos : 0 < Real.exp r := Real.exp_pos r
  have hneg : Real.exp (-(Δ : ℝ) / 5000000000) = (Real.exp r)⁻¹ := by
    have he : -(Δ : ℝ) / 5000000000 = -r := by dsimp only [r]; ring
    rw [he, Real.exp_neg]
  rw [hneg]
  calc 4 * (4 * (Real.exp r)⁻¹) * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ)
      = (16 * ((33 * Δ ^ 4 + 1 : ℕ) : ℝ)) * (Real.exp r)⁻¹ := by ring
    _ ≤ Real.exp r * (Real.exp r)⁻¹ := mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

lemma mince_false {Δ : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : MinCE Δ V G) : False := by
  have hΔ := M.hΔ
  let q := Δ - 1
  have hq : 0 < q := by omega
  let ι := V ⊕ (V × Finset V) ⊕ Finset V
  let events : Finset ι :=
    (L_verts G Δ).image Sum.inl ∪
    (nearPairs G Δ).image (fun p => Sum.inr (Sum.inl p)) ∪
    (domCliques G Δ).image (fun C => Sum.inr (Sum.inr C))
  let supp : ι → Finset V
    | Sum.inl v => lvertBall2 G v
    | Sum.inr (Sum.inl p) => G.neighborFinset p.1 ∩ p.2
    | Sum.inr (Sum.inr C) => domBall2 M C
  let E : ι → (V → Fin q) → Prop
    | Sum.inl v => lvertBadEvent G v
    | Sum.inr (Sum.inl p) => nearBadEvent G p.1 p.2
    | Sum.inr (Sum.inr C) => domBadEvent M C
  have hmem_events : ∀ i ∈ events,
      (∀ v, i = Sum.inl v → v ∈ L_verts G Δ) ∧
      (∀ p, i = Sum.inr (Sum.inl p) → p ∈ nearPairs G Δ) ∧
      (∀ C, i = Sum.inr (Sum.inr C) → C ∈ domCliques G Δ) := fun i hi => by
    refine ⟨?_, ?_, ?_⟩
    · rintro v rfl
      rcases Finset.mem_union.mp hi with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨v', hv', heq⟩
          exact (Sum.inl.inj heq) ▸ hv'
        · rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h3 with ⟨C, _, heq⟩; cases heq
    · rintro p rfl
      rcases Finset.mem_union.mp hi with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨v, _, heq⟩; cases heq
        · rcases Finset.mem_image.mp h2 with ⟨p', hp', heq⟩
          exact (Sum.inl.inj (Sum.inr.inj heq)) ▸ hp'
      · rcases Finset.mem_image.mp h3 with ⟨C, _, heq⟩; cases heq
    · rintro C rfl
      rcases Finset.mem_union.mp hi with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨v, _, heq⟩; cases heq
        · rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h3 with ⟨C', hC', heq⟩
        exact (Sum.inr.inj (Sum.inr.inj heq)) ▸ hC'
  have hsupp : ∀ i ∈ events, ∀ u ∉ supp i, ∀ ψ c,
      E i (Function.update ψ u c) ↔ E i ψ := fun i hi u hu ψ c => by
    rcases i with v | (p | C)
    · exact lvertBadEvent_supp G hu ψ c
    · exact nearBadEvent_supp G hu ψ c
    · exact domBadEvent_supp M ((hmem_events _ hi).2.2 C rfl) hu ψ c
  let adj : ι → Finset ι := fun i => events.filter fun j => ¬ Disjoint (supp i) (supp j)
  have hdisj : ∀ i ∈ events, ∀ j ∈ events, j ∉ insert i (adj i) →
      Disjoint (supp i) (supp j) := fun i _ j hj hnot => by
    by_contra hnd
    exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hnd⟩))
  have hsupp_le : ∀ i ∈ events, (supp i).card ≤ 3 * Δ ^ 2 := fun i hi => by
    have hΔ2 : 1 + Δ ≤ 2 * Δ ^ 2 := by nlinarith
    rcases i with v | (⟨u, C⟩ | C)
    · exact (card_lvertBall2_le M.hmax v).trans (by omega)
    · have h1 : (G.neighborFinset u ∩ C).card ≤ (G.neighborFinset u).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [G.card_neighborFinset_eq_degree] at h1
      have h2 := h1.trans (G.degree_le_maxDegree u |>.trans M.hmax)
      exact h2.trans (by nlinarith)
    · exact card_domBall2_le M ((hmem_events _ hi).2.2 C rfl)
  have hvert_le : ∀ x : V, (events.filter fun j => x ∈ supp j).card ≤ 11 * Δ ^ 2 := fun x => by
    let S₁ : Finset ι := ((L_verts G Δ).filter fun w => w ∈ lvertBall2 G x).image Sum.inl
    let S₂ : Finset ι := ((bigCliques G Δ).filter fun C => x ∈ C).biUnion fun C =>
      (G.neighborFinset x).image fun u => Sum.inr (Sum.inl (u, C))
    let S₃ : Finset ι := (lvertBall2 G x).biUnion fun y =>
      ((bigCliques G Δ).filter fun C => y ∈ C).image fun C => Sum.inr (Sum.inr C)
    have hsub : events.filter (fun j => x ∈ supp j) ⊆ S₁ ∪ S₂ ∪ S₃ := fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hj_ev, hxj⟩
      rcases j with w | (⟨u, C⟩ | C)
      · have hwL := (hmem_events _ hj_ev).1 w rfl
        have hwx := mem_lvertBall2_symm G hxj
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwL, hwx⟩, rfl⟩))
      · have hp := (hmem_events _ hj_ev).2.1 (u, C) rfl
        have hC := (nearPairs_spec M hp).1
        rcases Finset.mem_inter.mp hxj with ⟨hxN, hxC⟩
        have huN : u ∈ G.neighborFinset x :=
          (mem_neighborFinset_iff G).mpr ((mem_neighborFinset_iff G).mp hxN).symm
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hxC⟩,
            Finset.mem_image.mpr ⟨u, huN, rfl⟩⟩))
      · have hC := (hmem_events _ hj_ev).2.2 C rfl
        have hC_big : C ∈ bigCliques G Δ := (Finset.mem_filter.mp hC).1
        rcases mem_domBall2_inter_lvertBall2 M hC hxj with ⟨y, hy⟩
        rcases Finset.mem_inter.mp hy with ⟨hyC, hyB⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyB,
          Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_big, hyC⟩, rfl⟩⟩)
    have hS1 : S₁.card ≤ 1 + Δ + Δ ^ 2 := (Finset.card_image_le).trans
      ((Finset.card_le_card fun w hw => (Finset.mem_filter.mp hw).2).trans
        (card_lvertBall2_le M.hmax x))
    have hS2 : S₂.card ≤ 2 * Δ := by
      have hu := Finset.card_biUnion_le (s := (bigCliques G Δ).filter fun C => x ∈ C)
        (t := fun C => (G.neighborFinset x).image fun u => (Sum.inr (Sum.inl (u, C)) : ι))
      have hs : ∑ C ∈ (bigCliques G Δ).filter fun C => x ∈ C,
          ((G.neighborFinset x).image fun u => (Sum.inr (Sum.inl (u, C)) : ι)).card ≤
          ∑ _C ∈ (bigCliques G Δ).filter fun C => x ∈ C, Δ :=
        Finset.sum_le_sum fun C _ => (Finset.card_image_le).trans (by
          rw [G.card_neighborFinset_eq_degree]
          exact (G.degree_le_maxDegree x).trans M.hmax)
      rw [Finset.sum_const, smul_eq_mul] at hs
      have h2 := bigCliques_at_vertex_le_two M x
      exact (hu.trans hs).trans (Nat.mul_le_mul_right Δ h2)
    have hS3 : S₃.card ≤ 2 * (1 + Δ + Δ ^ 2) := by
      have hu := Finset.card_biUnion_le (s := lvertBall2 G x) (t := fun y =>
        ((bigCliques G Δ).filter fun C => y ∈ C).image fun C => (Sum.inr (Sum.inr C) : ι))
      have hs : ∑ y ∈ lvertBall2 G x, (((bigCliques G Δ).filter fun C => y ∈ C).image
          fun C => (Sum.inr (Sum.inr C) : ι)).card ≤ ∑ _y ∈ lvertBall2 G x, 2 :=
        Finset.sum_le_sum fun y _ => (Finset.card_image_le).trans (bigCliques_at_vertex_le_two M y)
      rw [Finset.sum_const, smul_eq_mul] at hs
      rw [mul_comm]
      exact (hu.trans hs).trans (Nat.mul_le_mul_right 2 (card_lvertBall2_le M.hmax x))
    have h11 : 1 + Δ + Δ ^ 2 + 2 * Δ + 2 * (1 + Δ + Δ ^ 2) ≤ 11 * Δ ^ 2 := by nlinarith
    have hu_card := ((Finset.card_union_le (S₁ ∪ S₂) S₃).trans
      (Nat.add_le_add_right (Finset.card_union_le S₁ S₂) S₃.card)).trans (by omega :
      S₁.card + S₂.card + S₃.card ≤ 1 + Δ + Δ ^ 2 + 2 * Δ + 2 * (1 + Δ + Δ ^ 2))
    exact (Finset.card_le_card hsub).trans (hu_card.trans h11)
  have hdeg : ∀ i ∈ events, (adj i).card ≤ 33 * Δ ^ 4 := fun i hi => by
    have hsub : adj i ⊆ (supp i).biUnion fun x => events.filter fun j => x ∈ supp j :=
        fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨hj_ev, hnd⟩
      rw [Finset.disjoint_left] at hnd
      push Not at hnd
      rcases hnd with ⟨x, hxi, hxj⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxi, Finset.mem_filter.mpr ⟨hj_ev, hxj⟩⟩
    have hu := Finset.card_biUnion_le (s := supp i)
      (t := fun x => events.filter fun j => x ∈ supp j)
    have hs : ∑ x ∈ supp i, (events.filter fun j => x ∈ supp j).card ≤
        ∑ _x ∈ supp i, (11 * Δ ^ 2) := Finset.sum_le_sum fun x _ => hvert_le x
    rw [Finset.sum_const, smul_eq_mul] at hs
    have hmul : (supp i).card * (11 * Δ ^ 2) ≤ (3 * Δ ^ 2) * (11 * Δ ^ 2) :=
      Nat.mul_le_mul_right _ (hsupp_le i hi)
    have h33 : (3 * Δ ^ 2) * (11 * Δ ^ 2) = 33 * Δ ^ 4 := by ring
    exact (Finset.card_le_card hsub).trans ((hu.trans hs).trans (hmul.trans_eq h33))
  let p : ℝ := 4 * Real.exp (-(Δ : ℝ) / 5000000000)
  have hp0 : 0 ≤ p := by positivity
  have hprob : ∀ i ∈ events, avgL q Finset.univ.toList
      (fun ψ => if E i ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤ p := fun i hi => by
    rcases i with v | (⟨u, C⟩ | C)
    · have hv := (hmem_events _ hi).1 v rfl
      have h1 := prob_lvert_bad M v hv
      have hcong : avgL q Finset.univ.toList
          (fun ψ => if E (Sum.inl v) ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤
          avgL q Finset.univ.toList (fun ψ : V → Fin q =>
            if ¬ (∃ c₁ c₂ : Fin q, c₁ ≠ c₂ ∧
              2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₁).card ∧
              2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₂).card)
            then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) := by
        refine avgL_le_avgL q hq _ (fun ψ => ?_) _
        by_cases hE : E (Sum.inl v) ψ
        · have hE' : ¬ (∃ c₁ c₂ : Fin q, c₁ ≠ c₂ ∧
              2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₁).card ∧
              2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₂).card) := hE
          split_ifs; exact le_rfl
        · split_ifs <;> norm_num
      have hexp : 2 * Real.exp (-(Δ : ℝ) / 3000000) ≤ p := by
        dsimp only [p]
        have hΔ0 : (0 : ℝ) ≤ Δ := by positivity
        have he : Real.exp (-(Δ : ℝ) / 3000000) ≤ Real.exp (-(Δ : ℝ) / 5000000000) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(Δ : ℝ) / 5000000000)]
      exact hcong.trans (h1.trans hexp)
    · have hp := (hmem_events _ hi).2.1 (u, C) rfl
      rcases nearPairs_spec M hp with ⟨hC, _, _, hu_ge⟩
      have h1 := prob_near_bad M C hC u hu_ge
      have hcong : avgL q Finset.univ.toList
          (fun ψ => if E (Sum.inr (Sum.inl (u, C))) ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤
          avgL q Finset.univ.toList (fun ψ : V → Fin q =>
            if (G.neighborFinset u ∩ C).card ≤ ((G.neighborFinset u ∩ C).image ψ).card
            then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) := by
        refine avgL_le_avgL q hq _ (fun ψ => ?_) _
        by_cases hE : E (Sum.inr (Sum.inl (u, C))) ψ
        · have hE' : (G.neighborFinset u ∩ C).card ≤ ((G.neighborFinset u ∩ C).image ψ).card := hE
          split_ifs; exact le_rfl
        · split_ifs <;> norm_num
      have hexp : Real.exp (-(Δ : ℝ) / 800) ≤ p := by
        dsimp only [p]
        have hΔ0 : (0 : ℝ) ≤ Δ := by positivity
        have he : Real.exp (-(Δ : ℝ) / 800) ≤ Real.exp (-(Δ : ℝ) / 5000000000) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(Δ : ℝ) / 5000000000)]
      exact hcong.trans (h1.trans hexp)
    · have hC := (hmem_events _ hi).2.2 C rfl
      have h1 := prob_domClique_bad M hC
      have hcong : avgL q Finset.univ.toList
          (fun ψ => if E (Sum.inr (Sum.inr C)) ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) ≤
          avgL q Finset.univ.toList (fun ψ : V → Fin q =>
            if domBadEvent M C ψ then (1 : ℝ) else 0) (fun _ => ⟨0, hq⟩) := by
        refine avgL_le_avgL q hq _ (fun ψ => ?_) _
        by_cases hE : E (Sum.inr (Sum.inr C)) ψ
        · have hE' : domBadEvent M C ψ := hE
          split_ifs; exact le_rfl
        · split_ifs; norm_num
      exact hcong.trans h1
  have hlll : 4 * p * (((33 * Δ ^ 4 : ℕ) : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using exp_taylor_lll_bound Δ hΔ
  obtain ⟨ψ, hψ⟩ := lll_symm q hq Finset.univ.toList events supp E hsupp adj hdisj
    (33 * Δ ^ 4) hdeg p hp0 hprob hlll
  have hL : ∀ v ∈ L_verts G Δ, ∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
      2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₁).card ∧
      2 ≤ ((G.neighborFinset v).filter fun w => unconflict G ψ w = some c₂).card := fun v hv => by
    have hnot := hψ (Sum.inl v)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
    dsimp only [E, lvertBadEvent] at hnot
    push Not at hnot
    exact hnot
  have hnear : ∀ S ∈ nearSets G Δ, ∀ C ∈ bigCliques G Δ, ∀ u ∉ C, S = insert u C →
      2 ≤ ((G.neighborFinset u ∩ C).filter fun w => unconflict G ψ w = none).card :=
    fun S hS C hC u huC hS_eq => by
      have hp : (u, C) ∈ nearPairs G Δ := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u, hC⟩, hS_eq ▸ hS, huC⟩
      have hnot := hψ (Sum.inr (Sum.inl (u, C)))
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      exact near_cond_of_not_bad G (Finset.mem_filter.mp hC).2.1 hnot
  have hC_cond : ∀ C ∈ domCliques G Δ, ∃ w x : V, w ∈ C ∧ x ∈ C ∧ w ≠ x ∧
      unconflict G ψ w = none ∧ unconflict G ψ x = none ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset w).filter fun z => unconflict G ψ z = some c₁).card ∧
        2 ≤ ((G.neighborFinset w).filter fun z => unconflict G ψ z = some c₂).card) ∧
      (∃ c₁ c₂ : Fin (Δ - 1), c₁ ≠ c₂ ∧
        2 ≤ ((G.neighborFinset x).filter fun z => unconflict G ψ z = some c₁).card ∧
        2 ≤ ((G.neighborFinset x).filter fun z => unconflict G ψ z = some c₂).card) :=
        fun C hC => by
    have hnot := hψ (Sum.inr (Sum.inr C))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC))
    exact domClique_cond_of_not_bad M hC hnot
  exact lemma_2_6 M (unconflict G ψ) (unconflict_partial G ψ) hL hnear hC_cond

lemma large_degree : Boundless.Problems.Curated.BorodinKostochka.LargeDegree := by
  intro n G _ hΔ _ hfree
  by_contra hnot
  let Δ := G.maxDegree
  let P : ℕ → Prop := fun m =>
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      Fintype.card V = m ∧ G'.maxDegree ≤ Δ ∧ G'.CliqueFree Δ ∧ ¬ G'.Colorable (Δ - 1)
  have hex : ∃ m, P m := ⟨n, Fin n, inferInstance, inferInstance, G, inferInstance,
    Fintype.card_fin n, le_rfl, hfree, hnot⟩
  let m₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨V₀, instF, instD, G₀, instA, hcard0, hmax0, hfree0, hnot0⟩
  have hmin0 : ∀ (V' : Type) [Fintype V'] [DecidableEq V'],
      Fintype.card V' < Fintype.card V₀ →
      ∀ (G' : SimpleGraph V') [DecidableRel G'.Adj],
      G'.maxDegree ≤ Δ → G'.CliqueFree Δ → G'.Colorable (Δ - 1) :=
    fun V' instF' instD' hlt G' instA' hmax' hfree' => by
      by_contra hnot'
      exact Nat.find_min hex (hcard0 ▸ hlt) ⟨V', instF', instD', G', instA', rfl,
        hmax', hfree', hnot'⟩
  exact mince_false (V := V₀) (G := G₀) ⟨hΔ, hmax0, hfree0, hnot0, hmin0⟩

end Section3E

end Section3

end BKLargeDegreeProof

theorem BR.solution : Boundless.Problems.Curated.BorodinKostochka.LargeDegree :=
  BKLargeDegreeProof.large_degree
