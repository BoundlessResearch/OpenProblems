import Boundless.Problems.Curated.CS_H_CI_0061

open Boundless.Curated.CS_H_CI_0061

noncomputable section

namespace BR0061

lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma sum_div' {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ) :
    ∑ x, f x / c = (∑ x, f x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ## The lower-tail risk -/

section risk
variable {I : Type} [Fintype I] (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
  (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)

include hp0 hp1 ht0 ht1 in
lemma feas_ne : (fun i => t * p i) ∈ feasible p t := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact mul_nonneg ht0.le (hp0 i)
  · show t * p i ≤ p i
    nlinarith [hp0 i]
  · rw [← Finset.mul_sum, hp1, mul_one]

include ht0 in
lemma bdd (x : I → ℝ) : BddBelow ((fun w => cost x w t) '' feasible p t) := by
  refine ⟨-(∑ i, p i * |x i|) / t, ?_⟩
  rintro _ ⟨w, ⟨⟨h0, h1⟩, _⟩, rfl⟩
  unfold cost
  apply div_le_div_of_nonneg_right _ ht0.le
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a0 : (0 : ℝ) ≤ w i := h0 i
  have a1 : w i ≤ p i := h1 i
  nlinarith [mul_nonneg a0 (by linarith [neg_abs_le (x i)] : 0 ≤ x i + |x i|),
    mul_le_mul_of_nonneg_right a1 (abs_nonneg (x i))]

include ht0 in
lemma risk_le {x w : I → ℝ} (hw : w ∈ feasible p t) : risk p t x ≤ cost x w t :=
  csInf_le (bdd p t ht0 x) ⟨w, hw, rfl⟩

include hp0 hp1 ht0 ht1 in
lemma le_risk {x : I → ℝ} {c : ℝ} (h : ∀ w ∈ feasible p t, c ≤ cost x w t) :
    c ≤ risk p t x :=
  le_csInf ((Set.Nonempty.image _ ⟨_, feas_ne p hp0 hp1 t ht0 ht1⟩)) (by
    rintro _ ⟨w, hw, rfl⟩; exact h w hw)

include hp0 hp1 ht0 ht1 in
lemma mono {x y : I → ℝ} (h : ∀ i, x i ≤ y i) : risk p t x ≤ risk p t y :=
  le_risk p hp0 hp1 t ht0 ht1 fun _ hw =>
    (risk_le p t ht0 hw).trans (by
      unfold cost
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1.1 i)) ht0.le)

include hp0 hp1 ht0 ht1 in
lemma risk_zero : risk p t 0 = 0 := by
  have hc : ∀ w : I → ℝ, cost 0 w t = 0 := by
    intro w; simp [cost]
  apply le_antisymm
  · have := risk_le p t ht0 (x := 0) (feas_ne p hp0 hp1 t ht0 ht1)
    rwa [hc] at this
  · exact le_risk p hp0 hp1 t ht0 ht1 fun w _ => (hc w).ge

/-- weak duality for the lower tail -/
lemma weak (θ : ℝ) (x w : I → ℝ) (hw : w ∈ feasible p t) :
    θ * t - ∑ i, p i * max (θ - x i) 0 ≤ ∑ i, w i * x i := by
  rw [← hw.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a0 : (0 : ℝ) ≤ w i := hw.1.1 i
  have a1 : w i ≤ p i := hw.1.2 i
  rcases le_total (θ - x i) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_right a1 h]

end risk

/-! ## Identification on a grid -/

section ident
variable {I J : Type} [Fintype I] [Fintype J]

theorem ident (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (B : J → I → ℝ) (hB : ∀ j i, B j i = 0 ∨ B j i = 1)
    (x : I → ℝ) (dd : J → ℝ) (cc : ℝ) (hg : grid x B dd cc) :
    risk p t x = cc - ∑ j, dd j * cap t (∑ i, p i * B j i) := by
  classical
  have hne : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hp1
    exact zero_ne_one hp1
  let Pl : ℝ → ℝ := fun θ => ∑ i, if x i ≤ θ then p i else 0
  let Ps : ℝ → ℝ := fun θ => ∑ i, if x i < θ then p i else 0
  -- the threshold
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ x hne
  have hS : (Finset.univ.filter fun k => t ≤ Pl (x k)).Nonempty := by
    refine ⟨kmax, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have : Pl (x kmax) = 1 := by
      rw [← hp1]
      exact Finset.sum_congr rfl fun i _ => by rw [ite_pos' (hkmax i (Finset.mem_univ i))]
    rw [this]; exact ht1
  obtain ⟨k0, hk0S, hk0⟩ := Finset.exists_min_image _ x hS
  set θ := x k0 with hθ
  have hPl : t ≤ Pl θ := (Finset.mem_filter.1 hk0S).2
  have hPs : Ps θ < t := by
    by_contra hcon
    have hcon : t ≤ Ps θ := not_lt.1 hcon
    have hT : (Finset.univ.filter fun i => x i < θ).Nonempty := by
      by_contra hT
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      have : Ps θ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_neg']
        intro hi
        have : i ∈ Finset.univ.filter fun i => x i < θ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        rw [hT] at this; exact Finset.notMem_empty _ this
      linarith
    obtain ⟨k', hk'T, hk'⟩ := Finset.exists_max_image _ x hT
    have hk'lt : x k' < θ := (Finset.mem_filter.1 hk'T).2
    have : Pl (x k') = Ps θ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : x i < θ
      · rw [ite_pos' hi, ite_pos' (hk' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))]
      · rw [ite_neg' hi, ite_neg']; intro h; exact hi (lt_of_le_of_lt h hk'lt)
    have hmem : k' ∈ Finset.univ.filter fun k => t ≤ Pl (x k) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [this]; exact hcon⟩
    have := hk0 k' hmem
    linarith
  -- the greedy weight
  have hgap : 0 < Pl θ - Ps θ := by linarith
  set l := (t - Ps θ) / (Pl θ - Ps θ) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) hgap.le
  have l1 : l ≤ 1 := (div_le_one hgap).2 (by linarith)
  let w : I → ℝ := fun i => if x i < θ then p i else if x i = θ then l * p i else 0
  have hdiff : Pl θ - Ps θ = ∑ i, if x i = θ then p i else 0 := by
    simp only [Pl, Ps]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : x i < θ
    · rw [ite_pos' h1.le, ite_pos' h1, ite_neg' h1.ne]; ring
    · by_cases h2 : x i = θ
      · rw [ite_pos' h2.le, ite_neg' h1, ite_pos' h2]; ring
      · rw [ite_neg' (fun h => h2 (le_antisymm h (not_lt.1 h1))), ite_neg' h1, ite_neg' h2]; ring
  have hwsum : ∑ i, w i = t := by
    have : ∑ i, w i = Ps θ + l * (Pl θ - Ps θ) := by
      rw [hdiff, Finset.mul_sum]
      simp only [Ps, w]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : x i < θ
      · rw [ite_pos' h1, ite_pos' h1, ite_neg' h1.ne]; ring
      · rw [ite_neg' h1, ite_neg' h1]
        by_cases h2 : x i = θ
        · rw [ite_pos' h2, ite_pos' h2]; ring
        · rw [ite_neg' h2, ite_neg' h2]; ring
    rw [this, hl, div_mul_cancel₀ _ hgap.ne']; ring
  have hwf : w ∈ feasible p t := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, hwsum⟩
    · show 0 ≤ w i
      simp only [w]
      split_ifs
      · exact hp0 i
      · exact mul_nonneg l0 (hp0 i)
      · exact le_rfl
    · show w i ≤ p i
      simp only [w]
      split_ifs
      · exact le_rfl
      · nlinarith [hp0 i]
      · exact hp0 i
  -- the greedy weight is optimal
  have hopt : ∑ i, w i * x i = θ * t - ∑ i, p i * max (θ - x i) 0 := by
    rw [← hwsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    by_cases h1 : x i < θ
    · rw [ite_pos' h1, max_eq_left (by linarith)]; ring
    · rw [ite_neg' h1, max_eq_right (by linarith)]
      by_cases h2 : x i = θ
      · rw [ite_pos' h2, h2]; ring
      · rw [ite_neg' h2]; ring
  have hrisk : risk p t x = (∑ i, w i * x i) / t := by
    apply le_antisymm (risk_le p t ht0 hwf)
    apply le_risk p hp0 hp1 t ht0 ht1
    intro w' hw'
    unfold cost
    apply div_le_div_of_nonneg_right _ ht0.le
    rw [hopt]
    exact weak p t θ x w' hw'
  -- evaluation on the staircase
  have hW : ∀ j, dd j * (∑ i, w i * B j i) = dd j * min (∑ i, p i * B j i) t := by
    intro j
    by_cases hdj : dd j = 0
    · rw [hdj, zero_mul, zero_mul]
    congr 1
    rcases hB j k0 with hk | hk
    · -- the stratum lies strictly below the threshold
      have below : ∀ i, B j i = 1 → x i < θ := fun i hi => hg.2 j hdj i k0 hi hk
      have e1 : ∑ i, w i * B j i = ∑ i, p i * B j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hB j i with h | h
        · rw [h]; ring
        · rw [h]; simp only [w, ite_pos' (below i h)]
      have e2 : ∑ i, p i * B j i ≤ Ps θ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases hB j i with h | h
        · rw [h, mul_zero]; split_ifs
          · exact hp0 i
          · exact le_rfl
        · rw [h, mul_one, ite_pos' (below i h)]
      rw [e1, min_eq_left (by linarith)]
    · -- the stratum contains everything up to the threshold
      have above : ∀ i, x i ≤ θ → B j i = 1 := by
        intro i hi
        rcases hB j i with h | h
        · have := hg.2 j hdj k0 i hk h
          linarith
        · exact h
      have e1 : ∑ i, w i * B j i = t := by
        rw [← hwsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : x i ≤ θ
        · rw [above i hi, mul_one]
        · simp only [w, ite_neg' (fun h : x i < θ => hi h.le),
            ite_neg' (fun h : x i = θ => hi h.le), zero_mul]
      have e2 : Pl θ ≤ ∑ i, p i * B j i := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · rw [above i hi, mul_one]
        · rcases hB j i with h | h <;> rw [h] <;> linarith [hp0 i]
      rw [e1, min_eq_right (by linarith)]
  rw [hrisk]
  have e3 : ∑ i, w i * x i = cc * t - ∑ j, dd j * (∑ i, w i * B j i) := by
    simp only [hg.1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, hwsum, Finset.sum_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e3]
  simp only [hW, cap]
  rw [sub_div, mul_div_cancel_right₀ _ ht0.ne', ← sum_div']
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end ident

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

end moments

/-! ## Caps -/

lemma cap_key (t F G : ℝ) (ht : 0 < t) (hG : 0 ≤ G) :
    |cap t G - cap t F| * max F t ≤ |G - F| := by
  unfold cap
  rcases le_total F t with h1 | h1
  · rw [max_eq_right h1, min_eq_left h1, ← sub_div, abs_div, abs_of_pos ht,
      div_mul_cancel₀ _ ht.ne']
    rcases le_total G t with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, abs_of_nonneg (by linarith : 0 ≤ t - F),
        abs_of_nonneg (by linarith : 0 ≤ G - F)]
      linarith
  · rw [max_eq_left h1, min_eq_right h1, div_self ht.ne']
    rcases le_total G t with h2 | h2
    · have hq : G / t ≤ 1 := (div_le_one ht).2 h2
      rw [min_eq_left h2, abs_of_nonpos (by linarith : G / t - 1 ≤ 0),
        abs_of_nonpos (by linarith : G - F ≤ 0)]
      have hGt : G ≤ G * F / t := by
        rw [le_div_iff₀ ht]; nlinarith
      have e : -(G / t - 1) * F = F - G * F / t := by ring
      rw [e]; linarith
    · rw [min_eq_right h2, div_self ht.ne', sub_self, abs_zero, zero_mul]
      exact abs_nonneg _

lemma cap_lip (t F G : ℝ) (ht : 0 < t) (hG : 0 ≤ G) :
    (cap t G - cap t F) ^ 2 ≤ (G - F) ^ 2 / (max F t) ^ 2 := by
  have hM : 0 < max F t := lt_max_of_lt_right ht
  rw [le_div_iff₀ (pow_pos hM 2)]
  calc (cap t G - cap t F) ^ 2 * max F t ^ 2 = (|cap t G - cap t F| * max F t) ^ 2 := by
        rw [mul_pow, sq_abs]
    _ ≤ |G - F| ^ 2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hM.le) (cap_key t F G ht hG) 2
    _ = (G - F) ^ 2 := sq_abs _

lemma cap_unit (t F : ℝ) (ht : 0 < t) (hF : 0 ≤ F) : 0 ≤ cap t F ∧ cap t F ≤ 1 := by
  unfold cap
  exact ⟨div_nonneg (le_min hF ht.le) ht.le, (div_le_one ht).2 (min_le_right _ _)⟩

/-! ## Part 1 -/

theorem part1 {I : Type} [Fintype I] (P : Law I) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (A : Support I) :
    IsLeast (values P t A) (risk P.p t A.l) ∧ IsGreatest (values P t A) (risk P.p t A.u) := by
  refine ⟨⟨⟨A.l, fun i => (A.low i).1, rfl⟩, ?_⟩, ⟨⟨A.u, fun i => (A.high i).1, rfl⟩, ?_⟩⟩
  · rintro v ⟨x, hx, rfl⟩
    exact mono P.p P.pos P.one t ht0 ht1 fun i => (A.low i).2 (hx i)
  · rintro v ⟨x, hx, rfl⟩
    exact mono P.p P.pos P.one t ht0 ht1 fun i => (A.high i).2 (hx i)

/-! ## Part 2 -/

theorem part2 {I J : Type} [Fintype I] [Fintype J] (P : Law I) (A : Support I)
    (B : J → I → ℝ) (a b : J → ℝ) (c d t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hB : ∀ j i, B j i = 0 ∨ B j i = 1) (gl : grid A.l B a c) (gu : grid A.u B b d)
    (n : ℕ) (hn : 0 < n) :
    err (draws n P.p) (plug B (a-b) t (d-c)) (risk P.p t A.u - risk P.p t A.l)
      ≤ (∑ j, |a j-b j|)^2 * rate n t := by
  classical
  have hl := ident P.p P.pos P.one t ht0 ht1 B hB A.l a c gl
  have hu := ident P.p P.pos P.one t ht0 ht1 B hB A.u b d gu
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  let F : J → ℝ := fun j => ∑ i, P.p i * B j i
  let Δ : J → (Fin n → I) → ℝ := fun j x => cap t (freq (B j) x) - cap t (F j)
  have hdiff : ∀ x, plug B (a - b) t (d - c) x - (risk P.p t A.u - risk P.p t A.l) =
      ∑ j, (a j - b j) * Δ j x := by
    intro x
    rw [hl, hu]
    have e : ∑ j, (a j - b j) * Δ j x = ∑ j, (a j - b j) * cap t (freq (B j) x) -
        (∑ j, a j * cap t (F j) - ∑ j, b j * cap t (F j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Δ]; ring
    rw [e]
    simp only [plug, series, Pi.sub_apply, F]
    ring
  -- bounds on frequencies
  have hF : ∀ j, 0 ≤ F j ∧ F j ≤ 1 := by
    intro j
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (P.pos i) (by rcases hB j i with h | h <;> simp [h])
    · rw [← P.one]
      exact Finset.sum_le_sum fun i _ => by
        rcases hB j i with h | h <;> simp [h, P.pos i]
  have hfreq : ∀ j (x : Fin n → I), 0 ≤ freq (B j) x := by
    intro j x
    exact div_nonneg (Finset.sum_nonneg fun i _ => by rcases hB j (x i) with h | h <;> simp [h])
      hn'.le
  have hdraws0 : ∀ x : Fin n → I, 0 ≤ draws n P.p x := fun x => Finset.prod_nonneg fun i _ => P.pos _
  have hdraws1 := draws_one n P.p P.one
  -- second moment of each cap error
  have hEΔ : ∀ j, ∑ x, draws n P.p x * Δ j x ^ 2 ≤ rate n t := by
    intro j
    apply le_min
    · rw [← hdraws1]
      refine Finset.sum_le_sum fun x _ => ?_
      have u1 := cap_unit t (freq (B j) x) ht0 (hfreq j x)
      have u2 := cap_unit t (F j) ht0 (hF j).1
      have : Δ j x ^ 2 ≤ 1 := by
        simp only [Δ]; nlinarith
      nlinarith [hdraws0 x]
    · have hM : 0 < max (F j) t := lt_max_of_lt_right ht0
      have hvar := draws_var n hn P.p P.one (fun o => B j o - F j) (by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.one, one_mul]
        simp only [F]; ring)
      have hfr : ∀ x : Fin n → I, freq (B j) x - F j = (∑ i, (B j (x i) - F j)) / n := by
        intro x
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn'.ne']
        rfl
      have hpB : ∑ o, P.p o * (B j o - F j) ^ 2 ≤ F j := by
        have e : ∀ o, P.p o * (B j o - F j) ^ 2 = P.p o * B j o - 2 * F j * (P.p o * B j o) +
            F j ^ 2 * P.p o := by
          intro o
          rcases hB j o with h | h <;> rw [h] <;> ring
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.one]
        have : ∑ o, P.p o * B j o = F j := rfl
        rw [this]
        nlinarith [(hF j).1, (hF j).2]
      calc ∑ x, draws n P.p x * Δ j x ^ 2
          ≤ ∑ x, draws n P.p x * ((freq (B j) x - F j) ^ 2 / max (F j) t ^ 2) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (cap_lip t (F j) (freq (B j) x) ht0 (hfreq j x)) (hdraws0 x)
        _ = (∑ o, P.p o * (B j o - F j) ^ 2) / n / max (F j) t ^ 2 := by
            simp only [hfr, ← hvar, ← mul_div_assoc, sum_div']
        _ ≤ 1 / (n * t) := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : F j ≤ max (F j) t := le_max_left _ _
            have h2 : t ≤ max (F j) t := le_max_right _ _
            have h3 : F j * t ≤ max (F j) t * max (F j) t :=
              mul_le_mul h1 h2 ht0.le hM.le
            nlinarith [mul_le_mul_of_nonneg_left hpB (by positivity : (0:ℝ) ≤ n * t),
              mul_le_mul_of_nonneg_left h3 hn'.le]
  -- Cauchy-Schwarz
  have hCS : ∀ x, (∑ j, (a j - b j) * Δ j x) ^ 2 ≤
      (∑ j, |a j - b j|) * ∑ j, |a j - b j| * Δ j x ^ 2 := by
    intro x
    have h1 : |∑ j, (a j - b j) * Δ j x| ≤ ∑ j, |a j - b j| * |Δ j x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp only [abs_mul]))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √|a j - b j|)
      (fun j => √|a j - b j| * |Δ j x|)
    have e1 : ∀ j, √|a j - b j| * (√|a j - b j| * |Δ j x|) = |a j - b j| * |Δ j x| := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have e2 : ∀ j, √|a j - b j| ^ 2 = |a j - b j| := fun j => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ j, (√|a j - b j| * |Δ j x|) ^ 2 = |a j - b j| * Δ j x ^ 2 := by
      intro j; rw [mul_pow, e2, sq_abs]
    simp only [e1, e2, e3] at h2
    calc (∑ j, (a j - b j) * Δ j x) ^ 2 = |∑ j, (a j - b j) * Δ j x| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |a j - b j| * |Δ j x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
  unfold err
  simp only [hdiff]
  calc ∑ x, draws n P.p x * (∑ j, (a j - b j) * Δ j x) ^ 2
      ≤ ∑ x, draws n P.p x * ((∑ j, |a j - b j|) * ∑ j, |a j - b j| * Δ j x ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hCS x) (hdraws0 x)
    _ = (∑ j, |a j - b j|) * ∑ j, |a j - b j| * ∑ x, draws n P.p x * Δ j x ^ 2 := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (∑ j, |a j - b j|) * ∑ j, |a j - b j| * rate n t := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hEΔ j) (abs_nonneg _)) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    _ = (∑ j, |a j - b j|) ^ 2 * rate n t := by
        rw [← Finset.sum_mul]; ring

/-! ## Part 3 -/

lemma coin_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ coin p b := by
  cases b <;> simp [coin, h0, h1]

lemma coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by
  simp [coin]

lemma risk_low (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (D : ℝ) (hD : 0 ≤ D) : risk (coin p) t (lowPair D) = -(D * min p t / t) := by
  have hc0 := coin_nonneg hp0 hp1
  have hc1 := coin_sum p
  have hcost : ∀ w : Bool → ℝ, cost (lowPair D) w t = -(w true * D) / t := by
    intro w
    simp [cost, lowPair]
  apply le_antisymm
  · let w : Bool → ℝ := fun i => if i then min p t else t - min p t
    have hw : w ∈ feasible (coin p) t := by
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · cases i
        · show (0:ℝ) ≤ t - min p t
          linarith [min_le_right p t]
        · show (0:ℝ) ≤ min p t
          exact le_min hp0 ht0.le
      · cases i
        · show t - min p t ≤ 1 - p
          rcases le_total p t with c | c
          · rw [min_eq_left c]; linarith
          · rw [min_eq_right c]; linarith
        · show min p t ≤ p
          exact min_le_left _ _
      · rw [Fintype.sum_bool]
        show min p t + (t - min p t) = t
        ring
    have := risk_le (coin p) t ht0 (x := lowPair D) hw
    rw [hcost] at this
    refine this.trans (le_of_eq ?_)
    show -(min p t * D) / t = -(D * min p t / t)
    ring
  · apply le_risk (coin p) hc0 hc1 t ht0 ht1
    intro w hw
    rw [hcost]
    have w0 : 0 ≤ w false := hw.1.1 false
    have w1 : w true ≤ p := hw.1.2 true
    have ws : w true + w false = t := by have := hw.2; rwa [Fintype.sum_bool] at this
    have wm : w true ≤ min p t := le_min w1 (by linarith)
    have e : -(w true * D) / t = -(w true * D / t) := neg_div _ _
    have k : w true * D / t ≤ D * min p t / t := div_le_div_of_nonneg_right (by nlinarith) ht0.le
    linarith

lemma theta (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (D : ℝ) (hD : 0 ≤ D) :
    risk (coin p) t 0 - risk (coin p) t (lowPair D) = D * min p t / t := by
  rw [risk_zero (coin p) (coin_nonneg hp0 hp1) (coin_sum p) t ht0 ht1,
    risk_low p hp0 hp1 t ht0 ht1 D hD]
  ring

lemma lecam {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 < P y) (hQ : ∀ y, 0 ≤ Q y)
    (sP : ∑ y, P y = 1) (sQ : ∑ y, Q y = 1) (χ : ℝ) (hχ : ∑ y, Q y ^ 2 / P y ≤ 1 + χ)
    (g : Y → ℝ) (a b : ℝ) :
    (1 - (1/4 + χ) / 2) * ((a - b) ^ 2 / 2) ≤ err P g a + err Q g b := by
  have h1 : ∀ y, min (P y) (Q y) * ((a - b) ^ 2 / 2) ≤ P y * (g y - a) ^ 2 + Q y * (g y - b) ^ 2 := by
    intro y
    have m1 := min_le_left (P y) (Q y)
    have m2 := min_le_right (P y) (Q y)
    have m0 : 0 ≤ min (P y) (Q y) := le_min (hP y).le (hQ y)
    have k : (a - b) ^ 2 / 2 ≤ (g y - a) ^ 2 + (g y - b) ^ 2 := by
      nlinarith [sq_nonneg (2 * g y - a - b)]
    nlinarith [mul_le_mul_of_nonneg_left k m0, mul_le_mul_of_nonneg_right m1 (sq_nonneg (g y - a)),
      mul_le_mul_of_nonneg_right m2 (sq_nonneg (g y - b))]
  have h2 : ∀ y, |P y - Q y| ≤ P y / 4 + (P y - Q y) ^ 2 / P y := by
    intro y
    have hp := hP y
    have e : P y / 4 + (P y - Q y) ^ 2 / P y = (P y ^ 2 / 4 + (P y - Q y) ^ 2) / P y := by
      field_simp
    rw [e, le_div_iff₀ hp]
    nlinarith [sq_nonneg (|P y - Q y| - P y / 2), sq_abs (P y - Q y)]
  have h3 : ∑ y, (P y - Q y) ^ 2 / P y = ∑ y, Q y ^ 2 / P y - 1 := by
    have e : ∀ y, (P y - Q y) ^ 2 / P y = P y - 2 * Q y + Q y ^ 2 / P y := by
      intro y; have := (hP y).ne'; field_simp; ring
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

lemma iid_prod (n : ℕ) (f : Bool → ℝ) :
    ∑ x : Fin n → Bool, ∏ i, f (x i) = (∑ b, f b) ^ n := by
  rw [← Fintype.prod_sum (fun _ b => f b), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma chi_iid (n : ℕ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ x, iid n q x ^ 2 / iid n p x = (1 + (q - p) ^ 2 / (p * (1 - p))) ^ n := by
  have e : ∀ x : Fin n → Bool, iid n q x ^ 2 / iid n p x = ∏ i, (coin q (x i) ^ 2 / coin p (x i)) := by
    intro x
    unfold iid
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp only [e]
  have hp := iid_prod n (fun b => coin q b ^ 2 / coin p b)
  rw [hp]
  congr 1
  have h1 : 1 - p ≠ 0 := by linarith
  have h2 : p ≠ 0 := hp0.ne'
  simp only [Fintype.sum_bool, coin]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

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

theorem part3 (n : ℕ) (hn : 0 < n) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (D : ℝ) (hD : 0 ≤ D)
    (g : (Fin n → Bool) → ℝ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, D^2 * rate n t / 128 ≤ err (iid n p) g
        (risk (coin p) t 0 - risk (coin p) t (lowPair D)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hnt : 0 < (n:ℝ) * t := mul_pos hn' ht0
  set r := rate n t with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrn : r * (n * t) ≤ 1 := by
    have : r ≤ 1 / (n * t) := min_le_right _ _
    rwa [le_div_iff₀ hnt] at this
  set s := √r with hs
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0.le
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : s ≤ 1 := by nlinarith
  set p0 := t / 2 with hp0
  set q0 := t / 2 + t * s / 4 with hq0
  have p0pos : 0 < p0 := by positivity
  have p0lt : p0 < 1 := by linarith
  have p0t : p0 ≤ t := by linarith
  have q0t : q0 ≤ t := by nlinarith
  have q00 : 0 ≤ q0 := by positivity
  have q01 : q0 ≤ 1 := by linarith
  -- chi-square control
  set x := (q0 - p0) ^ 2 / (p0 * (1 - p0)) with hx
  have hx0 : 0 ≤ x := div_nonneg (sq_nonneg _) (mul_nonneg p0pos.le (by linarith))
  have hxle : x ≤ t * s ^ 2 / 4 := by
    rw [hx, div_le_iff₀ (mul_pos p0pos (by linarith)), hq0, hp0]
    have : 0 ≤ t * s ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg ht0.le this) (by linarith : (0:ℝ) ≤ 1 - t)]
  have hnx : n * x ≤ 1/4 := by
    calc (n:ℝ) * x ≤ n * (t * s ^ 2 / 4) := mul_le_mul_of_nonneg_left hxle hn'.le
      _ = r * (n * t) / 4 := by rw [hs2]; ring
      _ ≤ 1/4 := by linarith
  have hchi : ∑ y, iid n q0 y ^ 2 / iid n p0 y ≤ 1 + 1/3 := by
    rw [chi_iid n p0 q0 p0pos p0lt]
    have := pow_bound x n hx0 hnx
    linarith
  have hPpos : ∀ y, 0 < iid n p0 y := fun y => Finset.prod_pos fun i _ => by
    unfold coin; split_ifs
    · exact p0pos
    · linarith
  have hQnn : ∀ y, 0 ≤ iid n q0 y := fun y => Finset.prod_nonneg fun i _ => coin_nonneg q00 q01 _
  have sP : ∑ y, iid n p0 y = 1 := by unfold iid; rw [iid_prod, coin_sum, one_pow]
  have sQ : ∑ y, iid n q0 y = 1 := by unfold iid; rw [iid_prod, coin_sum, one_pow]
  have key := lecam (iid n p0) (iid n q0) hPpos hQnn sP sQ (1/3) hchi g
    (D * min p0 t / t) (D * min q0 t / t)
  rw [min_eq_left p0t, min_eq_left q0t] at key
  have hab : (D * p0 / t - D * q0 / t) ^ 2 = D ^ 2 * r / 16 := by
    rw [hq0, hp0, ← hs2]; field_simp; ring
  rw [hab] at key
  have hsum : D ^ 2 * r / 64 ≤ err (iid n p0) g (D * p0 / t) + err (iid n q0) g (D * q0 / t) := by
    have : 0 ≤ D ^ 2 * r := by positivity
    nlinarith
  rcases le_total (err (iid n p0) g (D * p0 / t)) (err (iid n q0) g (D * q0 / t)) with h | h
  · refine ⟨q0, ⟨q00, q01⟩, ?_⟩
    rw [theta q0 q00 q01 t ht0 ht1 D hD, min_eq_left q0t]
    linarith
  · refine ⟨p0, ⟨p0pos.le, p0lt.le⟩, ?_⟩
    rw [theta p0 p0pos.le p0lt.le t ht0 ht1 D hD, min_eq_left p0t]
    linarith

end BR0061

open BR0061 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0061.OpenProblem :=
  ⟨fun P t ht0 ht1 A => part1 P t ht0 ht1 A,
   fun P A B a b c d t ht0 ht1 hB gl gu n hn => part2 P A B a b c d t ht0 ht1 hB gl gu n hn,
   fun n hn t ht0 ht1 D hD g => part3 n hn t ht0 ht1 D hD g⟩
