import Boundless.Problems.Curated.CS_H_CI_0104

open Boundless.Curated.CS_H_CI_0104

noncomputable section

namespace BR0104

/-- the sign of a bit -/
def chi (b : Bool) : ℝ := if b then 1 else -1

lemma chi_abs (b : Bool) : |chi b| = 1 := by cases b <;> simp [chi]

lemma coin_nonneg {s : ℝ} (h : 0 ≤ s ∧ s ≤ 1) (b : Bool) : 0 ≤ coin s b := by
  rcases h with ⟨h0, h1⟩
  cases b <;> simp [coin, h0, h1]

lemma sum_div' {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ) :
    ∑ x, f x / c = (∑ x, f x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma coin_sum (s : ℝ) : ∑ b : Bool, coin s b = 1 := by
  simp [coin]

lemma coin_chi_sum (s : ℝ) : ∑ b : Bool, coin s b * chi b = 2 * s - 1 := by
  simp [coin, chi]; ring

lemma coin_not (s : ℝ) (b : Bool) : coin s (!b) = coin (1 - s) b := by
  cases b <;> simp [coin]

lemma coin_half (b : Bool) : coin (1/2) b = 1/2 := by
  cases b <;> norm_num [coin]

lemma coin_add (s : ℝ) (b : Bool) : coin s b + coin (1 - s) b = 1 := by
  cases b <;> simp [coin]

variable {n : ℕ}

lemma signs_nonneg (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (x : Fin n → Bool) :
    0 ≤ signs s x :=
  Finset.prod_nonneg fun i _ => coin_nonneg (hs i) (x i)

lemma signs_sum (s : Fin n → ℝ) : ∑ x, signs s x = 1 := by
  unfold signs
  rw [← Fintype.prod_sum (fun i b => coin (s i) b)]
  simp only [coin_sum, Finset.prod_const_one]

lemma prod_pair_ite {i j : Fin n} (hij : i ≠ j) (F : Fin n → ℝ) :
    ∏ k, (if k = i ∨ k = j then F k else 1) = F i * F j := by
  have : ∀ k, (if k = i ∨ k = j then F k else 1) =
      (if k ∈ ({i, j} : Finset (Fin n)) then F k else 1) := by
    intro k; simp
  rw [Finset.prod_congr rfl (fun k _ => this k), Fintype.prod_ite_mem, Finset.prod_pair hij]

def chi2 (i j : Fin n) (x : Fin n → Bool) : ℝ := chi (x i) * chi (x j)

lemma chi2_abs (i j : Fin n) (x : Fin n → Bool) : |chi2 i j x| = 1 := by
  simp [chi2, abs_mul, chi_abs]

lemma signs_chi2 (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ x, signs s x * chi2 i j x = (2 * s i - 1) * (2 * s j - 1) := by
  have key : ∀ x : Fin n → Bool, signs s x * chi2 i j x =
      ∏ k, (coin (s k) (x k) * (if k = i ∨ k = j then chi (x k) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, prod_pair_ite hij (fun k => chi (x k))]
    rfl
  simp only [key]
  rw [← Fintype.prod_sum (fun k b => coin (s k) b * (if k = i ∨ k = j then chi b else 1))]
  have : ∀ k, ∑ b : Bool, coin (s k) b * (if k = i ∨ k = j then chi b else 1) =
      (if k = i ∨ k = j then 2 * s k - 1 else 1) := by
    intro k
    split_ifs
    · exact coin_chi_sum _
    · simp only [mul_one, coin_sum]
  simp only [this]
  exact prod_pair_ite hij (fun k => 2 * s k - 1)

/-- total variation type bound -/
lemma tv_bound {X : Type} [Fintype X] (m p f : X → ℝ) (hm : ∑ x, m x = 1) (hp : ∑ x, p x = 1)
    (hf : ∀ x, |f x| ≤ 1) :
    |∑ x, (m x - p x) * f x| ≤ 2 * (1 - ∑ x, min (p x) (m x)) := by
  have h1 : |∑ x, (m x - p x) * f x| ≤ ∑ x, |m x - p x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf x)
  have h2 : ∀ x, |m x - p x| = m x + p x - 2 * min (p x) (m x) := by
    intro x
    rw [min_def]; split_ifs with h
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hp] at h1
  linarith

/-- the global flip -/
def flip : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma signs_flip (s : Fin n → ℝ) (x : Fin n → Bool) :
    signs s (flip x) = signs (fun i => 1 - s i) x := by
  unfold signs
  exact Finset.prod_congr rfl fun i _ => coin_not (s i) (x i)

lemma reverse_flip (s : Fin n → ℝ) (x : Fin n → Bool) :
    reverseLaw s (flip x) = signs s x := by
  unfold reverseLaw
  rw [signs_flip]; simp

lemma null_flip (x : Fin n → Bool) : nullLaw n (flip x) = nullLaw n x := by
  unfold nullLaw
  rw [signs_flip]; norm_num

lemma miss_sym (s : Fin n → ℝ) :
    miss (reverseLaw s) (test (nullLaw n) (signs s) (reverseLaw s)) =
      miss (signs s) (test (nullLaw n) (signs s) (reverseLaw s)) := by
  have ht : ∀ x, test (nullLaw n) (signs s) (reverseLaw s) (flip x) =
      test (nullLaw n) (signs s) (reverseLaw s) x := by
    intro x
    have hq : signs s (flip x) = reverseLaw s x := by rw [signs_flip]; rfl
    simp only [test, avg, null_flip, hq, reverse_flip, add_comm]
  unfold miss
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ht, reverse_flip]

/-- with at most one non-fair coordinate, the two laws average to the null law -/
lemma fair_avg (s : Fin n → ℝ) (h : ∀ i j, i ≠ j → s i ≠ 1/2 → s j = 1/2) (x : Fin n → Bool) :
    signs s x + reverseLaw s x = 2 * nullLaw n x := by
  unfold reverseLaw nullLaw signs
  dsimp only
  by_cases h0 : ∃ i, s i ≠ 1/2
  · obtain ⟨i, hi⟩ := h0
    have hk : ∀ k ∈ Finset.univ.erase i, s k = 1/2 := by
      intro k hk
      exact h i k (Finset.ne_of_mem_erase hk).symm hi
    rw [← Finset.mul_prod_erase Finset.univ (fun k => coin (s k) (x k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => coin (1 - s k) (x k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun _ => coin (1/2) (x _)) (Finset.mem_univ i)]
    have e1 : ∏ k ∈ Finset.univ.erase i, coin (s k) (x k) =
        ∏ k ∈ Finset.univ.erase i, coin (1/2) (x k) :=
      Finset.prod_congr rfl fun k hk' => by rw [hk k hk']
    have e2 : ∏ k ∈ Finset.univ.erase i, coin (1 - s k) (x k) =
        ∏ k ∈ Finset.univ.erase i, coin (1/2) (x k) :=
      Finset.prod_congr rfl fun k hk' => by rw [hk k hk']; norm_num
    rw [e1, e2, coin_half]
    have := coin_add (s i) (x i)
    rw [← add_mul, this]; ring
  · have h0 : ∀ k, s k = 1/2 := fun k => by
      by_contra hk; exact h0 ⟨k, hk⟩
    have e1 : ∏ k, coin (s k) (x k) = ∏ k, coin (1/2) (x k) :=
      Finset.prod_congr rfl fun k _ => by rw [h0 k]
    have e2 : ∏ k, coin (1 - s k) (x k) = ∏ k, coin (1/2) (x k) :=
      Finset.prod_congr rfl fun k _ => by rw [h0 k]; norm_num
    rw [e1, e2]; ring

lemma part1 (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < orient a b ∧ orient a b < 1 ∧ orient b a = 1 - orient a b ∧
      (orient a b = 1/2 ↔ a = b) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have h1 : 0 < a * (1 - b) := mul_pos ha0 (by linarith)
  have h2 : 0 < b * (1 - a) := mul_pos hb0 (by linarith)
  have hD : 0 < a * (1 - b) + b * (1 - a) := by linarith
  unfold orient
  refine ⟨div_pos h1 hD, (div_lt_one hD).2 (by linarith), ?_, ?_⟩
  · have : b * (1 - a) + a * (1 - b) = a * (1 - b) + b * (1 - a) := by ring
    rw [this]; field_simp; ring
  · rw [div_eq_iff hD.ne']
    constructor
    · intro h; linarith
    · intro h; subst h; ring

lemma part2 {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    let p := nullLaw n
    let q := signs s
    let r := reverseLaw s
    (∑ x, q x = 1) ∧ (∀ x, 0 ≤ q x) ∧
    rule (test p q r) ∧ loss p q r (test p q r) = overlap p q r ∧
    (∀ f, rule f → overlap p q r ≤ loss p q r f) ∧
    (∀ i j, i ≠ j → |(2*s i-1)*(2*s j-1)| ≤ 2*(1-overlap p q r)) ∧
    (overlap p q r < 1 ↔ ∃ i j, i ≠ j ∧ s i ≠ 1/2 ∧ s j ≠ 1/2) := by
  intro p q r
  have hq1 : ∑ x, q x = 1 := signs_sum s
  have hr1 : ∑ x, r x = 1 := signs_sum _
  have hp1 : ∑ x, p x = 1 := signs_sum _
  have ha1 : ∑ x, avg q r x = 1 := by
    simp only [avg]
    rw [sum_div', Finset.sum_add_distrib, hq1, hr1]; norm_num
  -- TV bound
  have htv : ∀ i j, i ≠ j → |(2*s i-1)*(2*s j-1)| ≤ 2*(1-overlap p q r) := by
    intro i j hij
    have hb := tv_bound (avg q r) p (chi2 i j) ha1 hp1 (fun x => (chi2_abs i j x).le)
    have e : ∑ x, (avg q r x - p x) * chi2 i j x =
        (∑ x, q x * chi2 i j x + ∑ x, r x * chi2 i j x) / 2 - ∑ x, p x * chi2 i j x := by
      rw [Finset.sum_add_distrib.symm, ← sum_div', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [avg]; ring
    rw [e] at hb
    have eq : ∑ x, q x * chi2 i j x = (2*s i-1)*(2*s j-1) := signs_chi2 s hij
    have er : ∑ x, r x * chi2 i j x = (2*s i-1)*(2*s j-1) := by
      show ∑ x, signs (fun i => 1 - s i) x * chi2 i j x = _
      rw [signs_chi2 _ hij]; ring
    have ep : ∑ x, p x * chi2 i j x = 0 := by
      show ∑ x, signs (fun _ => 1/2) x * chi2 i j x = _
      rw [signs_chi2 _ hij]; ring
    rw [eq, er, ep] at hb
    simpa [overlap] using hb
  have htest : rule (test p q r) := by
    intro x; simp only [test]; split_ifs <;> norm_num
  refine ⟨hq1, signs_nonneg s hs, htest, ?_, ?_, htv, ?_⟩
  · -- loss of the test equals the overlap
    have hm : miss r (test p q r) = miss q (test p q r) := miss_sym s
    have hov : overlap p q r = reject p (test p q r) +
        (miss q (test p q r) + miss r (test p q r)) / 2 := by
      simp only [overlap, reject, miss]
      rw [← Finset.sum_add_distrib, ← sum_div', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [test]
      split_ifs with h
      · rw [min_eq_left h.le]; ring
      · rw [min_eq_right (not_lt.1 h)]; simp only [avg]; ring
    rw [hov, loss, hm, max_self]; ring
  · intro f hf
    have h1 : overlap p q r ≤ reject p f + (miss q f + miss r f) / 2 := by
      simp only [overlap, reject, miss]
      rw [← Finset.sum_add_distrib, ← sum_div', ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have m1 := min_le_left (p x) (avg q r x)
      have m2 := min_le_right (p x) (avg q r x)
      have f0 := (hf x).1
      have f1 := (hf x).2
      have : p x * f x + (q x * (1 - f x) + r x * (1 - f x)) / 2 - min (p x) (avg q r x) =
          (p x - min (p x) (avg q r x)) * f x +
            (avg q r x - min (p x) (avg q r x)) * (1 - f x) := by
        simp only [avg]; ring
      nlinarith [mul_nonneg (sub_nonneg.2 m1) f0, mul_nonneg (sub_nonneg.2 m2) (sub_nonneg.2 f1)]
    have h2 : (miss q f + miss r f) / 2 ≤ max (miss q f) (miss r f) := by
      have := le_max_left (miss q f) (miss r f)
      have := le_max_right (miss q f) (miss r f)
      linarith
    simp only [loss]; linarith
  · constructor
    · intro hlt
      by_contra hne
      have hfair : ∀ i j, i ≠ j → s i ≠ 1/2 → s j = 1/2 := by
        intro i j hij hi
        by_contra hj
        exact hne ⟨i, j, hij, hi, hj⟩
      have havg : ∀ x, avg q r x = p x := by
        intro x
        have := fair_avg s hfair x
        simp only [avg]; show (signs s x + reverseLaw s x) / 2 = nullLaw n x
        rw [this]; ring
      have : overlap p q r = 1 := by
        simp only [overlap, havg, min_self]; exact hp1
      linarith
    · rintro ⟨i, j, hij, hi, hj⟩
      have := htv i j hij
      have hi' : 2 * s i - 1 ≠ 0 := by intro h; apply hi; linarith
      have hj' : 2 * s j - 1 ≠ 0 := by intro h; apply hj; linarith
      have hpos : 0 < |(2*s i-1)*(2*s j-1)| := abs_pos.2 (mul_ne_zero hi' hj')
      linarith

lemma part3 {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hb : ∀ i, 0 < b i ∧ b i < 1) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let s := fun i => orient (a i) (b i)
    (∃ f, rule f ∧ reject (nullLaw n) f ≤ α ∧ α < reject (signs s) f ∧
      α < reject (reverseLaw s) f) ↔ ∃ i j, i ≠ j ∧ a i ≠ b i ∧ a j ≠ b j := by
  intro s
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i =>
    ⟨(part1 _ _ (ha i) (hb i)).1.le, (part1 _ _ (ha i) (hb i)).2.1.le⟩
  have hhalf : ∀ i, s i = 1/2 ↔ a i = b i := fun i => (part1 _ _ (ha i) (hb i)).2.2.2
  constructor
  · rintro ⟨f, _, hp, hq, hr⟩
    by_contra hne
    have hfair : ∀ i j, i ≠ j → s i ≠ 1/2 → s j = 1/2 := by
      intro i j hij hi
      rw [hhalf]
      by_contra hj
      exact hne ⟨i, j, hij, fun h => hi ((hhalf i).2 h), hj⟩
    have : reject (signs s) f + reject (reverseLaw s) f = 2 * reject (nullLaw n) f := by
      simp only [reject, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← add_mul, fair_avg s hfair x]; ring
    linarith
  · rintro ⟨i, j, hij, hi, hj⟩
    have hi' : 2 * s i - 1 ≠ 0 := by
      intro h; apply hi; rw [← hhalf]; linarith
    have hj' : 2 * s j - 1 ≠ 0 := by
      intro h; apply hj; rw [← hhalf]; linarith
    set c := (2 * s i - 1) * (2 * s j - 1) with hc
    have hc0 : c ≠ 0 := mul_ne_zero hi' hj'
    set δ := min α (1 - α) with hδ
    have hδ0 : 0 < δ := lt_min hα0 (by linarith)
    set d : ℝ := if 0 < c then δ else -δ with hd
    have hdabs : |d| = δ := by
      rw [hd]; split_ifs <;> simp [abs_of_pos hδ0]
    have hdc : 0 < d * c := by
      rw [hd]; split_ifs with h
      · exact mul_pos hδ0 h
      · have : c < 0 := lt_of_le_of_ne (not_lt.1 h) hc0
        nlinarith
    refine ⟨fun x => α + d * chi2 i j x, ?_, ?_, ?_, ?_⟩
    · intro x
      have h1 : |d * chi2 i j x| = δ := by rw [abs_mul, chi2_abs, hdabs, mul_one]
      have h2 := abs_le.1 h1.le
      have h3 : δ ≤ α := min_le_left _ _
      have h4 : δ ≤ 1 - α := min_le_right _ _
      constructor <;> linarith [h2.1, h2.2]
    · have : reject (nullLaw n) (fun x => α + d * chi2 i j x) = α := by
        simp only [reject, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have e1 : ∑ x, nullLaw n x = 1 := signs_sum _
        have e2 : ∑ x, nullLaw n x * (d * chi2 i j x) = 0 := by
          have e := signs_chi2 (fun _ => (1:ℝ)/2) hij
          have e' : ∑ x, nullLaw n x * (d * chi2 i j x) =
              d * ∑ x, signs (fun _ => (1:ℝ)/2) x * chi2 i j x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [nullLaw]; ring
          rw [e', e]; ring
        rw [e1, e2]; ring
      rw [this]
    · have : reject (signs s) (fun x => α + d * chi2 i j x) = α + d * c := by
        simp only [reject, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, signs_sum]
        have : ∑ x, signs s x * (d * chi2 i j x) = d * c := by
          rw [hc, ← signs_chi2 s hij, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        rw [this]; ring
      rw [this]; linarith
    · have : reject (reverseLaw s) (fun x => α + d * chi2 i j x) = α + d * c := by
        simp only [reject, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have e1 : ∑ x, reverseLaw s x = 1 := signs_sum _
        have : ∑ x, reverseLaw s x * (d * chi2 i j x) = d * c := by
          have e := signs_chi2 (fun k => 1 - s k) hij
          have : c = (2 * (1 - s i) - 1) * (2 * (1 - s j) - 1) := by rw [hc]; ring
          rw [this, ← e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [reverseLaw]; ring
        rw [e1, this]; ring
      rw [this]; linarith

end BR0104

open BR0104 in
theorem BR.solution : Boundless.Curated.CS_H_CI_0104.OpenProblem :=
  ⟨fun a b ha hb => part1 a b ha hb, fun s hs => part2 s hs,
    fun a b ha hb α h0 h1 => part3 a b ha hb α h0 h1⟩
