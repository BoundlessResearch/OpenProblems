import Boundless.Problems.Curated.TwoBalancedPermutationSequences
import Mathlib
open Boundless.Problems.Curated.TwoBalancedPermutationSequences

namespace CSJMECH0102

/-- Number of days `d < t` on which player `i` gets an item of 0-based rank at most `v`. -/
def cnt {n : Nat} (seq : Fin n → Fin n → Fin n) (i : Fin n) (t v : Nat) : Nat :=
  (Finset.univ.filter (fun d : Fin n => d.val < t ∧ (seq d i).val ≤ v)).card

theorem cnt_mono {n : Nat} (seq : Fin n → Fin n → Fin n) (i : Fin n) (t : Nat) {v w : Nat}
    (h : v ≤ w) : cnt seq i t v ≤ cnt seq i t w := by
  unfold cnt
  apply Finset.card_le_card
  intro d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hd
  exact ⟨hd.1, le_trans hd.2 h⟩

/-- Deficit form of 2-balancedness: `t (v+1) ≤ n (cnt + 2)`, i.e. the deficit
`t(v+1)/n - cnt` is at most `2` at every grid point. -/
theorem deficit_le_two {n : Nat} (seq : Fin n → Fin n → Fin n) (h : IsTwoBalanced seq)
    (i : Fin n) (t v : Nat) (ht1 : 1 ≤ t) (htn : t ≤ n) (hv : v < n) :
    t * (v + 1) ≤ n * (cnt seq i t v + 2) := by
  have hn : 0 < n := by omega
  -- q = ceil (t (v+1) / n)
  set q := (t * (v + 1) + n - 1) / n with hq
  have hq1 : t * (v + 1) ≤ n * q := by
    have := Nat.lt_mul_div_succ (t * (v + 1) + n - 1) hn
    have h2 := Nat.div_add_mod (t * (v + 1) + n - 1) n
    have h3 := Nat.mod_lt (t * (v + 1) + n - 1) hn
    rw [← hq] at h2
    generalize n * q = A at h2 ⊢
    omega
  have hq2 : n * (q - 1) < t * (v + 1) := by
    have h2 := Nat.div_mul_le_self (t * (v + 1) + n - 1) n
    rw [← hq] at h2
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0]; simp; positivity
    · have : n * (q - 1) + n = n * q := by
        rw [← Nat.mul_succ]; congr 1; omega
      have : q * n = n * q := Nat.mul_comm _ _
      omega
  by_cases hq3 : q ≤ 2
  · have : n * q ≤ n * (cnt seq i t v + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  · -- j = q - 2 ≥ 1
    have hqt : q ≤ t + 1 := by
      by_contra hc
      have : n * t < n * (q - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hn
      have : t * (v + 1) ≤ t * n := Nat.mul_le_mul_left _ (by omega)
      have : t * n = n * t := Nat.mul_comm _ _
      omega
    have hthr : (q - 2 + 1) * n / t ≤ v := by
      have e : q - 2 + 1 = q - 1 := by omega
      rw [e, Nat.div_le_iff_le_mul_add_pred (by omega)]
      have h3 : (q - 1) * n < t * v + t := by
        calc (q - 1) * n = n * (q - 1) := Nat.mul_comm _ _
          _ < t * (v + 1) := hq2
          _ = t * v + t := by ring
      have h4 : (q - 1) * n < v * t + t := by rw [Nat.mul_comm v t]; exact h3
      omega
    have hj := h.2 i t (q - 2) ht1 htn (by omega) (by omega)
    have hc : q - 2 ≤ cnt seq i t v := le_trans hj (cnt_mono seq i t hthr)
    have : n * q ≤ n * (cnt seq i t v + 2) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Zero-sum identity: on each day the ranks form a permutation, so summed over players the
counts equal `t (v+1)` exactly (for `t ≤ n`, `v < n`). -/
theorem sum_cnt {n : Nat} (seq : Fin n → Fin n → Fin n) (hb : ∀ d, Function.Bijective (seq d))
    (t v : Nat) (hv : v < n) :
    ∑ i, cnt seq i t v = (Finset.univ.filter (fun d : Fin n => d.val < t)).card * (v + 1) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.val < t
  · simp only [hd, true_and, ite_true, one_mul]
    rw [← Finset.card_filter]
    have h1 : (Finset.univ.filter (fun i : Fin n => (seq d i).val ≤ v)).card
        = (Finset.univ.filter (fun r : Fin n => r.val ≤ v)).card := by
      apply Finset.card_bij (fun i _ => seq d i)
      · intro i hi; simpa using hi
      · intro a _ b _ hab; exact (hb d).1 hab
      · intro r hr
        obtain ⟨i, rfl⟩ := (hb d).2 r
        exact ⟨i, by simpa using hr, rfl⟩
    rw [h1]
    have h2 : (Finset.univ.filter (fun r : Fin n => r.val ≤ v)) = Finset.Iic ⟨v, hv⟩ := by
      ext r; simp [Fin.le_def]
    rw [h2, Fin.card_Iic]
  · simp [hd]

end CSJMECH0102

noncomputable section

namespace CSJMECH0102.Disc

open Finset

/-- Haar sign of bit `b` of `x`. -/
def hb (x b : ℕ) : ℝ := if (x / 2 ^ b) % 2 = 0 then 1 else -1

lemma hb_abs (x b : ℕ) : |hb x b| = 1 := by
  unfold hb; split_ifs <;> simp

/-- 1D Riesz product with levels (bits) `0 .. p-1`. -/
def g (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | p + 1, s => (1 + c p (s / 2 ^ (p + 1)) * hb s p / 2) * g c p s

lemma hb_add_mul (a s b k : ℕ) (hbk : b < k) : hb (a * 2 ^ k + s) b = hb s b := by
  obtain ⟨e, rfl⟩ : ∃ e, k = b + 1 + e := ⟨k - b - 1, by omega⟩
  have h1 : a * 2 ^ (b + 1 + e) + s = s + 2 ^ b * (2 * (a * 2 ^ e)) := by ring
  unfold hb
  rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma hb_lt (s b : ℕ) (hs : s < 2 ^ b) : hb s b = 1 := by
  unfold hb; rw [Nat.div_eq_of_lt hs]; simp

lemma hb_high (s b : ℕ) (hs : s < 2 ^ b) : hb (2 ^ b + s) b = -1 := by
  unfold hb
  have : (2 ^ b + s) / 2 ^ b = 1 := by
    rw [show 2 ^ b + s = s + 2 ^ b * 1 by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hs]
  rw [this]; simp

lemma div_block (a s k : ℕ) (hs : s < 2 ^ k) : (a * 2 ^ k + s) / 2 ^ k = a := by
  rw [show a * 2 ^ k + s = s + 2 ^ k * a by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hs, zero_add]

lemma sum_halves (F : ℕ → ℝ) (p : ℕ) :
    ∑ s ∈ range (2 ^ (p + 1)), F s = ∑ s ∈ range (2 ^ p), F s + ∑ s ∈ range (2 ^ p), F (2 ^ p + s) := by
  rw [pow_succ, mul_two, sum_range_add]

lemma sum_block (F : ℕ → ℝ) (A B : ℕ) :
    ∑ t ∈ range (A * B), F t = ∑ α ∈ range A, ∑ s ∈ range B, F (α * B + s) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma g_nonneg (c : ℕ → ℕ → ℝ) (hc : ∀ j x, |c j x| ≤ 1) (p s : ℕ) : 0 ≤ g c p s := by
  induction p with
  | zero => simp [g]
  | succ p ih =>
    simp only [g]
    apply mul_nonneg _ ih
    have h1 := hc p (s / 2 ^ (p + 1))
    have h2 := hb_abs s p
    have : |c p (s / 2 ^ (p + 1)) * hb s p| ≤ 1 := by rw [abs_mul, h2, mul_one]; exact h1
    have := (abs_le.mp this).1
    linarith

lemma g_congr (c c' : ℕ → ℕ → ℝ) (p : ℕ) (h : ∀ j < p, c j = c' j) (s : ℕ) :
    g c p s = g c' p s := by
  induction p with
  | zero => simp [g]
  | succ p ih =>
    simp only [g]
    rw [h p (by omega), ih (fun j hj => h j (by omega))]

lemma g_succ_block (c : ℕ → ℕ → ℝ) (p a s : ℕ) (hs : s < 2 ^ (p + 1)) :
    g c (p + 1) (a * 2 ^ (p + 1) + s) = (1 + c p a * hb s p / 2) * g c p (a * 2 ^ (p + 1) + s) := by
  simp only [g]
  rw [div_block a s (p + 1) hs, hb_add_mul a s p (p + 1) (by omega)]

/-- Core 1D lemma: mass and first moment of the 1D Riesz product on an aligned block. -/
lemma core (p : ℕ) : ∀ (c : ℕ → ℕ → ℝ), (∀ j x, |c j x| ≤ 1) → ∀ a : ℕ,
    (∑ s ∈ range (2 ^ p), g c p (a * 2 ^ p + s) = (2:ℝ) ^ p) ∧
    |2 * ∑ s ∈ range (2 ^ p), (s:ℝ) * g c p (a * 2 ^ p + s) - (2:ℝ) ^ p * ((2:ℝ) ^ p - 1)|
      ≤ ((2:ℝ) ^ p) ^ 2 / 2 := by
  induction p with
  | zero =>
    intro c _ a
    simp [g]
  | succ p ih =>
    intro c hc a
    set X : ℝ := (2:ℝ) ^ p with hX
    set y : ℝ := c p a / 2 with hy
    have hy1 : |y| ≤ 1 / 2 := by
      rw [hy, abs_div]; have := hc p a; norm_num; linarith
    obtain ⟨hL0, hL1⟩ := ih c hc (2 * a)
    obtain ⟨hR0, hR1⟩ := ih c hc (2 * a + 1)
    have eL : ∀ s ∈ range (2 ^ p), g c (p + 1) (a * 2 ^ (p + 1) + s)
        = (1 + y) * g c p (2 * a * 2 ^ p + s) := by
      intro s hs
      rw [mem_range] at hs
      rw [g_succ_block c p a s (by rw [pow_succ]; omega), hb_lt s p hs]
      rw [show a * 2 ^ (p + 1) + s = 2 * a * 2 ^ p + s by ring, hy]; ring
    have eR : ∀ s ∈ range (2 ^ p), g c (p + 1) (a * 2 ^ (p + 1) + (2 ^ p + s))
        = (1 - y) * g c p ((2 * a + 1) * 2 ^ p + s) := by
      intro s hs
      rw [mem_range] at hs
      rw [g_succ_block c p a (2 ^ p + s) (by rw [pow_succ]; omega), hb_high s p hs]
      rw [show a * 2 ^ (p + 1) + (2 ^ p + s) = (2 * a + 1) * 2 ^ p + s by ring, hy]; ring
    have h0 : ∑ s ∈ range (2 ^ (p + 1)), g c (p + 1) (a * 2 ^ (p + 1) + s)
        = (1 + y) * ∑ s ∈ range (2 ^ p), g c p (2 * a * 2 ^ p + s)
          + (1 - y) * ∑ s ∈ range (2 ^ p), g c p ((2 * a + 1) * 2 ^ p + s) := by
      rw [sum_halves, sum_congr rfl eL, sum_congr rfl eR, ← mul_sum, ← mul_sum]
    have eA : ∀ s ∈ range (2 ^ p), (s:ℝ) * g c (p + 1) (a * 2 ^ (p + 1) + s)
        = (1 + y) * ((s:ℝ) * g c p (2 * a * 2 ^ p + s)) := by
      intro s hs; rw [eL s hs]; ring
    have eB : ∀ s ∈ range (2 ^ p), ((2 ^ p + s : ℕ) : ℝ) * g c (p + 1) (a * 2 ^ (p + 1) + (2 ^ p + s))
        = (1 - y) * X * g c p ((2 * a + 1) * 2 ^ p + s)
          + (1 - y) * ((s:ℝ) * g c p ((2 * a + 1) * 2 ^ p + s)) := by
      intro s hs; rw [eR s hs, hX]; push_cast; ring
    have h1 : ∑ s ∈ range (2 ^ (p + 1)), (s:ℝ) * g c (p + 1) (a * 2 ^ (p + 1) + s)
        = (1 + y) * ∑ s ∈ range (2 ^ p), (s:ℝ) * g c p (2 * a * 2 ^ p + s)
          + ((1 - y) * X * ∑ s ∈ range (2 ^ p), g c p ((2 * a + 1) * 2 ^ p + s)
          + (1 - y) * ∑ s ∈ range (2 ^ p), (s:ℝ) * g c p ((2 * a + 1) * 2 ^ p + s)) := by
      rw [sum_halves, sum_congr rfl eA, sum_congr rfl eB, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum]
    have hpow : (2:ℝ) ^ (p + 1) = 2 * X := by rw [hX, pow_succ]; ring
    rw [h0, h1, hpow, hL0, hR0]
    refine ⟨by ring, ?_⟩
    generalize ∑ s ∈ range (2 ^ p), (s:ℝ) * g c p (2 * a * 2 ^ p + s) = SL1 at hL1 ⊢
    generalize ∑ s ∈ range (2 ^ p), (s:ℝ) * g c p ((2 * a + 1) * 2 ^ p + s) = SR1 at hR1 ⊢
    have hy2 := abs_le.mp hy1
    have hl := abs_le.mp hL1
    have hr := abs_le.mp hR1
    have hX0 : 0 ≤ X := by positivity
    have k1 : 0 ≤ (1 + y) * (X ^ 2 / 2 - (2 * SL1 - X * (X - 1))) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (1 + y) * ((2 * SL1 - X * (X - 1)) + X ^ 2 / 2) := mul_nonneg (by linarith) (by linarith)
    have k3 : 0 ≤ (1 - y) * (X ^ 2 / 2 - (2 * SR1 - X * (X - 1))) := mul_nonneg (by linarith) (by linarith)
    have k4 : 0 ≤ (1 - y) * ((2 * SR1 - X * (X - 1)) + X ^ 2 / 2) := mul_nonneg (by linarith) (by linarith)
    have k5 : 0 ≤ (1 / 2 - y) * X ^ 2 := mul_nonneg (by linarith) (by positivity)
    have k6 : 0 ≤ (1 / 2 + y) * X ^ 2 := mul_nonneg (by linarith) (by positivity)
    rw [abs_le]; constructor <;> linarith

/-- (T1),(T2): Haar-weighted mass and moment on a block of length `2^(ℓ+1)`. -/
lemma T12 (c : ℕ → ℕ → ℝ) (hc : ∀ j x, |c j x| ≤ 1) (ℓ a : ℕ) :
    ∑ s ∈ range (2 ^ (ℓ + 1)), hb s ℓ * g c ℓ (a * 2 ^ (ℓ + 1) + s) = 0 ∧
    ∑ s ∈ range (2 ^ (ℓ + 1)), (s:ℝ) * hb s ℓ * g c ℓ (a * 2 ^ (ℓ + 1) + s) ≤ -((2:ℝ) ^ ℓ) ^ 2 / 2 := by
  obtain ⟨hL0, hL1⟩ := core ℓ c hc (2 * a)
  obtain ⟨hR0, hR1⟩ := core ℓ c hc (2 * a + 1)
  have eL : ∀ s ∈ range (2 ^ ℓ), a * 2 ^ (ℓ + 1) + s = 2 * a * 2 ^ ℓ + s := by intros; ring
  have eR : ∀ s ∈ range (2 ^ ℓ), a * 2 ^ (ℓ + 1) + (2 ^ ℓ + s) = (2 * a + 1) * 2 ^ ℓ + s := by
    intros; ring
  constructor
  · rw [sum_halves]
    have A : ∑ s ∈ range (2 ^ ℓ), hb s ℓ * g c ℓ (a * 2 ^ (ℓ + 1) + s)
        = ∑ s ∈ range (2 ^ ℓ), g c ℓ (2 * a * 2 ^ ℓ + s) := by
      apply sum_congr rfl; intro s hs; rw [hb_lt s ℓ (mem_range.mp hs), eL s hs, one_mul]
    have B : ∑ s ∈ range (2 ^ ℓ), hb (2 ^ ℓ + s) ℓ * g c ℓ (a * 2 ^ (ℓ + 1) + (2 ^ ℓ + s))
        = -∑ s ∈ range (2 ^ ℓ), g c ℓ ((2 * a + 1) * 2 ^ ℓ + s) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl; intro s hs; rw [hb_high s ℓ (mem_range.mp hs), eR s hs]; ring
    rw [A, B, hL0, hR0]; ring
  · rw [sum_halves]
    have A : ∑ s ∈ range (2 ^ ℓ), (s:ℝ) * hb s ℓ * g c ℓ (a * 2 ^ (ℓ + 1) + s)
        = ∑ s ∈ range (2 ^ ℓ), (s:ℝ) * g c ℓ (2 * a * 2 ^ ℓ + s) := by
      apply sum_congr rfl; intro s hs; rw [hb_lt s ℓ (mem_range.mp hs), eL s hs, mul_one]
    have B : ∑ s ∈ range (2 ^ ℓ), ((2 ^ ℓ + s : ℕ) : ℝ) * hb (2 ^ ℓ + s) ℓ
          * g c ℓ (a * 2 ^ (ℓ + 1) + (2 ^ ℓ + s))
        = -((2:ℝ) ^ ℓ * ∑ s ∈ range (2 ^ ℓ), g c ℓ ((2 * a + 1) * 2 ^ ℓ + s)
            + ∑ s ∈ range (2 ^ ℓ), (s:ℝ) * g c ℓ ((2 * a + 1) * 2 ^ ℓ + s)) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
      apply sum_congr rfl; intro s hs; rw [hb_high s ℓ (mem_range.mp hs), eR s hs]; push_cast; ring
    rw [A, B, hR0]
    have hl := abs_le.mp hL1
    have hr := abs_le.mp hR1
    linarith

/-- (U1),(U2). -/
lemma U12 (q : ℕ) :
    ∑ w ∈ range (2 ^ (q + 1)), hb w q = 0 ∧
    ∑ w ∈ range (2 ^ (q + 1)), (w:ℝ) * hb w q = -((2:ℝ) ^ q) ^ 2 := by
  constructor
  · rw [sum_halves]
    rw [sum_congr rfl (fun s hs => hb_lt s q (mem_range.mp hs)),
      sum_congr rfl (fun s hs => hb_high s q (mem_range.mp hs))]
    simp
  · have eA : ∀ s ∈ range (2 ^ q), (s:ℝ) * hb s q = s := by
      intro s hs; rw [hb_lt s q (mem_range.mp hs), mul_one]
    have eB : ∀ s ∈ range (2 ^ q), ((2 ^ q + s : ℕ) : ℝ) * hb (2 ^ q + s) q = -((2:ℝ) ^ q + s) := by
      intro s hs; rw [hb_high s q (mem_range.mp hs)]; push_cast; ring
    rw [sum_halves, sum_congr rfl eA, sum_congr rfl eB, sum_neg_distrib, sum_add_distrib, sum_const,
      card_range, nsmul_eq_mul]
    push_cast; ring

end CSJMECH0102.Disc

namespace CSJMECH0102.Disc

open Finset

lemma my_if_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

lemma my_if_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- Level-`ℓ` rectangle `(α, β)` (width `2^(ℓ+1)`, height `2^(P-ℓ)`) contains no point
`(d, r d)` with `d < 2^(P+2)`. -/
def emptyR (P : ℕ) (r : ℕ → ℕ) (ℓ α β : ℕ) : Prop :=
  ∀ d, d < 2 ^ (P + 2) → ¬ (d / 2 ^ (ℓ + 1) = α ∧ r d / 2 ^ (P - ℓ) = β)

instance (P : ℕ) (r : ℕ → ℕ) (ℓ α β : ℕ) : Decidable (emptyR P r ℓ α β) := by
  unfold emptyR; infer_instance

/-- Coefficient of level `ℓ` seen from row `u`, as a function of the `t`-block index `x`. -/
def cc (P : ℕ) (r : ℕ → ℕ) (u ℓ x : ℕ) : ℝ :=
  if emptyR P r ℓ x (u / 2 ^ (P - ℓ)) then hb u (P - 1 - ℓ) else 0

/-- The level-`ℓ` Roth function. -/
def ff (P : ℕ) (r : ℕ → ℕ) (ℓ t u : ℕ) : ℝ := cc P r u ℓ (t / 2 ^ (ℓ + 1)) * hb t ℓ

/-- Riesz product of levels `0 .. p-1`. -/
def GG (P : ℕ) (r : ℕ → ℕ) (p t u : ℕ) : ℝ := g (cc P r u) p t

/-- Scaled local discrepancy `t u - N · #{d < N : d < t, r d < u}`. -/
def EE (P : ℕ) (r : ℕ → ℕ) (t u : ℕ) : ℝ :=
  (t:ℝ) * u - (2:ℝ) ^ (P + 2) *
    ∑ d ∈ range (2 ^ (P + 2)), (if d < t then (1:ℝ) else 0) * (if r d < u then (1:ℝ) else 0)

lemma cc_abs (P : ℕ) (r : ℕ → ℕ) (u : ℕ) : ∀ j x, |cc P r u j x| ≤ 1 := by
  intro j x; unfold cc; split_ifs <;> simp [hb_abs]

lemma GG_succ (P : ℕ) (r : ℕ → ℕ) (p t u : ℕ) :
    GG P r (p + 1) t u = GG P r p t u + ff P r p t u * GG P r p t u / 2 := by
  simp only [GG, ff, g]; ring

lemma GG_nonneg (P : ℕ) (r : ℕ → ℕ) (p t u : ℕ) : 0 ≤ GG P r p t u :=
  g_nonneg _ (cc_abs P r u) p t

lemma div_pow_mono (u u' a b : ℕ) (h : u / 2 ^ a = u' / 2 ^ a) (hab : a ≤ b) :
    u / 2 ^ b = u' / 2 ^ b := by
  obtain ⟨e, rfl⟩ : ∃ e, b = a + e := ⟨b - a, by omega⟩
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

lemma hb_congr (u u' b : ℕ) (h : u / 2 ^ b = u' / 2 ^ b) : hb u b = hb u' b := by
  unfold hb; rw [h]

/-- `GG ℓ` is constant on the `u`-blocks of level `ℓ`. -/
lemma GG_loc (P : ℕ) (r : ℕ → ℕ) (ℓ t u u' : ℕ) (hℓ : ℓ < P)
    (h : u / 2 ^ (P - ℓ) = u' / 2 ^ (P - ℓ)) : GG P r ℓ t u = GG P r ℓ t u' := by
  unfold GG
  apply g_congr
  intro j hj
  funext x
  unfold cc
  rw [div_pow_mono u u' (P - ℓ) (P - j) h (by omega),
    hb_congr u u' (P - 1 - j) (div_pow_mono u u' (P - ℓ) (P - 1 - j) h (by omega))]

lemma ff_block (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) (α β s w : ℕ)
    (hs : s < 2 ^ (ℓ + 1)) (hw : w < 2 ^ (q + 1)) :
    ff P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1) + w)
      = (if emptyR P r ℓ α β then hb w q else 0) * hb s ℓ := by
  have e1 : P - ℓ = q + 1 := by omega
  have e2 : P - 1 - ℓ = q := by omega
  unfold ff cc
  rw [e1, e2, div_block α s (ℓ + 1) hs, div_block β w (q + 1) hw, hb_add_mul α s ℓ (ℓ + 1) (by omega),
    hb_add_mul β w q (q + 1) (by omega)]

/-- Pointwise form of `ff * GG` on a level-`ℓ` rectangle. -/
lemma ffGG_block (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) (α β s w : ℕ)
    (hs : s < 2 ^ (ℓ + 1)) (hw : w < 2 ^ (q + 1)) :
    ff P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1) + w) * GG P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1) + w)
      = (if emptyR P r ℓ α β then (1:ℝ) else 0) *
          (hb s ℓ * g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s)) * hb w q := by
  have e1 : P - ℓ = q + 1 := by omega
  have hG : GG P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1) + w)
      = GG P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1)) :=
    GG_loc P r ℓ (α * 2 ^ (ℓ + 1) + s) (β * 2 ^ (q + 1) + w) (β * 2 ^ (q + 1)) (by omega)
      (by rw [e1, div_block β w (q + 1) hw, Nat.mul_div_cancel β (by positivity)])
  rw [ff_block P r ℓ q hq α β s w hs hw, hG]
  unfold GG
  split_ifs <;> ring

lemma sum_block2 (F : ℕ → ℕ → ℝ) (A B A' B' : ℕ) :
    ∑ t ∈ range (A * B), ∑ u ∈ range (A' * B'), F t u
      = ∑ α ∈ range A, ∑ s ∈ range B, ∑ β ∈ range A', ∑ w ∈ range B', F (α * B + s) (β * B' + w) := by
  rw [sum_block (fun t => ∑ u ∈ range (A' * B'), F t u)]
  apply sum_congr rfl; intro α _; apply sum_congr rfl; intro s _
  rw [sum_block]

/-- Factorization over level-`ℓ` rectangles. -/
lemma factor (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) (X Y : ℕ → ℝ) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), X t * Y u * (ff P r ℓ t u * GG P r ℓ t u)
      = ∑ α ∈ range (2 ^ (q + 2)), ∑ β ∈ range (2 ^ (ℓ + 2)),
          (if emptyR P r ℓ α β then (1:ℝ) else 0) *
          (∑ s ∈ range (2 ^ (ℓ + 1)), X (α * 2 ^ (ℓ + 1) + s) * hb s ℓ *
              g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s)) *
          (∑ w ∈ range (2 ^ (q + 1)), Y (β * 2 ^ (q + 1) + w) * hb w q) := by
  have hN1 : 2 ^ (q + 2) * 2 ^ (ℓ + 1) = 2 ^ (P + 2) := by rw [← pow_add]; congr 1; omega
  have hN2 : 2 ^ (ℓ + 2) * 2 ^ (q + 1) = 2 ^ (P + 2) := by rw [← pow_add]; congr 1; omega
  have h := sum_block2 (fun t u => X t * Y u * (ff P r ℓ t u * GG P r ℓ t u))
    (2 ^ (q + 2)) (2 ^ (ℓ + 1)) (2 ^ (ℓ + 2)) (2 ^ (q + 1))
  rw [hN1, hN2] at h
  refine h.trans ?_
  apply sum_congr rfl; intro α _
  rw [sum_comm]
  apply sum_congr rfl; intro β _
  rw [mul_assoc (if emptyR P r ℓ α β then (1:ℝ) else 0), sum_mul_sum, mul_sum]
  apply sum_congr rfl; intro s hs
  rw [mul_sum]
  apply sum_congr rfl; intro w hw
  rw [ffGG_block P r ℓ q hq α β s w (mem_range.mp hs) (mem_range.mp hw)]
  ring

end CSJMECH0102.Disc

namespace CSJMECH0102.Disc

open Finset

/-- (A') The Roth function times the Riesz product has total mass zero. -/
lemma mass_zero (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), ff P r ℓ t u * GG P r ℓ t u = 0 := by
  have := factor P r ℓ q hq (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  apply sum_eq_zero; intro α _; apply sum_eq_zero; intro β _
  rw [(U12 q).1, mul_zero]

lemma block_cases (x a B : ℕ) (h : x / B ≠ a) : x < a * B ∨ (a + 1) * B ≤ x := by
  by_contra hc
  push Not at hc
  exact h (Nat.div_eq_of_lt_le hc.1 hc.2)

/-- (P2) A single point contributes nothing at level `ℓ`. -/
lemma point_zero (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) (d : ℕ) (hd : d < 2 ^ (P + 2)) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
      (if d < t then (1:ℝ) else 0) * (if r d < u then (1:ℝ) else 0) * (ff P r ℓ t u * GG P r ℓ t u) = 0 := by
  refine (factor P r ℓ q hq (fun t => if d < t then (1:ℝ) else 0)
    (fun u => if r d < u then (1:ℝ) else 0)).trans ?_
  apply sum_eq_zero; intro α _; apply sum_eq_zero; intro β _
  by_cases he : emptyR P r ℓ α β
  · rw [my_if_pos he]
    have hn := he d hd
    by_cases hα : d / 2 ^ (ℓ + 1) = α
    · have hβ : r d / 2 ^ (q + 1) ≠ β := by
        intro hβ; apply hn; refine ⟨hα, ?_⟩; rw [show P - ℓ = q + 1 by omega]; exact hβ
      have : ∑ w ∈ range (2 ^ (q + 1)), (if r d < β * 2 ^ (q + 1) + w then (1:ℝ) else 0) * hb w q = 0 := by
        rcases block_cases _ _ _ hβ with h1 | h1
        · rw [sum_congr rfl (fun w _ => by rw [my_if_pos (by omega), one_mul])]; exact (U12 q).1
        · apply sum_eq_zero; intro w hw
          rw [mem_range] at hw
          rw [my_if_neg (by rw [Nat.succ_mul] at h1; omega), zero_mul]
      rw [this, mul_zero]
    · have : ∑ s ∈ range (2 ^ (ℓ + 1)), (if d < α * 2 ^ (ℓ + 1) + s then (1:ℝ) else 0) * hb s ℓ *
          g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s) = 0 := by
        rcases block_cases _ _ _ hα with h1 | h1
        · rw [sum_congr rfl (fun s _ => by rw [my_if_pos (by omega), one_mul])]
          exact (T12 _ (cc_abs P r _) ℓ α).1
        · apply sum_eq_zero; intro s hs
          rw [mem_range] at hs
          rw [my_if_neg (by rw [Nat.succ_mul] at h1; omega), zero_mul, zero_mul]
      rw [this, mul_zero, zero_mul]
  · rw [my_if_neg he, zero_mul, zero_mul]

end CSJMECH0102.Disc

namespace CSJMECH0102.Disc

open Finset

/-- (P1) The geometric part `t u` correlates positively with each empty rectangle. -/
lemma geo_bound (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) :
    (∑ α ∈ range (2 ^ (q + 2)), ∑ β ∈ range (2 ^ (ℓ + 2)), (if emptyR P r ℓ α β then (1:ℝ) else 0))
        * (((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ q) ^ 2 / 2)
      ≤ ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
          (t:ℝ) * (u:ℝ) * (ff P r ℓ t u * GG P r ℓ t u) := by
  refine le_of_le_of_eq ?_ (factor P r ℓ q hq (fun t => (t:ℝ)) (fun u => (u:ℝ))).symm
  rw [sum_mul]
  apply sum_le_sum; intro α _
  rw [sum_mul]
  apply sum_le_sum; intro β _
  obtain ⟨T1, T2⟩ := T12 (cc P r (β * 2 ^ (q + 1))) (cc_abs P r _) ℓ α
  obtain ⟨U1, U2⟩ := U12 q
  have hS : ∑ s ∈ range (2 ^ (ℓ + 1)), ((α * 2 ^ (ℓ + 1) + s : ℕ) : ℝ) * hb s ℓ *
        g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s)
      = ((α * 2 ^ (ℓ + 1) : ℕ) : ℝ) * ∑ s ∈ range (2 ^ (ℓ + 1)), hb s ℓ *
          g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s)
        + ∑ s ∈ range (2 ^ (ℓ + 1)), (s:ℝ) * hb s ℓ * g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s) := by
    rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro s _; push_cast; ring
  have hW : ∑ w ∈ range (2 ^ (q + 1)), ((β * 2 ^ (q + 1) + w : ℕ) : ℝ) * hb w q
      = ((β * 2 ^ (q + 1) : ℕ) : ℝ) * ∑ w ∈ range (2 ^ (q + 1)), hb w q
        + ∑ w ∈ range (2 ^ (q + 1)), (w:ℝ) * hb w q := by
    rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro w _; push_cast; ring
  rw [hS, hW, T1, U1, U2]
  simp only [mul_zero, zero_add]
  have he : 0 ≤ (if emptyR P r ℓ α β then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hpos : 0 ≤ ((2:ℝ) ^ q) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right T2 hpos
  have key : ((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ q) ^ 2 / 2 ≤
      (∑ s ∈ range (2 ^ (ℓ + 1)), (s:ℝ) * hb s ℓ * g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s))
        * -((2:ℝ) ^ q) ^ 2 := by linarith
  calc (if emptyR P r ℓ α β then (1:ℝ) else 0) * (((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ q) ^ 2 / 2)
      ≤ (if emptyR P r ℓ α β then (1:ℝ) else 0) *
        ((∑ s ∈ range (2 ^ (ℓ + 1)), (s:ℝ) * hb s ℓ * g (cc P r (β * 2 ^ (q + 1))) ℓ (α * 2 ^ (ℓ + 1) + s))
        * -((2:ℝ) ^ q) ^ 2) := mul_le_mul_of_nonneg_left key he
    _ = _ := by ring

/-- At least `N` of the `2N` level-`ℓ` rectangles are empty. -/
lemma count_empty (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) :
    (2:ℝ) ^ (P + 2) ≤
      ∑ α ∈ range (2 ^ (q + 2)), ∑ β ∈ range (2 ^ (ℓ + 2)), (if emptyR P r ℓ α β then (1:ℝ) else 0) := by
  have key : ∀ α β, (if emptyR P r ℓ α β then (1:ℝ) else 0)
      = 1 - (if ¬ emptyR P r ℓ α β then (1:ℝ) else 0) := by
    intro α β; by_cases h : emptyR P r ℓ α β <;> simp [h]
  simp_rw [key, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← sum_product (s := range (2 ^ (q + 2))) (t := range (2 ^ (ℓ + 2)))
    (f := fun x => if ¬ emptyR P r ℓ x.1 x.2 then (1:ℝ) else 0), sum_boole]
  have hsub : (range (2 ^ (q + 2)) ×ˢ range (2 ^ (ℓ + 2))).filter (fun x => ¬ emptyR P r ℓ x.1 x.2)
      ⊆ (range (2 ^ (P + 2))).image (fun d => (d / 2 ^ (ℓ + 1), r d / 2 ^ (P - ℓ))) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨_, hne⟩ := hx
    unfold emptyR at hne
    push Not at hne
    obtain ⟨d, hd, h1, h2⟩ := hne
    rw [mem_image]
    exact ⟨d, mem_range.mpr hd, Prod.ext h1 h2⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range] at hc
  have hc' : (((range (2 ^ (q + 2)) ×ˢ range (2 ^ (ℓ + 2))).filter
      (fun x => ¬ emptyR P r ℓ x.1 x.2)).card : ℝ) ≤ (2:ℝ) ^ (P + 2) := by exact_mod_cast hc
  have htot : ((2 ^ (ℓ + 2) : ℕ) : ℝ) * ((2 ^ (q + 2) : ℕ) : ℝ) = 2 * (2:ℝ) ^ (P + 2) := by
    push_cast; rw [hq]; ring
  linarith

/-- Per-level lower bound. -/
lemma level_bound (P : ℕ) (r : ℕ → ℕ) (ℓ q : ℕ) (hq : P = ℓ + 1 + q) :
    (2:ℝ) ^ (P + 2) * (((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ q) ^ 2 / 2) ≤
      ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
        EE P r t u * (ff P r ℓ t u * GG P r ℓ t u) := by
  have h1 : ∀ t u, EE P r t u * (ff P r ℓ t u * GG P r ℓ t u)
      = (t:ℝ) * (u:ℝ) * (ff P r ℓ t u * GG P r ℓ t u)
        - (2:ℝ) ^ (P + 2) * ∑ d ∈ range (2 ^ (P + 2)), (if d < t then (1:ℝ) else 0) *
            (if r d < u then (1:ℝ) else 0) * (ff P r ℓ t u * GG P r ℓ t u) := by
    intro t u; unfold EE; rw [sub_mul, mul_assoc _ (∑ d ∈ _, _), sum_mul]
  simp_rw [h1, sum_sub_distrib, ← mul_sum]
  have h2 : ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), ∑ d ∈ range (2 ^ (P + 2)),
      (if d < t then (1:ℝ) else 0) * (if r d < u then (1:ℝ) else 0) * (ff P r ℓ t u * GG P r ℓ t u) = 0 := by
    calc _ = ∑ t ∈ range (2 ^ (P + 2)), ∑ d ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
          (if d < t then (1:ℝ) else 0) * (if r d < u then (1:ℝ) else 0) * (ff P r ℓ t u * GG P r ℓ t u) :=
            sum_congr rfl (fun t _ => sum_comm)
      _ = ∑ d ∈ range (2 ^ (P + 2)), ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
          (if d < t then (1:ℝ) else 0) * (if r d < u then (1:ℝ) else 0) * (ff P r ℓ t u * GG P r ℓ t u) :=
            sum_comm
      _ = 0 := sum_eq_zero (fun d hd => point_zero P r ℓ q hq d (mem_range.mp hd))
  rw [h2, mul_zero, sub_zero]
  have hc := count_empty P r ℓ q hq
  have hg := geo_bound P r ℓ q hq
  have hpos : 0 ≤ ((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ q) ^ 2 / 2 := by positivity
  exact (mul_le_mul_of_nonneg_right hc hpos).trans hg

/-- Telescoping of the Riesz product. -/
lemma tele (P : ℕ) (r : ℕ → ℕ) (p : ℕ) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P r t u * GG P r p t u
      = ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P r t u
        + (∑ ℓ ∈ range p, ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
            EE P r t u * (ff P r ℓ t u * GG P r ℓ t u)) / 2 := by
  induction p with
  | zero => simp [GG, g]
  | succ p ih =>
    have h : ∀ t u, EE P r t u * GG P r (p + 1) t u
        = EE P r t u * GG P r p t u + EE P r t u * (ff P r p t u * GG P r p t u) / 2 := by
      intro t u; rw [GG_succ]; ring
    simp_rw [h, sum_add_distrib, ← sum_div]
    rw [ih, sum_range_succ]; ring

/-- Total mass of the Riesz product. -/
lemma mass (P : ℕ) (r : ℕ → ℕ) (p : ℕ) (hp : p ≤ P) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), GG P r p t u
      = (2:ℝ) ^ (P + 2) * (2:ℝ) ^ (P + 2) := by
  induction p with
  | zero => simp [GG, g]
  | succ p ih =>
    have h : ∀ t u, GG P r (p + 1) t u = GG P r p t u + ff P r p t u * GG P r p t u / 2 := by
      intro t u; rw [GG_succ]
    simp_rw [h, sum_add_distrib, ← sum_div]
    rw [ih (by omega), mass_zero P r p (P - 1 - p) (by omega)]; ring

/-- Theorem D (one-sided discrepancy bound). -/
theorem disc (P : ℕ) (r : ℕ → ℕ) (hP : 1 ≤ P)
    (hE : ∀ t < 2 ^ (P + 2), ∀ u < 2 ^ (P + 2), EE P r t u ≤ 2 * (2:ℝ) ^ (P + 2)) :
    ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P r t u
        + P * ((2:ℝ) ^ (P + 2) * (((2:ℝ) ^ (P - 1)) ^ 2 / 2)) / 2
      ≤ 2 * (2:ℝ) ^ (P + 2) * ((2:ℝ) ^ (P + 2) * (2:ℝ) ^ (P + 2)) := by
  have hlow : ∀ ℓ ∈ range P, (2:ℝ) ^ (P + 2) * (((2:ℝ) ^ (P - 1)) ^ 2 / 2) ≤
      ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)),
        EE P r t u * (ff P r ℓ t u * GG P r ℓ t u) := by
    intro ℓ hℓ
    rw [mem_range] at hℓ
    have := level_bound P r ℓ (P - 1 - ℓ) (by omega)
    have e : ((2:ℝ) ^ ℓ) ^ 2 * ((2:ℝ) ^ (P - 1 - ℓ)) ^ 2 = ((2:ℝ) ^ (P - 1)) ^ 2 := by
      rw [← mul_pow, ← pow_add]; congr 2; omega
    rw [e] at this
    exact this
  have hsum := sum_le_sum hlow
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hup : ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P r t u * GG P r P t u
      ≤ ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), 2 * (2:ℝ) ^ (P + 2) * GG P r P t u := by
    apply sum_le_sum; intro t ht; apply sum_le_sum; intro u hu
    exact mul_le_mul_of_nonneg_right (hE t (mem_range.mp ht) u (mem_range.mp hu)) (GG_nonneg P r P t u)
  simp_rw [← mul_sum] at hup
  rw [mass P r P le_rfl, tele] at hup
  linarith

end CSJMECH0102.Disc

end

namespace CSJMECH0102

open Finset Disc

/-- Player `i`'s ranks as a function on `ℕ`. -/
def rk {n : ℕ} (seq : Fin n → Fin n → Fin n) (i : Fin n) (d : ℕ) : ℕ :=
  if h : d < n then (seq ⟨d, h⟩ i).val else 0

lemma count_eq {n : ℕ} (seq : Fin n → Fin n → Fin n) (i : Fin n) (t u : ℕ) :
    ∑ d ∈ range n, (if d < t then (1:ℝ) else 0) * (if rk seq i d < u then (1:ℝ) else 0)
      = ((univ.filter (fun d : Fin n => d.val < t ∧ (seq d i).val < u)).card : ℝ) := by
  rw [← sum_boole, ← Fin.sum_univ_eq_sum_range
    (fun d => (if d < t then (1:ℝ) else 0) * (if rk seq i d < u then (1:ℝ) else 0))]
  apply sum_congr rfl; intro d _
  have : rk seq i d.val = (seq d i).val := by simp [rk, d.isLt]
  show (if (d:ℕ) < t then (1:ℝ) else 0) * (if rk seq i d < u then (1:ℝ) else 0) = _
  rw [this]
  by_cases h1 : d.val < t <;> by_cases h2 : (seq d i).val < u <;> simp [h1, h2]

lemma sum_ind_lt (N u : ℕ) (hu : u ≤ N) :
    ∑ j ∈ range N, (if j < u then (1:ℝ) else 0) = u := by
  rw [sum_boole]
  have : (range N).filter (fun j => j < u) = range u := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

lemma EE_le (P : ℕ) (seq : Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2)))
    (h : IsTwoBalanced seq) (i : Fin (2 ^ (P + 2))) (t u : ℕ)
    (ht : t < 2 ^ (P + 2)) (hu : u < 2 ^ (P + 2)) :
    EE P (rk seq i) t u ≤ 2 * (2:ℝ) ^ (P + 2) := by
  unfold EE
  rw [count_eq]
  have hN : (0:ℝ) ≤ (2:ℝ) ^ (P + 2) := by positivity
  by_cases ht0 : t = 0
  · have : univ.filter (fun d : Fin (2 ^ (P + 2)) => d.val < t ∧ (seq d i).val < u) = ∅ := by
      ext d; simp [ht0]
    rw [this, ht0]
    simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero, sub_zero]; positivity
  by_cases hu0 : u = 0
  · have : univ.filter (fun d : Fin (2 ^ (P + 2)) => d.val < t ∧ (seq d i).val < u) = ∅ := by
      ext d; simp [hu0]
    rw [this, hu0]
    simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero]; positivity
  have hd := deficit_le_two seq h i t (u - 1) (by omega) ht.le (by omega)
  have hc : cnt seq i t (u - 1) = (univ.filter (fun d : Fin (2 ^ (P + 2)) => d.val < t ∧ (seq d i).val < u)).card := by
    unfold cnt; congr 1; apply filter_congr; intro d _; omega
  rw [hc, show u - 1 + 1 = u by omega] at hd
  have hd' : (t:ℝ) * u ≤ (2:ℝ) ^ (P + 2) *
      (((univ.filter (fun d : Fin (2 ^ (P + 2)) => d.val < t ∧ (seq d i).val < u)).card : ℝ) + 2) := by
    exact_mod_cast hd
  linarith

lemma zero_sum (P : ℕ) (seq : Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2)))
    (hb : ∀ d, Function.Bijective (seq d)) (t u : ℕ)
    (ht : t ≤ 2 ^ (P + 2)) (hu : u ≤ 2 ^ (P + 2)) :
    ∑ i, EE P (rk seq i) t u = 0 := by
  have h1 : ∀ d ∈ range (2 ^ (P + 2)),
      ∑ i : Fin (2 ^ (P + 2)), (if d < t then (1:ℝ) else 0) * (if rk seq i d < u then (1:ℝ) else 0)
        = (if d < t then (1:ℝ) else 0) * u := by
    intro d hd
    rw [mem_range] at hd
    rw [← mul_sum]
    congr 1
    have e : ∀ i : Fin (2 ^ (P + 2)), rk seq i d = (seq ⟨d, hd⟩ i).val := by
      intro i; simp [rk, hd]
    simp_rw [e]
    rw [(hb ⟨d, hd⟩).sum_comp (fun j : Fin (2 ^ (P + 2)) => if j.val < u then (1:ℝ) else 0),
      Fin.sum_univ_eq_sum_range (fun j => if j < u then (1:ℝ) else 0), sum_ind_lt _ _ hu]
  have h2 : ∑ i : Fin (2 ^ (P + 2)), ∑ d ∈ range (2 ^ (P + 2)),
      (if d < t then (1:ℝ) else 0) * (if rk seq i d < u then (1:ℝ) else 0) = (t:ℝ) * u := by
    rw [sum_comm, sum_congr rfl h1, ← sum_mul, sum_ind_lt _ _ ht]
  unfold EE
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum, h2, nsmul_eq_mul]
  push_cast; ring

end CSJMECH0102

namespace CSJMECH0102

open Finset Disc

theorem main (P : ℕ) (hP : 513 ≤ P)
    (seq : Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2)) → Fin (2 ^ (P + 2))) (hs : IsTwoBalanced seq) :
    False := by
  have hneg : ∀ i ∈ (univ : Finset (Fin (2 ^ (P + 2)))),
      ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P (rk seq i) t u < 0 := by
    intro i _
    have hD := disc P (rk seq i) (by omega) (fun t ht u hu => EE_le P seq hs i t u ht hu)
    have hN : (2:ℝ) ^ (P + 2) = 8 * (2:ℝ) ^ (P - 1) := by
      rw [show P + 2 = 3 + (P - 1) by omega, pow_add]; norm_num
    rw [hN] at hD
    have hQ : (0:ℝ) < (2:ℝ) ^ (P - 1) := by positivity
    generalize (2:ℝ) ^ (P - 1) = Q at hD hQ
    have hQ3 := mul_pos (mul_pos hQ hQ) hQ
    have hP' : (513:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
    have hPQ := mul_le_mul_of_nonneg_right hP' hQ3.le
    linarith
  have hne : (univ : Finset (Fin (2 ^ (P + 2)))).Nonempty := ⟨⟨0, by positivity⟩, mem_univ _⟩
  have hlt := sum_lt_sum_of_nonempty hne hneg
  rw [sum_const_zero] at hlt
  have hzero : ∑ i : Fin (2 ^ (P + 2)),
      ∑ t ∈ range (2 ^ (P + 2)), ∑ u ∈ range (2 ^ (P + 2)), EE P (rk seq i) t u = 0 := by
    rw [sum_comm]
    apply sum_eq_zero; intro t ht
    rw [sum_comm]
    apply sum_eq_zero; intro u hu
    exact zero_sum P seq hs.1 t u (mem_range.mp ht).le (mem_range.mp hu).le
  linarith

theorem not_goal (P : ℕ) (hP : 513 ≤ P) :
    ¬ Boundless.Problems.Curated.TwoBalancedPermutationSequences.Goal := by
  intro hG
  obtain ⟨seq, hs⟩ := hG (2 ^ (P + 2)) Nat.one_le_two_pow
  exact main P hP seq hs

end CSJMECH0102

theorem BR.solution : ¬ Boundless.Problems.Curated.TwoBalancedPermutationSequences.Goal :=
  CSJMECH0102.not_goal 513 le_rfl
