import Boundless.Problems.Curated.StreamingReedSolomonCodewordTesting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight space order for one-pass tolerant Reed-Solomon testing

Problem 57 of Open Problems in Sublinear Algorithms allows consecutive
thresholds. For thresholds k and k+1, we show that the number S of memory
states satisfies (2k)^b <= 2^k S whenever 64b <= k and k >= 64, provided
n >= 3k+1 and the prime field has at least n elements. The seed is free.

Alice streams k symbols in an alphabet of size 2k. Bob interpolates his k
symbols and continues with that polynomial with one deliberate mismatch.
The stream is close iff some pair of corresponding symbols agrees. A
second moment bound for this one-way communication problem, proved here
by finite sums, gives the space lower bound without an entropy library.
-/
noncomputable section
namespace Collision
open Finset Boundless.Problems.Curated.StreamingReedSolomonCodewordTesting

abbrev Letter (m : ℕ) := Fin (2*m)
abbrev Word (m : ℕ) := Fin m → Letter m

def size (m : ℕ) : ℝ := 2 * (m : ℝ)
def vol (m : ℕ) := size m ^ m
def miss (m : ℕ) := (1 - 1 / size m) ^ m

section Correlations
variable {m : ℕ}

theorem size_pos (h : 0 < m) : 0 < size m := by unfold size; positivity

theorem vol_pos (h : 0 < m) : 0 < vol m := pow_pos (size_pos h) _

theorem nwords : (Fintype.card (Word m) : ℝ) = vol m := by
  simp [Word, Letter, vol, size]

/-- Probability that a random word misses all coordinates of a fixed word. -/
theorem miss_range (h : 0 < m) : 1/2 ≤ miss m ∧ miss m ≤ 2/3 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have hp := size_pos h
  have hsize : 2 ≤ size m := by unfold size; linarith
  have u : 0 ≤ 1 / size m := by positivity
  have v : 1 / size m ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have eq : (m : ℝ) * (1 / size m) = 1/2 := by
    unfold size
    have : (0 : ℝ) < m := by positivity
    field_simp
  constructor
  · have hb := one_add_mul_le_pow (a := -(1 / size m)) (by linarith) m
    rw [← sub_eq_add_neg, mul_neg, eq] at hb
    unfold miss
    linarith
  · have hb := one_add_mul_le_pow (a := 1 / size m) (by linarith) m
    rw [eq] at hb
    have he : (1 + 1 / size m)^m * miss m ≤ 1 := by
      unfold miss
      rw [← mul_pow]
      apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      nlinarith [sq_nonneg (1 / size m)]
    have pos : 0 ≤ miss m := pow_nonneg (by linarith) _
    linarith [mul_le_mul_of_nonneg_right hb pos]

/-- Coordinate indicator of inequality. -/
def diff (a b : Letter m) : ℝ := if a = b then 0 else 1

def noneEqual (x y : Word m) : ℝ := ∏ i, diff (x i) (y i)

def center (x y : Word m) : ℝ := miss m - noneEqual x y

def agree (x z : Word m) : ℕ := (univ.filter fun i => x i = z i).card

theorem none_indicator (x y : Word m) :
    noneEqual x y = if ∃ i, x i = y i then 0 else 1 := by
  unfold noneEqual
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [diff, hi])
  · rename_i h
    exact prod_eq_one fun i _ => by simp [diff, show x i ≠ y i from fun e => h ⟨i,e⟩]

theorem sum_diff (a : Letter m) : (∑ b, diff a b) = size m - 1 := by
  have aux (b : Letter m) : diff a b = 1 - (if a = b then 1 else 0 : ℝ) := by
    unfold diff; split <;> simp
  simp [aux, sum_sub_distrib, size, Letter]

theorem sum_none (h : 0 < m) (x : Word m) : (∑ y, noneEqual x y) = vol m * miss m := by
  unfold noneEqual
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : Letter m) => diff (x i) a)]
  simp only [sum_diff, prod_const, card_fin, vol, miss, ← mul_pow]
  have hp := size_pos h
  congr 1
  field_simp

theorem sum_both (a b : Letter m) :
    (∑ c, diff a c * diff b c) = size m - 2 + if a = b then 1 else 0 := by
  have aux (c : Letter m) : diff a c * diff b c = diff a c -
      (if b = c then diff a b else 0) := by
    by_cases h : b = c
    · subst c; simp [diff]
    · simp [diff, h]
  simp only [aux, sum_sub_distrib, sum_diff, sum_ite_eq, mem_univ, ite_true]
  unfold diff
  split <;> ring

/-- A product of factors in [0,1] is Lipschitz for the sum of coordinate
changes. Only a one-sided estimate is needed. -/
theorem prod_bound {ι : Type} (s : Finset ι) (u e : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, u i ≤ a + e i) :
    ∏ i ∈ s, u i ≤ a ^ s.card + ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, pow_succ]
    have ht := pow_le_one₀ ha ha' (n := s.card)
    have hs : 0 ≤ ∑ j ∈ s, e j := sum_nonneg (fun j _ => he j)
    nlinarith [mul_le_mul_of_nonneg_left ih (hu i), mul_le_mul_of_nonneg_right (hu' i) hs,
      mul_le_mul_of_nonneg_left (he' i) (pow_nonneg ha s.card),
      mul_le_mul_of_nonneg_right ht (he i)]

/-- The centered rows have small inner product unless their words agree
in many coordinates. Counting measure, not probability, is used on the left. -/
theorem inner_bound (h : 0 < m) (x z : Word m) :
    (∑ y, center x y * center z y) ≤ vol m * (agree x z / size m) := by
  let a := (1 - 1 / size m)^2
  let eqbit (i : Fin m) : ℝ := if x i = z i then 1 else 0
  let u (i : Fin m) := (size m - 2 + eqbit i) / size m
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have hp := size_pos h
  have hl : 2 ≤ size m := by unfold size; linarith
  have hv := vol_pos h
  have ea (i : Fin m) : 0 ≤ eqbit i ∧ eqbit i ≤ 1 := by unfold eqbit; split <;> norm_num
  have h0 : 0 ≤ a := sq_nonneg _
  have h1 : a ≤ 1 := by
    have cp : 0 ≤ 1 / size m := by positivity
    have le : 1 / size m ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    unfold a; nlinarith
  have hi (i : Fin m) : u i ≤ a + eqbit i / size m := by
    have ident : u i = a + eqbit i / size m - (1 / size m)^2 := by
      unfold u a; field_simp; ring
    rw [ident]; exact sub_le_self _ (sq_nonneg _)
  have hb := prod_bound univ u (fun i => eqbit i / size m) a h0 h1
    (fun i => div_nonneg (by linarith [(ea i).1]) hp.le)
    (fun i => by unfold u; rw [div_le_iff₀ hp]; linarith [(ea i).2])
    (fun i => div_nonneg (ea i).1 hp.le) hi
  have heq : (∑ i, eqbit i) = (agree x z : ℝ) := by simp [eqbit, agree]
  have poweq : a^m = (miss m)^2 := by unfold a miss; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [card_fin, ← sum_div, heq, poweq] at hb
  have joint : (∑ y, noneEqual x y * noneEqual z y) = (∏ i, u i) * vol m := by
    simp only [noneEqual, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin m) (b : Letter m) => diff (x i) b * diff (z i) b)]
    simp only [u, eqbit, sum_both, prod_div_distrib, prod_const, card_fin]
    exact (div_mul_cancel₀ _ hv.ne').symm
  simp only [center, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul, nwords, sum_none h, joint]
  nlinarith [mul_le_mul_of_nonneg_left hb hv.le]
end Correlations

section Bucket
variable {m : ℕ}

def slack (m b : ℕ) := (2 * size m)^m / size m ^ b

/-- Summing the exponential of the agreement count with one fixed word
factors coordinate by coordinate. Each coordinate contributes 2L - 1. -/
theorem sum_exp (z : Word m) : (∑ x, size m ^ agree x z) ≤ (2 * size m)^m := by
  let f (i : Fin m) (a : Letter m) : ℝ := if a = z i then size m else 1
  have h (i : Fin m) : (∑ a, f i a) = 2 * size m - 1 := by
    have aux (a : Letter m) : f i a = 1 + (if a = z i then size m - 1 else 0) := by
      unfold f; split <;> ring
    simp only [aux, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
      ite_true, Letter, Fintype.card_fin, size, Nat.cast_mul, Nat.cast_ofNat]
    ring
  calc
    _ = ∑ x : Word m, ∏ i, f i (x i) := by
      apply sum_congr rfl
      intro x _
      simp only [f, agree, ← prod_filter, prod_const]
    _ = ∏ i : Fin m, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ ≤ ∏ _ : Fin m, 2 * size m := by
      apply prod_le_prod₀
      · intro i _
        apply sum_nonneg
        intro a _
        unfold f size; split <;> positivity
      · intro i _; rw [h]; linarith
    _ = _ := by simp

theorem tangent {L : ℝ} (hl : 2 ≤ L) (b a : ℕ) : L^b * ((a : ℝ) - b) ≤ L^a := by
  have hp : 0 ≤ L := by linarith
  by_cases h : b ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, pow_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
    have h' : (d : ℝ) < 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d))
    exact h'.le.trans (pow_le_pow_left₀ (by norm_num) hl d)
  · have neg : (a : ℝ) - b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp _) neg).trans (pow_nonneg hp _)

/-- A large message class cannot have high agreement with any one word. -/
theorem sum_agree (h : 0 < m) (B : Finset (Word m)) (z : Word m) (b : ℕ) :
    ∑ x ∈ B, (agree x z : ℝ) ≤ b * (B.card : ℝ) + slack m b := by
  have hl : (2 : ℝ) ≤ size m := by
    unfold size
    have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have hp := size_pos h
  have h1 := sum_le_sum (s := B) fun x _ => tangent hl b (agree x z)
  have h2 : (∑ x ∈ B, size m ^ agree x z) ≤ ∑ x, size m ^ agree x z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h3 := h1.trans (h2.trans (sum_exp z))
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)] at h3
  rw [add_comm, ← sub_le_iff_le_add, slack, le_div_iff₀ (pow_pos hp b), mul_comm]
  exact h3

def row (B : Finset (Word m)) (y : Word m) := ∑ x ∈ B, center x y

theorem variance (h : 0 < m) (B : Finset (Word m)) (b : ℕ) :
    (∑ y, row B y ^ 2) ≤ (B.card : ℝ) * (vol m * ((b * (B.card : ℝ) + slack m b) / size m)) := by
  have hp := size_pos h
  have hv := vol_pos h
  calc
    _ = ∑ y : Word m, ∑ z ∈ B, ∑ x ∈ B, center x y * center z y := by
      apply sum_congr rfl
      intro y _
      rw [sq, row, sum_mul_sum, sum_comm]
    _ = ∑ z ∈ B, ∑ x ∈ B, ∑ y, center x y * center z y := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_comm
    _ ≤ ∑ _ ∈ B, vol m * (((b : ℝ) * B.card + slack m b) / size m) := by
      apply sum_le_sum
      intro z _
      apply le_trans (sum_le_sum (s := B) fun x _ => inner_bound h x z)
      rw [← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_agree h B z b) hp.le) hv.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Scores of a fixed answer function on one message class. -/
def corr (x : Word m) (g : Word m → ℝ) := ∑ y, center x y * g y

private theorem budget {N T L v b : ℝ} (hn : 0 ≤ N) (ht : 0 ≤ T) (hl : 128 ≤ L)
    (hb : 128*b ≤ L) (hv : 0 ≤ v) :
    128 * (N * (v * ((b * N + T) / L))) ≤ N * (v * (N + T)) := by
  have le : 128 * (b * N + T) / L ≤ N + T := by
    rw [div_le_iff₀ (by linarith : 0 < L)]
    nlinarith [mul_le_mul_of_nonneg_right hb hn, mul_le_mul_of_nonneg_right hl ht]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le hv) hn using 1
  ring

/-- The square `(N - 8 row(y) g(y))^2` bounds the prediction bias obtained
from one state, even if it is used by very few inputs. -/
theorem bucket (hm : 64 ≤ m) (b : ℕ) (hb : 64*b ≤ m)
    (B : Finset (Word m)) (g : Word m → ℝ) (hg : ∀ y, g y ^ 2 = 1) :
    32 * (∑ x ∈ B, corr x g) ≤ vol m * (3 * (B.card : ℝ) + slack m b) := by
  have h : 0 < m := by omega
  have hp := size_pos h
  have hv := vol_pos h
  have ht : 0 ≤ slack m b := by unfold slack; positivity
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst B; simp; exact mul_nonneg hv.le ht
  let N : ℝ := B.card
  have hn : 0 < N := by unfold N; exact_mod_cast card_pos.mpr hB
  have cap : 128 * (∑ y, row B y ^ 2) ≤ N * (vol m * (N + slack m b)) := by
    refine (mul_le_mul_of_nonneg_left (variance h B b) (by norm_num : (0:ℝ) ≤ 128)).trans ?_
    apply budget hn.le ht _ _ hv.le
    · unfold size; exact_mod_cast (show 128 ≤ 2*m by omega)
    · unfold size; exact_mod_cast (show 128*b ≤ 2*m by omega)
  have point (y : Word m) : 16 * N * (row B y * g y) ≤ N^2 + 64 * row B y ^ 2 := by
    have sqr := sq_nonneg (N - 8 * row B y * g y)
    nlinarith only [sqr, congrArg (fun t : ℝ => 64 * row B y ^ 2 * t) (hg y)]
  have line := sum_le_sum (s := univ) fun y _ => point y
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, nwords, ← mul_sum] at line
  have swap : ∑ x ∈ B, corr x g = ∑ y, row B y * g y := by
    simp only [corr, row, sum_mul]
    rw [sum_comm]
  rw [swap]
  apply le_of_mul_le_mul_left _ hn
  change N * _ ≤ N * (vol m * (3 * N + _))
  nlinarith only [line, cap]
end Bucket

section ExistsEqual
variable {m s r : ℕ}

/-- One deterministic encoder partitions the words into message classes. -/
theorem deterministic (hm : 64 ≤ m) (b : ℕ) (hb : 64*b ≤ m)
    (send : Word m → Fin s) (reply : Fin s → Word m → ℝ)
    (hsign : ∀ j y, reply j y ^ 2 = 1) :
    32 * (∑ x, corr x (reply (send x))) ≤ vol m * (3 * vol m + s * slack m b) := by
  let B (j : Fin s) := univ.filter fun x => send x = j
  have hsum : ∑ j, (B j).card = Fintype.card (Word m) := by
    simpa [B] using sum_fiberwise (univ : Finset (Word m)) send (fun _ => (1 : ℕ))
  have hsum' : ∑ j, ((B j).card : ℝ) = vol m := by rw [← Nat.cast_sum, hsum, nwords]
  have eq : (∑ x, corr x (reply (send x))) = ∑ j, ∑ x ∈ B j, corr x (reply j) := by
    rw [← sum_fiberwise univ send]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [eq, mul_sum]
  apply le_trans (sum_le_sum (s := univ) fun j _ => bucket hm b hb (B j) (reply j) (hsign j))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, hsum', sum_const, card_fin, nsmul_eq_mul]

def sign (a : Bool) : ℝ := if a then 1 else -1

def Works (run : Fin r → Word m → Word m → Bool) : Prop :=
  ∀ x y, let A := (univ.filter fun j => run j x y = true).card
         ((∃ i, x i = y i) → 2*r ≤ 3*A) ∧ ((¬ ∃ i, x i = y i) → 3*A ≤ r)

theorem signed_sum (g : Fin r → Bool) :
    ∑ j, sign (g j) = 2 * ((univ.filter fun j => g j = true).card : ℝ) - r := by
  have eq (j : Fin r) : sign (g j) = 2 * (if g j then 1 else 0 : ℝ) - 1 := by
    unfold sign; split <;> norm_num
  simp only [eq, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_fin, nsmul_eq_mul, mul_one]

/-- On each input the sign of the centered test is predicted with advantage. -/
theorem predict {run : Fin r → Word m → Word m → Bool} (hw : Works run) (hm : 0 < m)
    (x y : Word m) :
    (r : ℝ) * (miss m + (1 - 2*miss m) * noneEqual x y) ≤
      3 * ∑ j, center x y * sign (run j x y) := by
  rw [← mul_sum, signed_sum (fun j => run j x y)]
  obtain ⟨hp, hq⟩ := miss_range hm
  unfold center
  rw [none_indicator]
  split
  · rename_i he
    have a : 2 * (r : ℝ) ≤ 3 * ((univ.filter fun j => run j x y = true).card : ℝ) := by
      exact_mod_cast (hw x y).1 he
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ miss m by linarith)]
  · rename_i he
    have a : 3 * ((univ.filter fun j => run j x y = true).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (hw x y).2 he
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - miss m by linarith)]

theorem success {run : Fin r → Word m → Word m → Bool} (hw : Works run) (hm : 0 < m)
    (x : Word m) : (r : ℝ) * vol m ≤ 8 * ∑ j, corr x (fun y => sign (run j x y)) := by
  have line := sum_le_sum (s := univ) fun y _ => predict hw hm x y
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_none hm, sum_const, nsmul_eq_mul,
    card_univ, nwords, ← mul_sum, sum_comm] at line
  obtain ⟨hp, hq⟩ := miss_range hm
  have aux : 3/8 ≤ miss m + (1 - 2*miss m) * miss m := by
    nlinarith [(show 0 ≤ (miss m - 1/4)*(3/4 - miss m) from mul_nonneg (by linarith) (by linarith))]
  unfold corr
  nlinarith only [line, mul_le_mul_of_nonneg_left aux
    (mul_nonneg (Nat.cast_nonneg r) (vol_pos hm).le)]

/-- Public-coin one-way lower bound for detecting any matching coordinate.
All seeds are kept in the double count; their number cancels. -/
theorem states (hm : 64 ≤ m) (b : ℕ) (hb : 64*b ≤ m) (hr : 0 < r)
    (send : Fin r → Word m → Fin s) (reply : Fin r → Fin s → Word m → Bool)
    (hw : Works (fun j x y => reply j (send j x) y)) :
    (2*m)^b ≤ 2^m * s := by
  have h : 0 < m := by omega
  have hv := vol_pos h
  have hp := size_pos h
  have pos : (0 : ℝ) < r := by exact_mod_cast hr
  let g (j : Fin r) (a : Fin s) (y : Word m) := sign (reply j a y)
  have hg (j a y) : g j a y ^ 2 = 1 := by unfold g sign; split <;> norm_num
  have upper := sum_le_sum (s := univ) fun j _ => deterministic hm b hb (send j) (g j) (hg j)
  rw [← mul_sum, sum_const, card_fin, nsmul_eq_mul] at upper
  have lower := sum_le_sum (s := univ) fun x _ => success hw h x
  rw [sum_const, card_univ, nsmul_eq_mul, nwords, ← mul_sum, sum_comm] at lower
  have le : vol m ≤ (s : ℝ) * slack m b := by
    apply le_of_mul_le_mul_left _ (mul_pos pos hv)
    dsimp [g] at upper
    nlinarith only [upper, lower]
  unfold slack at le
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp b), mul_pow, mul_left_comm, ← vol] at le
  rw [← mul_assoc, mul_comm (_ * _) (vol m)] at le
  have last := le_of_mul_le_mul_left le hv
  unfold size at last
  exact_mod_cast last
end ExistsEqual

section Evaluation
open Polynomial
variable {n q k : ℕ}

/-- Convert the catalog's modular sum into a field polynomial. -/
def poly (a : Fin k → Fin q) : (ZMod q)[X] :=
  ∑ j, C ((a j).val : ZMod q) * X ^ j.val

theorem poly_eval (a : Fin k → Fin q) (i : ℕ) :
    eval (i : ZMod q) (poly a) = (evalPolyMod q a i : ZMod q) := by
  simp [poly, evalPolyMod, eval_finsetSum, ZMod.natCast_mod]

theorem poly_degree [Fact q.Prime] (hk : 0 < k) (a : Fin k → Fin q) :
    (poly a).natDegree < k := by
  suffices (poly a).natDegree ≤ k - 1 by omega
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem poly_coeff (a : Fin k → Fin q) (i : Fin k) : (poly a).coeff i.val = (a i).val := by
  unfold poly
  rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ h
    simp [Fin.val_ne_of_ne h.symm]

theorem cast_inj {a b : Fin q} (e : (a.val : ZMod q) = (b.val : ZMod q)) : a = b := by
  apply Fin.ext
  have h := (ZMod.natCast_eq_natCast_iff' _ _ q).mp e
  rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h

theorem eval_inj {a b : Fin n} (hn : n ≤ q) (e : (a.val : ZMod q) = (b.val : ZMod q)) :
    a = b := by
  apply Fin.ext
  have h := (ZMod.natCast_eq_natCast_iff' _ _ q).mp e
  rwa [Nat.mod_eq_of_lt (a.isLt.trans_le hn), Nat.mod_eq_of_lt (b.isLt.trans_le hn)] at h

/-- The first k coordinates specify the word: injectivity of evaluation on
k points, followed by finiteness, gives interpolation without choosing a
basis of Lagrange polynomials. -/
theorem interpolate [Fact q.Prime] (hk : 0 < k) (fit : 2*k ≤ q) (y : Word k) :
    ∃ c : Fin n → Fin q, IsRSCodeword q n k c ∧
      ∀ i : Fin n, ∀ h : i.val < k, (c i).val = (y ⟨i.val,h⟩).val := by
  have qp : 0 < q := by omega
  let table (a : Fin k → Fin q) (i : Fin k) : Fin q :=
    ⟨evalPolyMod q a i.val, Nat.mod_lt _ qp⟩
  have inj : Function.Injective table := by
    intro a b he
    have eq : poly a = poly b := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun i : Fin k => (i.val : ZMod q))
      · exact fun _ _ e => eval_inj (by omega) e
      · intro i
        have ei : evalPolyMod q a i.val = evalPolyMod q b i.val :=
          congrArg Fin.val (congrFun he i)
        rw [poly_eval, poly_eval, ei]
      · rw [Fintype.card_fin]
        exact max_lt (poly_degree hk a) (poly_degree hk b)
    funext i
    apply cast_inj
    rw [← poly_coeff, ← poly_coeff, eq]
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj (fun i => Fin.castLE fit (y i))
  refine ⟨fun i => ⟨evalPolyMod q a i.val, Nat.mod_lt _ qp⟩, ⟨a, fun _ => rfl⟩, ?_⟩
  intro i hi
  exact congrArg Fin.val (congrFun ha ⟨i.val, hi⟩)

/-- Among codewords agreeing with the received suffix except for at most k
errors, there can be only the prescribed codeword. -/
theorem forced [Fact q.Prime] (hn : n ≤ q) (hk : 0 < k) (room : 3*k + 1 ≤ n)
    {c v : Fin n → Fin q} (hc : IsRSCodeword q n k c) (hv : IsRSCodeword q n k v)
    {w : Fin n → Fin q} (tail : ∀ i : Fin n, k < i.val → w i = v i)
    (dist : hammingDist w c ≤ k) : c = v := by
  let pre : Fin n := ⟨k+1, by omega⟩
  let bad := univ.filter fun i => w i ≠ c i
  let good := (univ : Finset (Fin n)) \ (Iio pre ∪ bad)
  have nb : bad.card ≤ k := dist
  have np : (Iio pre).card = k+1 := Fin.card_Iio pre
  have ng : k ≤ good.card := by
    have u := card_union_le (Iio pre) bad
    unfold good
    rw [card_sdiff_of_subset (subset_univ _), card_fin]
    omega
  have matchAt (j : ↥good) : c j.val = v j.val := by
    have he := (mem_sdiff.mp j.property).2
    have hm : j.val ∉ Iio pre := fun h => he (mem_union_left _ h)
    have hne : j.val ∉ bad := fun h => he (mem_union_right _ h)
    have eq : w j.val = c j.val := by simpa [bad] using hne
    rw [← eq]
    apply tail
    have : ¬j.val.val < k+1 := fun h => hm (mem_Iio.mpr h)
    omega
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hv
  let point (j : ↥good) := (j.val.val : ZMod q)
  have inj : Function.Injective point := fun _ _ e => Subtype.ext (eval_inj hn e)
  have eq : poly a = poly b := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro j
      unfold point
      rw [poly_eval, poly_eval, ← ha, ← hb, matchAt]
    · rw [Fintype.card_coe]
      exact (max_lt (poly_degree hk a) (poly_degree hk b)).trans_le ng
  funext i
  apply cast_inj
  rw [ha, hb, ← poly_eval, ← poly_eval, eq]
end Evaluation

section Reduction
variable {k n q : ℕ}

def different (h : 2 ≤ q) (v : Fin q) : Fin q :=
  if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem different_ne (h : 2 ≤ q) (v : Fin q) : different h v ≠ v := by
  intro e
  have := congrArg Fin.val e
  unfold different at this
  split at this <;> dsimp at this <;> omega

section Prefix
variable (fit : 2*k ≤ q)

/-- First k symbols supplied by Alice. The out-of-prefix value is immaterial. -/
def initial (x : Word k) (h : 2 ≤ q) (i : Fin n) : Fin q :=
  if hi : i.val < k then Fin.castLE fit (x ⟨i.val,hi⟩) else ⟨0, by omega⟩

/-- Bob supplies the rest, introducing a guaranteed error at the cut. -/
def finalPart (k : ℕ) (h : 2 ≤ q) (v : Fin n → Fin q) (i : Fin n) : Fin q :=
  if i.val = k then different h (v i) else v i

def stream (x : Word k) (h : 2 ≤ q) (v : Fin n → Fin q) (i : Fin n) : Fin q :=
  if i.val < k then initial fit x h i else finalPart k h v i

theorem suffix (x : Word k) (h : 2 ≤ q) (v : Fin n → Fin q) (i : Fin n) (hi : k < i.val) :
    stream fit x h v i = v i := by simp [stream, finalPart, hi.ne', not_lt.mpr hi.le]

theorem near (room : 3*k+1 ≤ n) (hk : 0 < k) (h : 2 ≤ q)
    (x y : Word k) (v : Fin n → Fin q) (hv : IsRSCodeword q n k v)
    (tab : ∀ i : Fin n, ∀ u : i.val < k, (v i).val = (y ⟨i.val,u⟩).val)
    (same : ∃ i, x i = y i) : WithinDist q n k k (stream fit x h v) := by
  obtain ⟨i, hi⟩ := same
  let pre : Fin n := ⟨k+1, by omega⟩
  let a : Fin n := ⟨i.val, by omega⟩
  let bad := univ.filter fun j => stream fit x h v j ≠ v j
  refine ⟨v, hv, ?_⟩
  have ss : bad ⊂ Iio pre := by
    constructor
    · intro j hj
      obtain ⟨_, ne⟩ := mem_filter.mp hj
      apply mem_Iio.mpr
      change j.val < k+1
      by_contra! hge
      exact ne (suffix fit x h v j (by omega))
    · intro sub
      have am : a ∈ Iio pre := mem_Iio.mpr (show i.val < k+1 by omega)
      apply (mem_filter.mp (sub am)).2
      apply Fin.ext
      rw [tab a i.isLt]
      simp [stream, initial, a, i.isLt, hi]
  have ht := card_lt_card ss
  rw [Fin.card_Iio] at ht
  exact Nat.le_of_lt_succ ht

theorem far [Fact q.Prime] (hn : n ≤ q) (hk : 0 < k) (room : 3*k+1 ≤ n) (h : 2 ≤ q)
    (x y : Word k) (v : Fin n → Fin q) (hv : IsRSCodeword q n k v)
    (tab : ∀ i : Fin n, ∀ u : i.val < k, (v i).val = (y ⟨i.val,u⟩).val)
    (differs : ¬ ∃ i, x i = y i) : FarFrom q n k (k+1) (stream fit x h v) := by
  intro c hc
  by_contra! hd
  have he := forced hn hk room hc hv (suffix fit x h v) (Nat.le_of_lt_succ hd)
  subst c
  let p : Fin n := ⟨k+1, by omega⟩
  have lo : k+1 ≤ hammingDist (stream fit x h v) v := by
    change p.val ≤ _
    rw [← Fin.card_Iio p]
    apply card_le_card
    intro j hj
    have lt : j.val < k+1 := (show j < p from mem_Iio.mp hj)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases l : j.val < k
    · intro e
      apply differs
      refine ⟨⟨j.val,l⟩, Fin.ext ?_⟩
      rw [← tab j l, ← e]
      simp [stream, initial, l]
    · have eq : j.val = k := by omega
      simpa [stream, finalPart, l, eq] using different_ne h (v j)
  exact Nat.not_lt.mpr lo hd
end Prefix

variable (A : OnePassAlg n q)

/-- The decoder gets the public seed and one memory state. The continuation
uses precisely the times and transitions of the given streaming algorithm. -/
def resume (cut : ℕ) (r : Fin A.numCoins) (s : Fin A.numStates) (v : Fin n → Fin q) :
    (u : ℕ) → u ≤ n → Fin A.numStates
  | 0, _ => s
  | j+1, hj => if j < cut then s else
      A.step r ⟨j,hj⟩ (resume cut r s v j (by omega)) (v ⟨j,hj⟩)

theorem resume_correct (r : Fin A.numCoins) (w v : Fin n → Fin q)
    {cut : ℕ} (hc : cut ≤ n) (tail : ∀ i : Fin n, cut ≤ i.val → w i = v i)
    (u : ℕ) (hu : u ≤ n) (lo : cut ≤ u) :
    resume A cut r (A.stateAfter r w cut hc) v u hu = A.stateAfter r w u hu := by
  induction u with
  | zero =>
    have : cut = 0 := by omega
    subst cut
    rfl
  | succ j ih =>
    by_cases h : j < cut
    · have : cut = j+1 := by omega
      subst cut
      rw [resume, ite_eq_left h]
    · rw [resume, ite_eq_right h, ih (by omega) (by omega)]
      conv => rhs; rw [OnePassAlg.stateAfter, tail ⟨j, hu⟩ (by dsimp; omega)]

theorem same_state (r : Fin A.numCoins) (x y : Fin n → Fin q) (u : ℕ) (hu : u ≤ n)
    (agreeOn : ∀ j : Fin n, j.val < u → x j = y j) :
    A.stateAfter r x u hu = A.stateAfter r y u hu := by
  induction u with
  | zero => rfl
  | succ j ih =>
    rw [OnePassAlg.stateAfter, OnePassAlg.stateAfter,
      ih (by omega) (fun i hi => agreeOn i (by omega)), agreeOn ⟨j,hu⟩ (Nat.lt_succ_self _)]

/-- Explicit state bound. Taking b = floor(k/64) gives order k log k bits
on the square-length family. This theorem uses no upper bound on coins. -/
theorem lower [Fact q.Prime] (hn : n ≤ q) (hk : 64 ≤ k) (room : 3*k+1 ≤ n)
    (test : Solves A k k (k+1)) (b : ℕ) (hb : 64*b ≤ k) :
    (2*k)^b ≤ 2^k * A.numStates := by
  have fit' : 2*k ≤ q := by omega
  have hq : 2 ≤ q := by omega
  have cut : k ≤ n := by omega
  have ex (y : Word k) := interpolate (n := n) (by omega : 0 < k) fit' y
  choose v hv tab using ex
  let send (r : Fin A.numCoins) (x : Word k) := A.stateAfter r (initial fit' x hq) k cut
  let reply (r : Fin A.numCoins) (s : Fin A.numStates) (y : Word k) :=
    A.accept r (resume A k r s (finalPart k hq (v y)) n le_rfl)
  apply states hk b hb A.numCoins_pos send reply
  intro x y
  let w := stream fit' x hq (v y)
  have answer (r : Fin A.numCoins) :
      reply r (send r x) y = A.accept r (A.stateAfter r w n le_rfl) := by
    have eq : send r x = A.stateAfter r w k cut := by
      apply same_state
      intro j hj
      simp [w, stream, hj]
    rw [eq]
    unfold reply
    rw [resume_correct A r w _ cut _ n le_rfl cut]
    intro i hi
    simp [w, stream, not_lt.mpr hi]
  simp only [answer]
  exact ⟨fun e => (test w).1 (near fit' room (by omega) hq x y (v y) (hv y) (tab y) e),
    fun e => (test w).2 (far fit' hn (by omega) room hq x y (v y) (hv y) (tab y) e)⟩
end Reduction

/-- Choose a perfect square n at most a large prime q. This avoids any
reliance on the convention for rounding the square root. -/
theorem impossible : ¬ Goal := by
  rintro ⟨bits, little, alg⟩
  obtain ⟨N, bound⟩ := little (1/2) (by norm_num)
  obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (max (2*N) ((2^256)^2))
  have : Fact q.Prime := ⟨prime⟩
  let k := Nat.sqrt q
  have hk : 2^256 ≤ k := Nat.le_sqrt'.mpr (by omega)
  let n := k^2
  have lo : n ≤ q := Nat.sqrt_le' q
  have hi : q ≤ n + k + k := by simpa only [n, k, sq] using Nat.sqrt_le_add q
  have room : 3*k+1 ≤ n := by
    have : 4 ≤ k := by omega
    unfold n; nlinarith
  have large : N ≤ n := by omega
  have hq' : q ≤ 2*n := by omega
  have root : Nat.sqrt n = k := Nat.sqrt_eq' k
  obtain ⟨A, ha, _, test⟩ := alg n q (k+1) (by omega) prime lo hq'
    (by rw [root]; omega) (by rw [root]; omega)
  rw [root] at test
  have small : bits n < k := by
    have h := bound n large
    have h' : (n : ℝ) = (k : ℝ)^2 := by simp [n]
    rw [h'] at h
    have pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h'' : (bits n : ℝ) < k := by nlinarith
    exact_mod_cast h''
  have big := lower A lo (by omega : 64 ≤ k) room test (k / 64) (by omega)
  have p : 2^(2*k) ≤ (2*k)^(k/64) := by
    calc
      _ ≤ 2^(256*(k/64)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^256)^(k/64) := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have t := (p.trans big).trans (Nat.mul_le_mul_left _ ha)
  rw [← pow_add] at t
  exact (Nat.not_lt.mpr t) (Nat.pow_lt_pow_right (by decide) (by omega))
end Collision
end

theorem BR.solution : ¬ Boundless.Problems.Curated.StreamingReedSolomonCodewordTesting.Goal :=
  Collision.impossible
