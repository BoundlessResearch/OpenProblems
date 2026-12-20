import Boundless.Problems.FC.TernaryDigitsPowersOfTwo
import Mathlib.Data.Nat.Digits.Lemmas

private lemma mem_digits_three_of_div_mod_eq_two :
    ∀ k m : ℕ, (m / 3 ^ k) % 3 = 2 → 2 ∈ Nat.digits 3 m
  | 0, m, h => by
      simp only [pow_zero, Nat.div_one] at h
      have hm : m ≠ 0 := by omega
      rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hm)]
      simp [h]
  | k + 1, m, h => by
      have hm : m ≠ 0 := by
        intro h0
        subst h0
        simp at h
      rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hm)]
      right
      apply mem_digits_three_of_div_mod_eq_two k (m / 3)
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
      exact h

private lemma two_mem_digits_three (m : ℕ) (k : ℕ) (h : (m / 3 ^ k) % 3 = 2) :
    2 ∈ Nat.digits 3 m :=
  mem_digits_three_of_div_mod_eq_two k m h

theorem BR.solution : Boundless.Problems.FC.TernaryDigitsPowersOfTwo.UpTo40 := by
  intro n h8 h40
  interval_cases n
  · exact two_mem_digits_three (2 ^ 9) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 10) 1 (by norm_num)
  · exact two_mem_digits_three (2 ^ 11) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 12) 2 (by norm_num)
  · exact two_mem_digits_three (2 ^ 13) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 14) 2 (by norm_num)
  · exact two_mem_digits_three (2 ^ 15) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 16) 1 (by norm_num)
  · exact two_mem_digits_three (2 ^ 17) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 18) 4 (by norm_num)
  · exact two_mem_digits_three (2 ^ 19) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 20) 7 (by norm_num)
  · exact two_mem_digits_three (2 ^ 21) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 22) 1 (by norm_num)
  · exact two_mem_digits_three (2 ^ 23) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 24) 10 (by norm_num)
  · exact two_mem_digits_three (2 ^ 25) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 26) 10 (by norm_num)
  · exact two_mem_digits_three (2 ^ 27) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 28) 1 (by norm_num)
  · exact two_mem_digits_three (2 ^ 29) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 30) 2 (by norm_num)
  · exact two_mem_digits_three (2 ^ 31) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 32) 2 (by norm_num)
  · exact two_mem_digits_three (2 ^ 33) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 34) 1 (by norm_num)
  · exact two_mem_digits_three (2 ^ 35) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 36) 3 (by norm_num)
  · exact two_mem_digits_three (2 ^ 37) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 38) 3 (by norm_num)
  · exact two_mem_digits_three (2 ^ 39) 0 (by norm_num)
  · exact two_mem_digits_three (2 ^ 40) 1 (by norm_num)
