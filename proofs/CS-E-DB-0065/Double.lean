import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Edges

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def extra (C : Finset Word) (i j : Col) := if j = i then 0 else overlap C i j - 1

theorem symmetric (C : Finset Word) (i j : Col) : extra C i j = extra C j i := by
  simp only [extra,overlap,inter_comm (edges C i) (edges C j),eq_comm (a:=j) (b:=i)]

theorem extraSum (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j : Col, extra C i j = 2 := by
  have e (j) (hj : j ∈ univ.erase i) : overlap C i j = extra C i j + 1 := by
    have hn := (mem_erase.mp hj).1
    have hp := positive h (Ne.symm hn)
    rw [extra,ite_eq_right hn]
    omega
  have a := rowTotal h m i
  rw [sum_congr rfl e,sum_add_distrib] at a
  rw [← sum_erase_add _ _ (mem_univ i)]
  have hs : (univ.erase i).card = 10 := by simp [Col,card_erase_of_mem]
  have hd : extra C i i = 0 := by simp [extra]
  simp only [sum_const,smul_eq_mul,hs,mul_one] at a
  omega

theorem double (h : IsArmstrong C) (m : C.card = 12) :
    ∃ i j : Col, i ≠ j ∧ overlap C i j = 2 := by
  by_contra! hn
  let f (i j : Col) := if i < j then extra C i j / 2 else 0
  have half (i j : Col) (ne : i ≠ j) : extra C i j = 2*(extra C i j / 2) := by
    have hu := single_le_sum (f:=extra C i) (fun k _ => Nat.zero_le _) (mem_univ j)
    rw [extraSum h m i] at hu
    have n := hn i j ne
    unfold extra at hu ⊢
    rw [ite_eq_right (Ne.symm ne)] at hu ⊢
    omega
  have pair (i j : Col) : extra C i j = 2*f i j + 2*f j i := by
    rcases lt_trichotomy i j with a|a|a
    · simpa [f,a,not_lt.mpr a.le] using half i j a.ne
    · subst j
      simp [extra,f]
    · rw [symmetric]
      simpa [f,a,not_lt.mpr a.le] using half j i a.ne
  have tot : ∑ i : Col, ∑ j : Col, extra C i j = 22 := by simp [extraSum h m,Col]
  simp_rw [pair,sum_add_distrib,← mul_sum] at tot
  rw [sum_comm (f:=fun i j => f j i)] at tot
  omega
end Rows
