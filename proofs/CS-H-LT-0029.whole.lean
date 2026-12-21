import Boundless.Problems.Curated.JaccardConvexCalibrationDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Boundless.Problems.Curated.JaccardConvexCalibrationDimension
noncomputable section
namespace Triangle

def L (a b : Fin 4) : ℝ := 1 - jaccard (labelSet 2 a) (labelSet 2 b)

theorem bend (a : Fin 4) : 2 * L a 3 ≤ L a 1 + L a 2 := by
  fin_cases a <;> norm_num [L, jaccard, labelSet, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

theorem loss_pos (a b : Fin 4) : 0 ≤ L a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [L, jaccard, labelSet, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

def C (u : Fin 2 → ℝ) : Prop :=
  0 ≤ u 0 ∧ u 0 + u 1 ≤ 1 ∧ u 0 - u 1 ≤ 1

def w (u : Fin 2 → ℝ) (b : Fin 4) : ℝ :=
  if b = 0 then u 0 else if b = 1 then max (u 1) 0 else
  if b = 2 then max (-u 1) 0 else 1 - u 0 - max (u 1) 0 - max (-u 1) 0

theorem pos {u} (h : C u) (b : Fin 4) : 0 ≤ w u b := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  fin_cases b <;> norm_num [w] <;> (repeat' apply And.intro) <;> linarith

theorem total (u) : ∑ b, w u b = 1 := by
  norm_num [Fin.sum_univ_succ, w]

def ψ (a : Fin 4) (u : Fin 2 → ℝ) := ∑ b, w u b * L a b

theorem plane (a u) : ψ a u = u 0 * L a 0 + u 1 * L a 1 +
    (1 - u 0 - u 1) * L a 3 + max (-u 1) 0 * (L a 1 + L a 2 - 2 * L a 3) := by
  have e : max (u 1) 0 = u 1 + max (-u 1) 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  norm_num [ψ, Fin.sum_univ_succ, w, e]
  ring

theorem convex : ConvexSet 2 C := by
  rintro x y t ⟨a,b,c⟩ ⟨d,e,f⟩ ht ht'
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  exact ⟨add_nonneg (mul_nonneg ht a) (mul_nonneg h d),
    by linarith only [mul_le_mul_of_nonneg_left b ht, mul_le_mul_of_nonneg_left e h],
    by linarith only [mul_le_mul_of_nonneg_left c ht, mul_le_mul_of_nonneg_left f h]⟩

theorem convex_loss (a) : ConvexOn' 2 C (ψ a) := by
  intro x y t _ _ ht ht'
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have z : max (-(t*x 1 + (1-t)*y 1)) 0 ≤ t * max (-x 1) 0 + (1-t)*max (-y 1) 0 := by
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left (le_max_left (-x 1) 0) ht,
        mul_le_mul_of_nonneg_left (le_max_left (-y 1) 0) h]
    · exact add_nonneg (mul_nonneg ht (le_max_right _ _)) (mul_nonneg h (le_max_right _ _))
  simp only [plane]
  linarith only [mul_le_mul_of_nonneg_right z (sub_nonneg.mpr (bend a))]

def pick (u) := (exists_max_image univ (w u) univ_nonempty).choose

theorem heavy (u) : 1 / 4 ≤ w u (pick u) := by
  have le : ∑ b, w u b ≤ ∑ _b : Fin 4, w u (pick u) :=
    sum_le_sum (exists_max_image univ (w u) univ_nonempty).choose_spec.2
  rw [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at le
  norm_num at le
  linarith

def vertex (b : Fin 4) (i : Fin 2) : ℝ :=
  if i = 0 then (if b = 0 then 1 else 0) else
  if b = 1 then 1 else if b = 2 then -1 else 0

theorem valid (b) : C (vertex b) := by
  fin_cases b <;> norm_num [C, vertex]

theorem vertex_loss (a b) : ψ a (vertex b) = L a b := by
  fin_cases b <;> norm_num [ψ, Fin.sum_univ_succ, w, vertex, max_def]

theorem excess (p : Fin 4 → ℝ) (u) (r : ℝ) :
    (∑ a, p a * ψ a u) - r = ∑ b, w u b * (expLoss 2 p b - r) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul]
  congr 1
  change (∑ a, p a * ∑ b, w u b * L a b) = ∑ b, w u b * ∑ a, p a * L a b
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem calibrated : Calibrated 2 2 := by
  refine ⟨C, ψ, pick, ⟨_, valid 0⟩, convex, convex_loss, ?_, ?_⟩
  · intro a u h
    exact sum_nonneg fun b _ => mul_nonneg (pos h b) (loss_pos a b)
  intro p _
  let R : Fin 4 → ℝ := expLoss 2 p
  obtain ⟨b, _, hb⟩ := exists_min_image univ R univ_nonempty
  have best (i) : R b ≤ R i := hb i (mem_univ i)
  let gap (i) := if R b < R i then R i - R b else (1 : ℝ)
  obtain ⟨j, _, hj⟩ := exists_min_image univ gap univ_nonempty
  have good : 0 < gap j := by
    unfold gap
    split
    · exact sub_pos.mpr ‹_›
    · exact zero_lt_one
  refine ⟨gap j / 4, by linarith, ?_⟩
  intro u hu bad
  have worse : R b < R (pick u) := by
    apply lt_of_not_ge
    exact fun he => bad (fun i => le_trans he (best i))
  have diff := hj (pick u) (mem_univ _)
  rw [show gap (pick u) = R (pick u) - R b from ite_eq_left worse] at diff
  refine ⟨_, valid b, ?_⟩
  simp only [vertex_loss]
  change R b + gap j / 4 ≤ ∑ a, p a * ψ a u
  rw [add_comm, ← le_sub_iff_add_le]
  refine le_trans ?_ (excess p u (R b)).symm.le
  calc
    _ = 1 / 4 * gap j := by ring
    _ ≤ w u (pick u) * (R (pick u) - R b) :=
      mul_le_mul (heavy u) diff good.le (pos hu _)
    _ ≤ ∑ i, w u i * (R i - R b) :=
      single_le_sum (f := fun i => w u i * (R i - R b))
        (fun i _ => mul_nonneg (pos hu i) (sub_nonneg.mpr (best i))) (mem_univ _)

end Triangle

theorem BR.solution : ¬ (Boundless.Problems.Curated.JaccardConvexCalibrationDimension.Goal) := by
  intro h
  exact h 2 (by decide) Triangle.calibrated
