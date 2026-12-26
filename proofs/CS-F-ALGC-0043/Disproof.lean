import Boundless.Problems.Curated.SymplecticAdditiveRKSymmetry

open Boundless.Problems.Curated.SymplecticAdditiveRKSymmetry

theorem BR.solution : ¬ Boundless.Problems.Curated.SymplecticAdditiveRKSymmetry.Goal := by
  intro h
  have hE0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hE1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hAt : At !![(1:ℝ)/2, -1/2; 1/2, 1/2] ![0, 1] ![0, 3/4] = !![1/2, -1/2; 1/2, 1/4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [At, lag, Matrix.mul_apply, Fin.sum_univ_two, hE0, hE1] <;> norm_num
  have hAht : Aht !![(1:ℝ)/2, -1/2; 1/2, 1/2] ![1/2, 1/2] ![0, 1] ![1/3, 2/3] ![0, 3/4]
      = !![0, 0; 2/3, 1/3] := by
    ext i j
    simp only [Aht, hAt]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hX : (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((1:ℝ) ^ 2) •
      (!![(1:ℝ)/2, -1/2; 1/2, 1/4] * !![0, 0; 2/3, 1/3]) = !![2/3, -1/6; 1/6, 13/12] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hY : (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((1:ℝ) ^ 2) •
      (!![(0:ℝ), 0; 2/3, 1/3] * !![1/2, -1/2; 1/2, 1/4]) = !![1, 0; 1/2, 3/4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hXi : (!![(2:ℝ)/3, -1/6; 1/6, 13/12])⁻¹ = !![13/9, 2/9; -2/9, 8/9] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hYi : (!![(1:ℝ), 0; 1/2, 3/4])⁻¹ = !![1, 0; -2/3, 4/3] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have key := h 2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    !![(1:ℝ)/2, -1/2; 1/2, 1/2] ![1/2, 1/2] ![0, 1] ![1/3, 2/3] ![0, 3/4]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro m hm
      rcases m with _ | _ | m
      · simp [Fin.sum_univ_two]; norm_num
      · simp [Fin.sum_univ_two]
      · omega)
    (by
      intro m hm
      rcases m with _ | _ | m
      · simp [Fin.sum_univ_two]; norm_num
      · simp [Fin.sum_univ_two]; norm_num
      · omega)
    (by
      intro k hk1 hk2 i
      have : k = 1 := by omega
      subst this
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num)
    (by
      intro j
      fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num)
    1
    (by
      rw [hAt, hAht, hX, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
      norm_num)
    (by
      rw [hAt, hAht, hY, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
      norm_num)
  rw [hAt, hAht, hX, hY, hXi, hYi] at key
  simp [Fin.sum_univ_two] at key
  norm_num at key
