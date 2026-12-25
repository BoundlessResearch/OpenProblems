import Boundless.Problems.Curated.SphereInspectionLinearLength
import Mathlib

namespace SphereInspectionUpper

open Boundless.Problems.Curated.SphereInspectionLinearLength Finset

noncomputable def vert (d : ℕ) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let s : ℝ := if j % (2 * d) < d then Real.sqrt d else -Real.sqrt d
  WithLp.toLp 2 fun k : Fin d => if k.1 = j % d then s else 0

lemma vert_apply (d : ℕ) (j : ℕ) (k : Fin d) :
    vert d j k =
      if k.1 = j % d then
        (if j % (2 * d) < d then Real.sqrt d else -Real.sqrt d)
      else 0 := rfl

lemma vert_two_mul (d : ℕ) : vert d (2 * d) = vert d 0 := by
  ext k
  simp only [vert_apply, Nat.mod_self, Nat.zero_mod, Nat.mul_mod_left]
  rfl

lemma norm_vert_sub_succ (d : ℕ) (hd : 2 ≤ d) (j : ℕ) :
    ‖vert d (j + 1) - vert d j‖ = Real.sqrt (2 * d) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hne : (j + 1) % d ≠ j % d := by
    have h1 : (j + 1) % d = (j % d + 1) % d := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
    rw [h1]
    by_cases hlt : j % d + 1 < d
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : j % d + 1 = d := by have := Nat.mod_lt j (by omega : 0 < d); omega
      rw [heq, Nat.mod_self]; omega
  let i1 : Fin d := ⟨(j + 1) % d, Nat.mod_lt _ (by omega)⟩
  let i0 : Fin d := ⟨j % d, Nat.mod_lt _ (by omega)⟩
  have hsq : ‖vert d (j + 1) - vert d j‖ ^ 2 = (2 * d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin d, ‖(vert d (j + 1) - vert d j) k‖ ^ 2 =
        (if k = i1 then (d : ℝ) else 0) + (if k = i0 then (d : ℝ) else 0) := by
      intro k
      have hsub : (vert d (j + 1) - vert d j) k =
          vert d (j + 1) k - vert d j k := rfl
      rw [hsub, vert_apply, vert_apply, Real.norm_eq_abs, sq_abs]
      by_cases hk1 : k = i1
      · subst hk1
        have hne_fin : i1 ≠ i0 := fun h => hne (congrArg Fin.val h)
        have hval1 : (if i1.1 = (j + 1) % d then (if (j + 1) % (2 * d) < d then Real.sqrt d else -Real.sqrt d) else 0) =
            (if (j + 1) % (2 * d) < d then Real.sqrt d else -Real.sqrt d) := if_pos rfl
        have hval0 : (if i1.1 = j % d then (if j % (2 * d) < d then Real.sqrt d else -Real.sqrt d) else 0) = 0 := if_neg hne
        rw [hval1, hval0, sub_zero, if_pos rfl, if_neg hne_fin, add_zero]
        split_ifs <;> simp [Real.sq_sqrt hd0]
      · by_cases hk0 : k = i0
        · subst hk0
          have hval1 : (if i0.1 = (j + 1) % d then (if (j + 1) % (2 * d) < d then Real.sqrt d else -Real.sqrt d) else 0) = 0 :=
            if_neg (Ne.symm hne)
          have hval0 : (if i0.1 = j % d then (if j % (2 * d) < d then Real.sqrt d else -Real.sqrt d) else 0) =
              (if j % (2 * d) < d then Real.sqrt d else -Real.sqrt d) := if_pos rfl
          rw [hval1, hval0, zero_sub, neg_sq, if_neg hk1, if_pos rfl, zero_add]
          split_ifs <;> simp [Real.sq_sqrt hd0]
        · have h1 : k.1 ≠ (j + 1) % d := fun h => hk1 (Fin.ext h)
          have h0 : k.1 ≠ j % d := fun h => hk0 (Fin.ext h)
          simp only [h1, h0, hk1, hk0, ite_false, sub_self, add_zero]
          norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

noncomputable def tour (d : ℕ) (_hd : 2 ≤ d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let N : ℕ := 2 * d
  if t ≤ 0 then vert d 0
  else if 1 ≤ t then vert d 0
  else
    let j : ℕ := Nat.floor ((N : ℝ) * t)
    let u : ℝ := (N : ℝ) * t - (j : ℝ)
    (1 - u) • vert d j + u • vert d (j + 1)

lemma tour_on_seg (d : ℕ) (hd : 2 ≤ d) (j : ℕ) (hj : j < 2 * d) {t : ℝ}
    (ht1 : (j : ℝ) / (2 * d : ℝ) ≤ t) (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ)) :
    tour d hd t =
      (1 - ((2 * d : ℝ) * t - (j : ℝ))) • vert d j +
      ((2 * d : ℝ) * t - (j : ℝ)) • vert d (j + 1) := by
  have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have ht_le1 : t ≤ 1 := by
    refine le_trans ht2 ?_
    rw [div_le_one hNpos]
    exact_mod_cast (show j + 1 ≤ 2 * d by omega)
  by_cases h0 : t = 0
  · subst h0
    have hj0 : j = 0 := by
      have : (j : ℝ) ≤ 0 := by
        have := (div_le_iff₀ hNpos).mp ht1
        linarith
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg j))
    subst hj0
    simp [tour]
  · by_cases h1 : t = 1
    · subst h1
      have hjend : j + 1 = 2 * d := by
        have : (2 * d : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          have := (le_div_iff₀ hNpos).mp ht2
          linarith
        have hle : 2 * d ≤ j + 1 := by exact_mod_cast this
        omega
      have hmul : (2 * d : ℝ) * 1 - (j : ℝ) = 1 := by
        have : (j : ℝ) + 1 = (2 * d : ℝ) := by exact_mod_cast hjend
        linarith
      simp only [tour, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ite_false, le_rfl, ite_true, hmul,
        sub_self, zero_smul, one_smul, zero_add]
      rw [hjend, vert_two_mul]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le1 h1
      by_cases hright : t = ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ)
      · subst hright
        have hNt : (2 * d : ℝ) * (((j + 1 : ℕ) : ℝ) / (2 * d : ℝ)) = ((j + 1 : ℕ) : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hNpos)
        have hfl : Nat.floor ((2 * d : ℝ) * (((j + 1 : ℕ) : ℝ) / (2 * d : ℝ))) = j + 1 := by
          rw [hNt, Nat.floor_natCast]
        have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
        simp only [tour, show ¬ (((j + 1 : ℕ) : ℝ) / (2 * d : ℝ) ≤ 0) by linarith,
          show ¬ ((1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ)) by linarith, ite_false]
        have hcast : ((2 * d : ℕ) : ℝ) = (2 * d : ℝ) := by push_cast; rfl
        rw [hcast, hfl, hNt, hdiff]
        simp
      · have ht_lt_r : t < ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ) := lt_of_le_of_ne ht2 hright
        have hlo : (j : ℝ) ≤ (2 * d : ℝ) * t := by
          have := (div_le_iff₀ hNpos).mp ht1
          linarith
        have hhi : (2 * d : ℝ) * t < ((j + 1 : ℕ) : ℝ) := by
          have := (lt_div_iff₀ hNpos).mp ht_lt_r
          linarith
        have hfl : Nat.floor ((2 * d : ℝ) * t) = j := by
          rw [Nat.floor_eq_iff (by positivity)]
          exact ⟨hlo, by simpa using hhi⟩
        simp only [tour, show ¬ (t ≤ 0) by linarith, show ¬ (1 ≤ t) by linarith, ite_false]
        have hcast : ((2 * d : ℕ) : ℝ) = (2 * d : ℝ) := by push_cast; rfl
        rw [hcast, hfl]

lemma tour_dist_on_seg (d : ℕ) (hd : 2 ≤ d) (j : ℕ) (hj : j < 2 * d) {a b : ℝ}
    (ha1 : (j : ℝ) / (2 * d : ℝ) ≤ a) (hab : a ≤ b) (hb2 : b ≤ ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ)) :
    dist (tour d hd a) (tour d hd b) ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * (b - a) := by
  have ha := tour_on_seg d hd j hj ha1 (le_trans hab hb2)
  have hb := tour_on_seg d hd j hj (le_trans ha1 hab) hb2
  rw [dist_eq_norm, ha, hb]
  have hdiff :
      ((1 - ((2 * d : ℝ) * a - (j : ℝ))) • vert d j +
        ((2 * d : ℝ) * a - (j : ℝ)) • vert d (j + 1)) -
      ((1 - ((2 * d : ℝ) * b - (j : ℝ))) • vert d j +
        ((2 * d : ℝ) * b - (j : ℝ)) • vert d (j + 1)) =
      (-((2 * d : ℝ) * (b - a))) • (vert d (j + 1) - vert d j) := by
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)),
    norm_vert_sub_succ d hd j]
  ring_nf
  exact le_rfl

lemma tour_lipschitz_aux (d : ℕ) (hd : 2 ≤ d) :
    ∀ (m : ℕ) (j₁ j₂ : ℕ), j₁ < 2 * d → j₂ < 2 * d → j₁ ≤ j₂ → j₂ - j₁ = m →
      ∀ {a b : ℝ},
        (j₁ : ℝ) / (2 * d : ℝ) ≤ a → a ≤ ((j₁ + 1 : ℕ) : ℝ) / (2 * d : ℝ) →
        (j₂ : ℝ) / (2 * d : ℝ) ≤ b → b ≤ ((j₂ + 1 : ℕ) : ℝ) / (2 * d : ℝ) →
        a ≤ b →
        dist (tour d hd a) (tour d hd b) ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * (b - a) := by
  intro m
  induction m with
  | zero =>
    intro j₁ j₂ hj₁ hj₂ hle hdiff a b ha1 ha2 hb1 hb2 hab
    have heq : j₁ = j₂ := by omega
    subst heq
    exact tour_dist_on_seg d hd j₁ hj₁ ha1 hab hb2
  | succ m ih =>
    intro j₁ j₂ hj₁ hj₂ hle hdiff a b ha1 ha2 hb1 hb2 hab
    let mid : ℝ := ((j₁ + 1 : ℕ) : ℝ) / (2 * d : ℝ)
    have hmid_le_b : mid ≤ b := by
      refine le_trans ?_ hb1
      have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
      rw [div_le_div_iff_of_pos_right hNpos]
      exact_mod_cast (show j₁ + 1 ≤ j₂ by omega)
    have h1 := tour_dist_on_seg d hd j₁ hj₁ ha1 ha2 le_rfl
    have h2 := ih (j₁ + 1) j₂ (by omega) hj₂ (by omega) (by omega)
      le_rfl (by
        have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hNpos]
        exact_mod_cast (Nat.le_succ (j₁ + 1)))
      hb1 hb2 hmid_le_b
    calc dist (tour d hd a) (tour d hd b)
        ≤ dist (tour d hd a) (tour d hd mid) + dist (tour d hd mid) (tour d hd b) :=
          dist_triangle _ _ _
      _ ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * (mid - a) +
          (2 * d : ℝ) * Real.sqrt (2 * d) * (b - mid) := add_le_add h1 h2
      _ = (2 * d : ℝ) * Real.sqrt (2 * d) * (b - a) := by ring

lemma exists_seg (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < 2 * d ∧ (j : ℝ) / (2 * d : ℝ) ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / (2 * d : ℝ) := by
  have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
  have ht0 : 0 ≤ t := ht.1
  by_cases h1 : t = 1
  · subst h1
    refine ⟨2 * d - 1, by omega, ?_, ?_⟩
    · rw [div_le_one hNpos]
      exact_mod_cast (show 2 * d - 1 ≤ 2 * d by omega)
    · have hcast : ((2 * d - 1 + 1 : ℕ) : ℝ) = (2 * d : ℝ) := by
        have : 2 * d - 1 + 1 = 2 * d := by omega
        rw [this]; push_cast; rfl
      rw [hcast, div_self (ne_of_gt hNpos)]
  · have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
    have hprod_nn : 0 ≤ (2 * d : ℝ) * t := mul_nonneg hNpos.le ht0
    let j := Nat.floor ((2 * d : ℝ) * t)
    have hj_lt : j < 2 * d := by
      have : (2 * d : ℝ) * t < (2 * d : ℝ) := by nlinarith
      exact (Nat.floor_lt hprod_nn).mpr (by exact_mod_cast this)
    refine ⟨j, hj_lt, ?_, ?_⟩
    · rw [div_le_iff₀ hNpos]
      have := Nat.floor_le hprod_nn; linarith
    · rw [le_div_iff₀ hNpos]
      have := (Nat.lt_floor_add_one ((2 * d : ℝ) * t)).le
      push_cast
      linarith

lemma tour_dist_le (d : ℕ) (hd : 2 ≤ d) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    dist (tour d hd a) (tour d hd b) ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * (b - a) := by
  obtain ⟨j₁, hj₁, ha1, ha2⟩ := exists_seg d hd ha
  obtain ⟨j₂, hj₂, hb1, hb2⟩ := exists_seg d hd hb
  by_cases hle : j₁ ≤ j₂
  · exact tour_lipschitz_aux d hd (j₂ - j₁) j₁ j₂ hj₁ hj₂ hle rfl ha1 ha2 hb1 hb2 hab
  · have hgt : j₂ + 1 ≤ j₁ := by omega
    have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
    have hba : b ≤ a := by
      refine le_trans hb2 (le_trans ?_ ha1)
      rw [div_le_div_iff_of_pos_right hNpos]
      exact_mod_cast hgt
    have heq : a = b := le_antisymm hab hba
    subst heq
    simp

lemma tour_continuousOn (d : ℕ) (hd : 2 ≤ d) : ContinuousOn (tour d hd) (Set.Icc 0 1) := by
  let K : NNReal := ⟨(2 * d : ℝ) * Real.sqrt (2 * d), by positivity⟩
  have hlip : LipschitzOnWith K (tour d hd) (Set.Icc 0 1) := by
    intro a ha b hb
    rw [edist_dist, edist_dist]
    have hdist : dist (tour d hd a) (tour d hd b) ≤ (K : ℝ) * dist a b := by
      rcases le_total a b with hab | hba
      · rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
        exact tour_dist_le d hd ha hb hab
      · rw [dist_comm (tour d hd a), Real.dist_eq, abs_of_nonneg (by linarith)]
        exact tour_dist_le d hd hb ha hba
    calc ENNReal.ofReal (dist (tour d hd a) (tour d hd b))
        ≤ ENNReal.ofReal ((K : ℝ) * dist a b) := ENNReal.ofReal_le_ofReal hdist
      _ = (K : ENNReal) * ENNReal.ofReal (dist a b) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  exact hlip.continuousOn

lemma tour_eVariationOn_le (d : ℕ) (hd : 2 ≤ d) :
    eVariationOn (tour d hd) (Set.Icc 0 1) ≤ ENNReal.ofReal ((2 * d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hKeq : (2 * d : ℝ) * Real.sqrt (2 * d) = (2 * d : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (2 * d : ℝ) * Real.sqrt (2 * d) =
        (2 * d : ℝ) ^ (1 : ℝ) * (2 * d : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h1, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * d)]
    norm_num
  rw [← hKeq]
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hmono, hmem⟩ => ?_
  have hKnn : (0 : ℝ) ≤ (2 * d : ℝ) * Real.sqrt (2 * d) := by positivity
  have hsum_real :
      (∑ i ∈ Finset.range n, dist (tour d hd (u (i + 1))) (tour d hd (u i))) ≤
        (2 * d : ℝ) * Real.sqrt (2 * d) := by
    have h1 :
        ∑ i ∈ Finset.range n, dist (tour d hd (u (i + 1))) (tour d hd (u i)) ≤
          ∑ i ∈ Finset.range n, (2 * d : ℝ) * Real.sqrt (2 * d) * (u (i + 1) - u i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [dist_comm]
      exact tour_dist_le d hd (hmem i) (hmem (i + 1)) (hmono (Nat.le_succ i))
    have h2 :
        ∑ i ∈ Finset.range n, (2 * d : ℝ) * Real.sqrt (2 * d) * (u (i + 1) - u i) =
          (2 * d : ℝ) * Real.sqrt (2 * d) * (u n - u 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub]
    have h3 : u n - u 0 ≤ 1 := by linarith [(hmem n).2, (hmem 0).1]
    calc ∑ i ∈ Finset.range n, dist (tour d hd (u (i + 1))) (tour d hd (u i))
        ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * (u n - u 0) := h1.trans h2.le
      _ ≤ (2 * d : ℝ) * Real.sqrt (2 * d) * 1 := mul_le_mul_of_nonneg_left h3 hKnn
      _ = (2 * d : ℝ) * Real.sqrt (2 * d) := mul_one _
  calc ∑ i ∈ Finset.range n, edist (tour d hd (u (i + 1))) (tour d hd (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal (dist (tour d hd (u (i + 1))) (tour d hd (u i))) := by
        simp [edist_dist]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (tour d hd (u (i + 1))) (tour d hd (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    _ ≤ ENNReal.ofReal ((2 * d : ℝ) * Real.sqrt (2 * d)) := ENNReal.ofReal_le_ofReal hsum_real

lemma vert_mem_tour_image (d : ℕ) (hd : 2 ≤ d) (j : ℕ) (hj : j < 2 * d) :
    vert d j ∈ tour d hd '' Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (2 * d : ℝ) := by positivity
  refine ⟨(j : ℝ) / (2 * d : ℝ), ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj.le)⟩, ?_⟩
  have hseg := tour_on_seg d hd j hj le_rfl (by
    rw [div_le_div_iff_of_pos_right hNpos]
    exact_mod_cast Nat.le_succ j)
  rw [hseg, mul_div_cancel₀ _ (ne_of_gt hNpos)]
  simp

lemma sphere_subset_tour_hull (d : ℕ) (hd : 2 ≤ d) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hsum_sq : ∑ k : Fin d, (x k) ^ 2 = 1 := by
    have h1 := congrArg (fun r : ℝ => r ^ 2) hx
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hcs : (∑ k : Fin d, |x k|) ≤ Real.sqrt d := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun k => |x k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs, hsum_sq] at hsq
    have hnn : 0 ≤ ∑ k : Fin d, |x k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1) := by
    have hv0 : vert d 0 ∈ convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1) :=
      subset_convexHull ℝ _ (vert_mem_tour_image d hd 0 (by omega))
    have hvd : vert d d ∈ convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1) :=
      subset_convexHull ℝ _ (vert_mem_tour_image d hd d (by omega))
    have hcomb := (convex_convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1)) hv0 hvd
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero_eq : (1 / 2 : ℝ) • vert d 0 + (1 / 2 : ℝ) • vert d d = 0 := by
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vert_apply,
        Nat.zero_mod, show (0 : ℕ) < d by omega, ite_true,
        show d % (2 * d) = d from Nat.mod_eq_of_lt (by omega), Nat.mod_self,
        lt_irrefl, ite_false]
      split_ifs <;> ring
    rwa [hzero_eq] at hcomb
  let w : Option (Fin d) → ℝ := fun o =>
    match o with
    | none => 1 - (∑ k : Fin d, |x k|) / Real.sqrt d
    | some k => |x k| / Real.sqrt d
  let p : Option (Fin d) → EuclideanSpace ℝ (Fin d) := fun o =>
    match o with
    | none => 0
    | some k => if 0 ≤ x k then vert d k.1 else vert d (d + k.1)
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w o := by
    intro o _
    cases o with
    | none =>
      simp only [w, sub_nonneg]
      exact (div_le_one hsqrt_pos).mpr hcs
    | some k =>
      simp only [w]
      exact div_nonneg (abs_nonneg _) hsqrt_pos.le
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, ← Finset.sum_div]
    ring
  have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))),
      p o ∈ convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1) := by
    intro o _
    cases o with
    | none => exact hzero_mem
    | some k =>
      simp only [p]
      split_ifs
      · exact subset_convexHull ℝ _ (vert_mem_tour_image d hd k.1 (by omega))
      · exact subset_convexHull ℝ _ (vert_mem_tour_image d hd (d + k.1) (by omega))
  have hmem := (convex_convexHull ℝ (tour d hd '' Set.Icc (0 : ℝ) 1)).sum_mem hw_nn hw_sum hp_mem
  have hx_eq : (∑ o ∈ (Finset.univ : Finset (Option (Fin d))), w o • p o) = x := by
    rw [Fintype.sum_option]
    simp only [w, p, smul_zero, zero_add]
    ext i
    have hsum_apply :
        (∑ k : Fin d, (|x k| / Real.sqrt d) • (if 0 ≤ x k then vert d k.1 else vert d (d + k.1))) i =
        ∑ k : Fin d, (|x k| / Real.sqrt d) * (if 0 ≤ x k then vert d k.1 else vert d (d + k.1)) i := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ => rfl
    rw [hsum_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hxi : 0 ≤ x i
      · have hmod : i.1 % (2 * d) = i.1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : i.1 % d = i.1 := Nat.mod_eq_of_lt i.2
        simp only [hxi, ite_true, vert_apply, hmod, hmod2, i.2]
        rw [abs_of_nonneg hxi, div_mul_cancel₀ _ (ne_of_gt hsqrt_pos)]
      · have hmod : (d + i.1) % (2 * d) = d + i.1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (d + i.1) % d = i.1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
        have hnotlt : ¬ (d + i.1 < d) := by omega
        simp only [hxi, ite_false, vert_apply, hmod, hmod2, hnotlt, ite_true]
        rw [abs_of_neg (lt_of_not_ge hxi), mul_neg, div_mul_cancel₀ _ (ne_of_gt hsqrt_pos), neg_neg]
    · intro k _ hki
      have hne_val : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm
      by_cases hxk : 0 ≤ x k
      · have hmod2 : k.1 % d = k.1 := Nat.mod_eq_of_lt k.2
        simp [hxk, vert_apply, hmod2, hne_val]
      · have hmod2 : (d + k.1) % d = k.1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt k.2]
        simp [hxk, vert_apply, hmod2, hne_val]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rwa [hx_eq] at hmem

theorem upper_proof : Boundless.Problems.Curated.SphereInspectionLinearLength.Upper := by
  intro d hd
  refine ⟨tour d hd, tour_continuousOn d hd, ?_, tour_eVariationOn_le d hd, sphere_subset_tour_hull d hd⟩
  simp [tour]

end SphereInspectionUpper

theorem BR.solution : Boundless.Problems.Curated.SphereInspectionLinearLength.Upper :=
  SphereInspectionUpper.upper_proof
