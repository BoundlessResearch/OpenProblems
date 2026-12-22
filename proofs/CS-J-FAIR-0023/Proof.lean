import Boundless.Problems.Fair.MultigroupOverlappingRates
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Boundless.Problems.Fair.MultigroupOverlappingRates

open MeasureTheory Set

section Proof

open Classical

/-! No.No.No. Part A: Finite-support probability measure integration -/

private lemma integral_eq_finset_sum_of_supp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Finset ℝ} (hs : μ (↑s : Set ℝ)ᶜ = 0) (g : ℝ → ℝ) :
    Integrable g μ ∧ ∫ y, g y ∂μ = ∑ x ∈ s, (μ {x}).toReal * g x := by
  let h : ℝ → ℝ := fun y => ∑ x ∈ s, ({x} : Set ℝ).indicator (fun _ => g x) y
  have h_ae : g =ᵐ[μ] h := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hs
    intro hys
    apply hy
    have hys' : y ∈ s := Finset.mem_coe.mp hys
    change g y = ∑ x ∈ s, ({x} : Set ℝ).indicator (fun _ => g x) y
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [Set.indicator_of_notMem, hxy.symm]
    · intro hy'
      exact absurd hys' hy'
  have hint_term : ∀ x ∈ s, Integrable (({x} : Set ℝ).indicator (fun _ => g x)) μ := fun x _ =>
    (integrable_const (g x)).indicator (measurableSet_singleton x)
  have hsum_both : ∀ t : Finset ℝ,
      (∀ x ∈ t, Integrable (({x} : Set ℝ).indicator (fun _ => g x)) μ) →
      Integrable (fun y => ∑ x ∈ t, ({x} : Set ℝ).indicator (fun _ => g x) y) μ ∧
      ∫ y, (∑ x ∈ t, ({x} : Set ℝ).indicator (fun _ => g x) y) ∂μ =
        ∑ x ∈ t, ∫ y, ({x} : Set ℝ).indicator (fun _ => g x) y ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha ih =>
      intro ht
      have ha_int := ht a (Finset.mem_insert_self a t)
      have ht_int := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
      have hfun : (fun y => ∑ x ∈ insert a t, ({x} : Set ℝ).indicator (fun _ => g x) y) =
          fun y => ({a} : Set ℝ).indicator (fun _ => g a) y +
            ∑ x ∈ t, ({x} : Set ℝ).indicator (fun _ => g x) y := by
        ext y; exact Finset.sum_insert ha
      rw [hfun]
      refine ⟨ha_int.add ht_int.1, ?_⟩
      rw [integral_add ha_int ht_int.1, ht_int.2, Finset.sum_insert ha]
  have ⟨hint_h, hint_eq⟩ := hsum_both s hint_term
  refine ⟨hint_h.congr h_ae.symm, ?_⟩
  rw [integral_congr_ae h_ae, hint_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const (g x) (measurableSet_singleton x)]
  simp [Measure.real_def, smul_eq_mul]

private lemma integral_dirac_eq (x₀ : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(Measure.dirac x₀) = f x₀ := by
  simp

/-! No.No.No. Part B: Greedy Neyman–Pearson curve on sorted finite atoms -/

private def cum {N : ℕ} (w : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin N, if i.val < j then w i else 0

private lemma cum_zero {N : ℕ} (w : Fin N → ℝ) : cum w 0 = 0 := by
  simp [cum]

private lemma cum_full {N : ℕ} (w : Fin N → ℝ) : cum w N = ∑ i : Fin N, w i := by
  unfold cum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma cum_succ {N : ℕ} (w : Fin N → ℝ) {j : ℕ} (hj : j < N) :
    cum w (j + 1) = cum w j + w ⟨j, hj⟩ := by
  unfold cum
  have hdiff : ∀ i : Fin N,
      (if i.val < j + 1 then w i else 0) =
        (if i.val < j then w i else 0) + (if i = ⟨j, hj⟩ then w i else 0) := by
    intro i
    by_cases hlt : i.val < j
    · have hne : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : i.val = j
      · have hi : i = ⟨j, hj⟩ := Fin.ext heq
        simp [hi]
      · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
        simp [hlt, show ¬ i.val < j + 1 by omega, hne]
  rw [Finset.sum_congr rfl (fun i _ => hdiff i), Finset.sum_add_distrib]
  simp

private lemma cum_mono {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cum w) := by
  intro j₁ j₂ hj
  unfold cum
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : i.val < j₁
  · simp [h1, lt_of_lt_of_le h1 hj]
  · by_cases h2 : i.val < j₂
    · simp [h1, h2, hw i]
    · simp [h1, h2]

private noncomputable def greedyU {N : ℕ} (w : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  min (w i) (max 0 (t - cum w i.val))

private lemma greedyU_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ℝ) (i : Fin N) :
    0 ≤ greedyU w t i :=
  le_min (hw i) (le_max_left 0 _)

private lemma greedyU_le_w {N : ℕ} (w : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    greedyU w t i ≤ w i :=
  min_le_left _ _

private lemma sum_greedyU_prefix {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ j : ℕ, j ≤ N → (∑ i : Fin N, if i.val < j then greedyU w t i else 0) = min (cum w j) t := by
  intro j hj
  induction j with
  | zero =>
    simp [cum_zero, min_eq_left ht]
  | succ j ih =>
    have hjlt : j < N := Nat.lt_of_succ_le hj
    have hstep : (∑ i : Fin N, if i.val < j + 1 then greedyU w t i else 0) =
        (∑ i : Fin N, if i.val < j then greedyU w t i else 0) + greedyU w t ⟨j, hjlt⟩ := by
      have hdiff : ∀ i : Fin N,
          (if i.val < j + 1 then greedyU w t i else 0) =
            (if i.val < j then greedyU w t i else 0) + (if i = ⟨j, hjlt⟩ then greedyU w t i else 0) := by
        intro i
        by_cases hlt : i.val < j
        · have hne : i ≠ ⟨j, hjlt⟩ := fun h => by subst h; exact lt_irrefl _ hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : i.val = j
          · have hi : i = ⟨j, hjlt⟩ := Fin.ext heq
            simp [hi]
          · have hne : i ≠ ⟨j, hjlt⟩ := fun h => heq (congrArg Fin.val h)
            simp [hlt, show ¬ i.val < j + 1 by omega, hne]
      rw [Finset.sum_congr rfl (fun i _ => hdiff i), Finset.sum_add_distrib]
      simp
    rw [hstep, ih (Nat.le_of_succ_le hj), cum_succ w hjlt]
    unfold greedyU
    have hwj : 0 ≤ w ⟨j, hjlt⟩ := hw ⟨j, hjlt⟩
    rcases le_total t (cum w j) with h1 | h1
    · rw [min_eq_right h1, max_eq_left (sub_nonpos.mpr h1), min_eq_right hwj, add_zero,
        min_eq_right (le_trans h1 (le_add_of_nonneg_right hwj))]
    · rw [min_eq_left h1, max_eq_right (sub_nonneg.mpr h1)]
      rcases le_total (w ⟨j, hjlt⟩) (t - cum w j) with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith)]
      · rw [min_eq_right h2, min_eq_right (by linarith)]
        ring

private lemma sum_greedyU_eq {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin N, w i = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin N, greedyU w t i = t := by
  have h := sum_greedyU_prefix hw ht.1 N le_rfl
  have hlhs : (∑ i : Fin N, if i.val < N then greedyU w t i else 0) = ∑ i : Fin N, greedyU w t i :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hlhs, cum_full, hw1, min_eq_right ht.2] at h
  exact h

private noncomputable def greedyVal {N : ℕ} (a w : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, greedyU w t i * a i

private noncomputable def supportLine {N : ℕ} (a w : Fin N → ℝ) (j : Fin N) (t : ℝ) : ℝ :=
  (∑ i : Fin N, if i.val < j.val then w i * a i else 0) + a j * (t - cum w j.val)

private lemma supportLine_le_greedyVal {N : ℕ} {a w : Fin N → ℝ} (ha : Monotone a)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin N, w i = 1) (j : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    supportLine a w j t ≤ greedyVal a w t := by
  have hsum_u : ∑ i : Fin N, greedyU w t i = t := sum_greedyU_eq hw hw1 ht
  have hdiff : greedyVal a w t - supportLine a w j t =
      ∑ i : Fin N,
        if i.val < j.val then (w i - greedyU w t i) * (a j - a i)
        else greedyU w t i * (a i - a j) := by
    unfold greedyVal supportLine cum
    have hmul : a j * (t - ∑ i : Fin N, if i.val < j.val then w i else 0) =
        ∑ i : Fin N, (a j * greedyU w t i - a j * (if i.val < j.val then w i else 0)) := by
      calc a j * (t - ∑ i : Fin N, if i.val < j.val then w i else 0)
          = a j * t - a j * (∑ i : Fin N, if i.val < j.val then w i else 0) := mul_sub _ _ _
        _ = a j * (∑ i : Fin N, greedyU w t i) - a j * (∑ i : Fin N, if i.val < j.val then w i else 0) := by
            rw [hsum_u]
        _ = ∑ i : Fin N, (a j * greedyU w t i - a j * (if i.val < j.val then w i else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : i.val < j.val
    · simp [hlt]; ring
    · simp [hlt]; ring
  have hnn : 0 ≤ greedyVal a w t - supportLine a w j t := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (greedyU_le_w w t i))
        (sub_nonneg.mpr (ha (le_of_lt (show i < j from hlt))))
    · simp only [hlt, ↓reduceIte]
      have hge : j ≤ i := not_lt.mp hlt
      exact mul_nonneg (greedyU_nonneg hw t i) (sub_nonneg.mpr (ha hge))
  linarith

private lemma greedyVal_eq_supportLine_on_cell {N : ℕ} {a w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (j : Fin N) {t : ℝ} (ht : t ∈ Icc (cum w j.val) (cum w (j.val + 1))) :
    greedyVal a w t = supportLine a w j t := by
  unfold greedyVal supportLine
  have hterm : ∀ i : Fin N, greedyU w t i * a i =
      (if i.val < j.val then w i * a i else 0) +
      (if i = j then a j * (t - cum w j.val) else 0) := by
    intro i
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      have hci : cum w (i.val + 1) ≤ cum w j.val := cum_mono hw (Nat.succ_le_of_lt hlt)
      have hle : w i ≤ t - cum w i.val := by
        have h1 := cum_succ w i.isLt
        linarith [ht.1]
      have hmax : max 0 (t - cum w i.val) = t - cum w i.val := max_eq_right (le_trans (hw i) hle)
      simp [hlt, hne, greedyU, hmax, min_eq_left hle]
    · by_cases heq : i = j
      · subst heq
        have h1 : 0 ≤ t - cum w i.val := sub_nonneg.mpr ht.1
        have h2 : t - cum w i.val ≤ w i := by
          have hs := cum_succ w i.isLt
          linarith [ht.2]
        simp [greedyU, max_eq_right h1, min_eq_right h2, mul_comm]
      · have hgt : j.val + 1 ≤ i.val := by
          have hne_val : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        have hci : cum w (j.val + 1) ≤ cum w i.val := cum_mono hw hgt
        have hle0 : t - cum w i.val ≤ 0 := by linarith [ht.2]
        simp [hlt, heq, greedyU, max_eq_left hle0, min_eq_right (hw i)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  simp

private lemma exists_cell_for_point {N : ℕ} {w : Fin N → ℝ} (_ : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin N, w i = 1) (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin N, t ∈ Icc (cum w j.val) (cum w (j.val + 1)) := by
  suffices ∀ m : ℕ, (hm : m ≤ N) → 0 < m → t ∈ Icc (0 : ℝ) (cum w m) →
      ∃ j : Fin N, j.val < m ∧ t ∈ Icc (cum w j.val) (cum w (j.val + 1)) by
    obtain ⟨j, _, hj⟩ := this N le_rfl hN (by rw [cum_full, hw1]; exact ht)
    exact ⟨j, hj⟩
  intro m hm hm_pos
  induction m with
  | zero => exact absurd hm_pos (lt_irrefl 0)
  | succ m ih =>
    intro htm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨⟨0, hm⟩, Nat.zero_lt_one, by simpa [cum_zero] using htm⟩
    · rcases le_total t (cum w m) with hle | hge
      · obtain ⟨j, hjlt, hj⟩ := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0) ⟨htm.1, hle⟩
        exact ⟨j, Nat.lt_succ_of_lt hjlt, hj⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, ⟨hge, htm.2⟩⟩

/-- Abel summation optimality: the greedy allocation minimizes `∑ b_i a_i` over `0 ≤ b_i ≤ w_i`,
`∑ b_i = t` when `a` is monotone. -/
private lemma greedyVal_le_sum {N : ℕ} {a w b : Fin N → ℝ} (ha : Monotone a)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin N, w i = 1)
    (hb0 : ∀ i, 0 ≤ b i) (hbw : ∀ i, b i ≤ w i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hbt : ∑ i : Fin N, b i = t) :
    greedyVal a w t ≤ ∑ i : Fin N, b i * a i := by
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hw1
  let d : Fin N → ℝ := fun i => b i - greedyU w t i
  let D : ℕ → ℝ := fun k => ∑ i : Fin N, if i.val < k then d i else 0
  have hD_le : ∀ k : ℕ, k ≤ N → D k ≤ 0 := by
    intro k hk
    have hB_le_c : (∑ i : Fin N, if i.val < k then b i else 0) ≤ cum w k := by
      unfold cum
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact hbw i
      · exact le_rfl
    have hB_le_t : (∑ i : Fin N, if i.val < k then b i else 0) ≤ t := by
      rw [← hbt]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · exact hb0 i
    have hU := sum_greedyU_prefix hw ht.1 k hk
    have hD_eq : D k = (∑ i : Fin N, if i.val < k then b i else 0) -
        (∑ i : Fin N, if i.val < k then greedyU w t i else 0) := by
      unfold D d
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hD_eq, hU]
    exact sub_nonpos.mpr (le_min hB_le_c hB_le_t)
  have hDN : D N = 0 := by
    have h1 : D N = (∑ i : Fin N, b i) - ∑ i : Fin N, greedyU w t i := by
      unfold D d
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [h1, hbt, sum_greedyU_eq hw hw1 ht, sub_self]
  have hAbel : ∀ k : ℕ, (hk : k ≤ N) → 0 < k →
      D k * a ⟨k - 1, by omega⟩ ≤ ∑ i : Fin N, if i.val < k then d i * a i else 0 := by
    intro k hk hk_pos
    induction k with
    | zero => exact absurd hk_pos (lt_irrefl 0)
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hstep : ∀ f : Fin N → ℝ, (∑ i : Fin N, if i.val < 1 then f i else 0) = f ⟨0, hk⟩ := by
          intro f
          rw [Finset.sum_eq_single ⟨0, hk⟩]
          · simp
          · intro i _ hne
            have hne0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
            simp [show ¬ i.val < 1 by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [Nat.add_sub_cancel, D]
        rw [hstep d, hstep (fun i => d i * a i)]
      · have hk_pos' : 0 < k := Nat.pos_of_ne_zero hk0
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have hih := ih hk_le hk_pos'
        have hD_succ : D (k + 1) = D k + d ⟨k, hk⟩ := by
          unfold D
          have hdiff : ∀ i : Fin N,
              (if i.val < k + 1 then d i else 0) =
                (if i.val < k then d i else 0) + (if i = ⟨k, hk⟩ then d i else 0) := by
            intro i
            by_cases hlt : i.val < k
            · have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hlt, Nat.lt_succ_of_lt hlt, hne]
            · by_cases heq : i.val = k
              · have hi : i = ⟨k, hk⟩ := Fin.ext heq
                simp [hi]
              · have hne : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                simp [hlt, show ¬ i.val < k + 1 by omega, hne]
          rw [Finset.sum_congr rfl (fun i _ => hdiff i), Finset.sum_add_distrib]
          simp
        have hS_succ : (∑ i : Fin N, if i.val < k + 1 then d i * a i else 0) =
            (∑ i : Fin N, if i.val < k then d i * a i else 0) + d ⟨k, hk⟩ * a ⟨k, hk⟩ := by
          have hdiff : ∀ i : Fin N,
              (if i.val < k + 1 then d i * a i else 0) =
                (if i.val < k then d i * a i else 0) + (if i = ⟨k, hk⟩ then d i * a i else 0) := by
            intro i
            by_cases hlt : i.val < k
            · have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
              simp [hlt, Nat.lt_succ_of_lt hlt, hne]
            · by_cases heq : i.val = k
              · have hi : i = ⟨k, hk⟩ := Fin.ext heq
                simp [hi]
              · have hne : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
                simp [hlt, show ¬ i.val < k + 1 by omega, hne]
          rw [Finset.sum_congr rfl (fun i _ => hdiff i), Finset.sum_add_distrib]
          simp
        have ha_le : a ⟨k - 1, by omega⟩ ≤ a ⟨k, hk⟩ := ha (by change k - 1 ≤ k; omega)
        have hDk_nonpos : D k ≤ 0 := hD_le k hk_le
        have hterm_nn : 0 ≤ (-D k) * (a ⟨k, hk⟩ - a ⟨k - 1, by omega⟩) :=
          mul_nonneg (neg_nonneg.mpr hDk_nonpos) (sub_nonneg.mpr ha_le)
        simp only [Nat.add_sub_cancel]
        rw [hS_succ, hD_succ]
        linarith
  have hfinal := hAbel N le_rfl hN
  rw [hDN, zero_mul] at hfinal
  have hsum_d : (∑ i : Fin N, if i.val < N then d i * a i else 0) =
      (∑ i : Fin N, b i * a i) - greedyVal a w t := by
    unfold greedyVal d
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]; ring
  rw [hsum_d] at hfinal
  linarith

private lemma convexOn_greedyVal {N : ℕ} {a w : Fin N → ℝ} (ha : Monotone a)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin N, w i = 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (greedyVal a w) := by
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hw1
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hcomb : α * x + β * y ∈ Icc (0 : ℝ) 1 :=
    convex_Icc 0 1 hx hy hα hβ hαβ
  obtain ⟨j, hj⟩ := exists_cell_for_point hw hw1 hN hcomb
  have heq := greedyVal_eq_supportLine_on_cell (a := a) hw j hj
  have hxle := supportLine_le_greedyVal ha hw hw1 j hx
  have hyle := supportLine_le_greedyVal ha hw hw1 j hy
  have haff : supportLine a w j (α * x + β * y) =
      α * supportLine a w j x + β * supportLine a w j y := by
    unfold supportLine
    have : α * x + β * y - cum w j.val = α * (x - cum w j.val) + β * (y - cum w j.val) := by
      calc α * x + β * y - cum w j.val
          = α * x + β * y - (α + β) * cum w j.val := by rw [hαβ, one_mul]
        _ = α * (x - cum w j.val) + β * (y - cum w j.val) := by ring
    rw [this]
    calc (∑ i : Fin N, if i.val < j.val then w i * a i else 0) +
          a j * (α * (x - cum w j.val) + β * (y - cum w j.val))
        = (α + β) * (∑ i : Fin N, if i.val < j.val then w i * a i else 0) +
          a j * (α * (x - cum w j.val) + β * (y - cum w j.val)) := by rw [hαβ, one_mul]
      _ = α * ((∑ i : Fin N, if i.val < j.val then w i * a i else 0) + a j * (x - cum w j.val)) +
          β * ((∑ i : Fin N, if i.val < j.val then w i * a i else 0) + a j * (y - cum w j.val)) := by
            ring
  simp only [smul_eq_mul]
  rw [heq, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hxle hα) (mul_le_mul_of_nonneg_left hyle hβ)

private lemma piecewiseLinearOn_greedyVal {N : ℕ} {a w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin N, w i = 1) :
    PiecewiseLinearOn (greedyVal a w) 0 1 := by
  refine ⟨N, fun j => cum w j.val, cum_zero w, ?_, ?_, ?_⟩
  · simp [Fin.last, cum_full, hw1]
  · intro j₁ j₂ hj
    exact cum_mono hw hj
  · intro i
    refine ⟨a i, (∑ l : Fin N, if l.val < i.val then w l * a l else 0) - a i * cum w i.val, ?_⟩
    intro t ht
    have ht' : t ∈ Icc (cum w i.val) (cum w (i.val + 1)) := by
      simpa using ht
    rw [greedyVal_eq_supportLine_on_cell hw i ht']
    unfold supportLine
    ring

/-! No.No.No. Part C: Connecting `psi P a t` to `greedyVal` -/

private lemma psi_structure {k : ℕ} (P : Population k) (hfin : FiniteSupport P) (a : Fin k) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ β ∈ Acceptance,
      ∫ s, β s ∂(P.μ a) = t ∧ ∫ s, β s * (1 - 2 * s) ∂(P.μ a) = psi P a t) ∧
    (∀ β ∈ Acceptance, ∀ t ∈ Icc (0 : ℝ) 1, ∫ s, β s ∂(P.μ a) = t →
      psi P a t ≤ ∫ s, β s * (1 - 2 * s) ∂(P.μ a)) ∧
    ConvexOn ℝ (Icc (0 : ℝ) 1) (psi P a) ∧
    PiecewiseLinearOn (psi P a) 0 1 := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  obtain ⟨s, hs⟩ := hfin a
  let L : List ℝ := s.val.sort (fun x y => y ≤ x)
  have hcoe : (L : Multiset ℝ) = s.val := Multiset.sort_eq s.val (fun x y => y ≤ x)
  have hnodup : L.Nodup := by
    rw [← Multiset.coe_nodup, hcoe]
    exact s.nodup
  have hsorted : L.Pairwise (fun x y => y ≤ x) := Multiset.pairwise_sort s.val (fun x y => y ≤ x)
  let N : ℕ := L.length
  let x : Fin N → ℝ := fun i => L.get i
  let slope : Fin N → ℝ := fun i => 1 - 2 * x i
  let w : Fin N → ℝ := fun i => (P.μ a {x i}).toReal
  have hx_inj : Function.Injective x := List.nodup_iff_injective_get.mp hnodup
  have hslope_mono : Monotone slope := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hxy : x j ≤ x i := List.pairwise_iff_get.mp hsorted i j hlt
      dsimp only [slope]
      linarith
  have hw_nn : ∀ i, 0 ≤ w i := fun i => ENNReal.toReal_nonneg
  have hsum_eq : ∀ g : ℝ → ℝ, ∑ y ∈ s, (P.μ a {y}).toReal * g y = ∑ i : Fin N, w i * g (x i) := by
    intro g
    symm
    refine Finset.sum_bij (fun i _ => x i) ?_ ?_ ?_ ?_
    · intro i _
      have hmemM : x i ∈ (L : Multiset ℝ) := Multiset.mem_coe.mpr (List.get_mem L i)
      rw [hcoe] at hmemM
      exact hmemM
    · intro i₁ _ i₂ _ hEq
      exact hx_inj hEq
    · intro y hy
      have hmemM : y ∈ (L : Multiset ℝ) := by rw [hcoe]; exact hy
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp hmemM)
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _
      rfl
  have hint_eq : ∀ g : ℝ → ℝ, ∫ y, g y ∂(P.μ a) = ∑ i : Fin N, w i * g (x i) := fun g => by
    rw [(integral_eq_finset_sum_of_supp hs g).2, hsum_eq g]
  have hw1 : ∑ i : Fin N, w i = 1 := by
    have h := hint_eq (fun _ => (1 : ℝ))
    simp at h
    exact h.symm
  have hpsi_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      psi P a t = greedyVal slope w t ∧
      (∃ β ∈ Acceptance, ∫ y, β y ∂(P.μ a) = t ∧
        ∫ y, β y * (1 - 2 * y) ∂(P.μ a) = greedyVal slope w t) ∧
      (∀ β' ∈ Acceptance, ∫ y, β' y ∂(P.μ a) = t →
        greedyVal slope w t ≤ ∫ y, β' y * (1 - 2 * y) ∂(P.μ a)) := by
    intro t ht
    let β : ℝ → ℝ := fun y =>
      ∑ i : Fin N, ({x i} : Set ℝ).indicator
        (fun _ => if w i = 0 then 0 else greedyU w t i / w i) y
    have hβ_meas : Measurable β := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact measurable_const.indicator (measurableSet_singleton (x i))
    have hβ_at : ∀ i : Fin N, β (x i) = if w i = 0 then 0 else greedyU w t i / w i := by
      intro i
      dsimp only [β]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : x i ≠ x j := fun h => hji (hx_inj h.symm)
        simp [Set.indicator_of_notMem, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hβ_mem : ∀ y, β y ∈ Icc (0 : ℝ) 1 := by
      intro y
      by_cases hy : ∃ i : Fin N, y = x i
      · rcases hy with ⟨i, rfl⟩
        rw [hβ_at i]
        split_ifs with hwi
        · exact ⟨le_rfl, zero_le_one⟩
        · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
          exact ⟨div_nonneg (greedyU_nonneg hw_nn t i) hwi_pos.le,
            (div_le_one hwi_pos).mpr (greedyU_le_w w t i)⟩
      · have hzero : β y = 0 := by
          dsimp only [β]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : y ≠ x i := fun h => hy ⟨i, h⟩
          simp [Set.indicator_of_notMem, hne]
        rw [hzero]
        exact ⟨le_rfl, zero_le_one⟩
    have hβ_acc : β ∈ Acceptance := ⟨hβ_meas, hβ_mem⟩
    have hmul_β : ∀ i : Fin N, w i * β (x i) = greedyU w t i := by
      intro i
      rw [hβ_at i]
      split_ifs with hwi
      · have hle : greedyU w t i ≤ 0 := hwi ▸ greedyU_le_w w t i
        have hge : 0 ≤ greedyU w t i := greedyU_nonneg hw_nn t i
        linarith
      · exact mul_div_cancel₀ _ hwi
    have hβ_rate : ∫ y, β y ∂(P.μ a) = t := by
      rw [hint_eq β, Finset.sum_congr rfl (fun i _ => hmul_β i)]
      exact sum_greedyU_eq hw_nn hw1 ht
    have hβ_obj : ∫ y, β y * (1 - 2 * y) ∂(P.μ a) = greedyVal slope w t := by
      rw [hint_eq (fun y => β y * (1 - 2 * y))]
      unfold greedyVal
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, hmul_β i]
    have hlb_fn : ∀ β' ∈ Acceptance, ∫ y, β' y ∂(P.μ a) = t →
        greedyVal slope w t ≤ ∫ y, β' y * (1 - 2 * y) ∂(P.μ a) := by
      intro β' hβ'acc hβ'rate
      rw [hint_eq (fun y => β' y * (1 - 2 * y))]
      have heq_sum : (∑ i : Fin N, w i * (β' (x i) * (1 - 2 * x i))) =
          ∑ i : Fin N, (w i * β' (x i)) * slope i :=
        Finset.sum_congr rfl fun i _ => by dsimp only [slope]; ring
      rw [heq_sum]
      refine greedyVal_le_sum hslope_mono hw_nn hw1
        (fun i => mul_nonneg (hw_nn i) (hβ'acc.2 (x i)).1)
        (fun i => by
          calc w i * β' (x i) ≤ w i * 1 := mul_le_mul_of_nonneg_left (hβ'acc.2 (x i)).2 (hw_nn i)
            _ = w i := mul_one _)
        ht (by rw [← hint_eq β']; exact hβ'rate)
    have hlb : ∀ v ∈ (fun β' => ∫ y, β' y * (1 - 2 * y) ∂(P.μ a)) ''
        {β' | β' ∈ Acceptance ∧ ∫ y, β' y ∂(P.μ a) = t}, greedyVal slope w t ≤ v := by
      rintro _ ⟨β', ⟨hβ'acc, hβ'rate⟩, rfl⟩
      exact hlb_fn β' hβ'acc hβ'rate
    have hpsi : psi P a t = greedyVal slope w t := by
      unfold psi
      apply le_antisymm
      · exact csInf_le ⟨greedyVal slope w t, hlb⟩ ⟨β, ⟨hβ_acc, hβ_rate⟩, hβ_obj⟩
      · exact le_csInf ⟨greedyVal slope w t, ⟨β, ⟨hβ_acc, hβ_rate⟩, hβ_obj⟩⟩ hlb
    exact ⟨hpsi, ⟨β, hβ_acc, hβ_rate, hβ_obj⟩, hlb_fn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hpsi, ⟨β, hβacc, hβrate, hβobj⟩, _⟩ := hpsi_eq t ht
    exact ⟨β, hβacc, hβrate, hβobj.trans hpsi.symm⟩
  · intro β hβ t ht hrate
    obtain ⟨hpsi, _, hlb⟩ := hpsi_eq t ht
    rw [hpsi]
    exact hlb β hβ hrate
  · have hconv := convexOn_greedyVal hslope_mono hw_nn hw1
    refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
    have hcomb : α * x + β * y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hα hβ hαβ
    simp only [smul_eq_mul]
    rw [(hpsi_eq _ hcomb).1, (hpsi_eq x hx).1, (hpsi_eq y hy).1]
    simpa [smul_eq_mul] using hconv.2 hx hy hα hβ hαβ
  · obtain ⟨n, bp, h0, h1, hmono, hcell⟩ := piecewiseLinearOn_greedyVal hw_nn hw1
    refine ⟨n, bp, h0, h1, hmono, fun i => ?_⟩
    obtain ⟨c, d, hcd⟩ := hcell i
    refine ⟨c, d, fun t ht => ?_⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (h0 ▸ hmono (Fin.zero_le _)) ht.1,
       le_trans ht.2 (h1 ▸ hmono (Fin.le_last _))⟩
    rw [(hpsi_eq t ht01).1]
    exact hcd t ht

/-! No.No.No. Part D: Algebra of `PiecewiseLinearOn` and minimum attainment -/

private lemma piecewiseLinearOn_const (c : ℝ) : PiecewiseLinearOn (fun _ => c) 0 1 := by
  refine ⟨1, fun i => if i.val = 0 then 0 else 1, by simp, by simp [Fin.last], ?_, ?_⟩
  · intro i j hij
    have hi : i.val ≤ 1 := by omega
    have hj : j.val ≤ 1 := by omega
    have hij' : i.val ≤ j.val := hij
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · norm_num
    · exfalso; omega
    · exact le_rfl
  · intro _
    exact ⟨0, c, fun _ _ => by ring⟩

private lemma piecewiseLinearOn_const_mul {f : ℝ → ℝ} (c : ℝ)
    (hf : PiecewiseLinearOn f 0 1) : PiecewiseLinearOn (fun t => c * f t) 0 1 := by
  obtain ⟨n, x, h0, h1, hmono, hcell⟩ := hf
  refine ⟨n, x, h0, h1, hmono, fun i => ?_⟩
  obtain ⟨a, b, hab⟩ := hcell i
  exact ⟨c * a, c * b, fun t ht => by dsimp only; rw [hab t ht]; ring⟩

private lemma piecewiseLinearOn_add {f g : ℝ → ℝ}
    (hf : PiecewiseLinearOn f 0 1) (hg : PiecewiseLinearOn g 0 1) :
    PiecewiseLinearOn (fun t => f t + g t) 0 1 := by
  obtain ⟨n₁, x, hx0, hx1, hxmono, hxcell⟩ := hf
  obtain ⟨n₂, y, hy0, hy1, hymono, hycell⟩ := hg
  let B : Finset ℝ := Finset.univ.image x ∪ Finset.univ.image y
  have h0B : (0 : ℝ) ∈ B := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hx0⟩)
  have h1B : (1 : ℝ) ∈ B := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last n₁, Finset.mem_univ _, hx1⟩)
  have hB_sub : ∀ b ∈ B, b ∈ Icc (0 : ℝ) 1 := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb1
      exact ⟨hx0 ▸ hxmono (Fin.zero_le i), hx1 ▸ hxmono (Fin.le_last i)⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb2
      exact ⟨hy0 ▸ hymono (Fin.zero_le j), hy1 ▸ hymono (Fin.le_last j)⟩
  let L : List ℝ := B.val.sort (· ≤ ·)
  have hcoe : (L : Multiset ℝ) = B.val := Multiset.sort_eq B.val (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort B.val (· ≤ ·)
  have hLne : 0 < L.length := List.length_pos_of_mem (Multiset.mem_coe.mp (hcoe.symm ▸ Finset.mem_val.mpr h0B))
  let M : ℕ := L.length - 1
  have hM1 : M + 1 = L.length := Nat.sub_add_cancel hLne
  let z : Fin (M + 1) → ℝ := fun i => L.get (i.cast hM1)
  have hzmono : Monotone z := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hsorted (i.cast hM1) (j.cast hM1) hlt
  have hzmem : ∀ i : Fin (M + 1), z i ∈ B := fun i =>
    Finset.mem_val.mp (hcoe ▸ Multiset.mem_coe.mpr (List.get_mem L (i.cast hM1)))
  have hz0 : z 0 = 0 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp (hcoe.symm ▸ Finset.mem_val.mpr h0B))
      rw [← hi]
      exact hzmono (Fin.zero_le (i.cast hM1.symm))
    · exact (hB_sub _ (hzmem 0)).1
  have hz1 : z (Fin.last M) = 1 := by
    apply le_antisymm
    · exact (hB_sub _ (hzmem (Fin.last M))).2
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp (hcoe.symm ▸ Finset.mem_val.mpr h1B))
      rw [← hi]
      exact hzmono (Fin.le_last (i.cast hM1.symm))
  have hfit : ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), u 0 = 0 → u (Fin.last n) = 1 → Monotone u →
      (∀ j, u j ∈ B) → ∀ i : Fin M,
        ∃ j : Fin n, Icc (z i.castSucc) (z i.succ) ⊆ Icc (u j.castSucc) (u j.succ) := by
    intro n u hu0 hu1 humono huB i
    have hne0 : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have : (0 : ℝ) = 1 := by simpa [Fin.last] using hu0.symm.trans hu1
      linarith
    by_cases htriv : z i.castSucc = z i.succ
    · have h01 : z i.castSucc ∈ Icc (0 : ℝ) 1 := hB_sub _ (hzmem i.castSucc)
      suffices ∀ m : ℕ, (hm : m ≤ n) → 0 < m → z i.castSucc ∈ Icc (0 : ℝ) (u ⟨m, by omega⟩) →
          ∃ j : Fin n, j.val < m ∧ z i.castSucc ∈ Icc (u j.castSucc) (u j.succ) by
        obtain ⟨j, _, hj⟩ := this n le_rfl hne0 ⟨h01.1, by simpa [Fin.last] using hu1.symm ▸ h01.2⟩
        refine ⟨j, fun t ht => ?_⟩
        have ht_eq : t = z i.castSucc := le_antisymm (ht.2.trans (le_of_eq htriv.symm)) ht.1
        rw [ht_eq]; exact hj
      intro m hm hm_pos
      induction m with
      | zero => exact absurd hm_pos (lt_irrefl 0)
      | succ m ih =>
        intro hzm
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨⟨0, hm⟩, Nat.zero_lt_one, by simpa [hu0] using hzm⟩
        · rcases le_total (z i.castSucc) (u ⟨m, by omega⟩) with hle | hge
          · obtain ⟨j, hjlt, hj⟩ := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0) ⟨hzm.1, hle⟩
            exact ⟨j, Nat.lt_succ_of_lt hjlt, hj⟩
          · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, ⟨hge, hzm.2⟩⟩
    · have hnoB : ∀ b ∈ B, b ≤ z i.castSucc ∨ z i.succ ≤ b := by
        intro b hb
        obtain ⟨l, hl⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp (hcoe.symm ▸ Finset.mem_val.mpr hb))
        let l' : Fin (M + 1) := l.cast hM1.symm
        have hl' : z l' = b := hl
        rw [← hl']
        by_cases hli : l'.val ≤ i.val
        · exact Or.inl (hzmono (show l' ≤ i.castSucc from hli))
        · exact Or.inr (hzmono (show i.succ ≤ l' by change i.val + 1 ≤ l'.val; omega))
      suffices ∀ m : ℕ, (hm : m ≤ n) → 0 < m → z i.succ ≤ u ⟨m, by omega⟩ →
          ∃ j : Fin n, j.val < m ∧ u j.castSucc ≤ z i.castSucc ∧ z i.succ ≤ u j.succ by
        obtain ⟨j, _, hj1, hj2⟩ := this n le_rfl hne0 (by
          have : u ⟨n, by omega⟩ = 1 := hu1
          rw [this]; exact (hB_sub _ (hzmem i.succ)).2)
        exact ⟨j, fun t ht => ⟨le_trans hj1 ht.1, le_trans ht.2 hj2⟩⟩
      intro m hm hm_pos
      induction m with
      | zero => exact absurd hm_pos (lt_irrefl 0)
      | succ m ih =>
        intro hzm
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨⟨0, hm⟩, Nat.zero_lt_one,
            by rw [show (⟨0, hm⟩ : Fin n).castSucc = 0 from rfl, hu0]; exact (hB_sub _ (hzmem i.castSucc)).1,
            hzm⟩
        · rcases hnoB (u ⟨m, by omega⟩) (huB ⟨m, by omega⟩) with hle | hge
          · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hle, hzm⟩
          · obtain ⟨j, hjlt, hj1, hj2⟩ := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0) hge
            exact ⟨j, Nat.lt_succ_of_lt hjlt, hj1, hj2⟩
  refine ⟨M, z, hz0, hz1, hzmono, fun i => ?_⟩
  obtain ⟨j₁, hj₁⟩ := hfit n₁ x hx0 hx1 hxmono
    (fun j => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) i
  obtain ⟨j₂, hj₂⟩ := hfit n₂ y hy0 hy1 hymono
    (fun j => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)) i
  obtain ⟨c₁, d₁, hcd₁⟩ := hxcell j₁
  obtain ⟨c₂, d₂, hcd₂⟩ := hycell j₂
  refine ⟨c₁ + c₂, d₁ + d₂, fun t ht => ?_⟩
  dsimp only
  rw [hcd₁ t (hj₁ ht), hcd₂ t (hj₂ ht)]
  ring

private lemma piecewiseLinearOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, PiecewiseLinearOn (f i) 0 1) :
    PiecewiseLinearOn (fun t => ∑ i ∈ s, f i t) 0 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using piecewiseLinearOn_const 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [heq]
    exact piecewiseLinearOn_add h1 h2

private lemma piecewiseLinearOn_attains_min {f : ℝ → ℝ} (hf : PiecewiseLinearOn f 0 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t = sInf (f '' Icc (0 : ℝ) 1) := by
  obtain ⟨n, x, h0, h1, hmono, hcell⟩ := hf
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin (n + 1) => f (x j))
    ⟨0, Finset.mem_univ _⟩
  have hj₀_mem : x j₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨h0 ▸ hmono (Fin.zero_le j₀), h1 ▸ hmono (Fin.le_last j₀)⟩
  have hlb : ∀ t ∈ Icc (0 : ℝ) 1, f (x j₀) ≤ f t := by
    intro t ht
    by_cases hn0 : n = 0
    · subst hn0
      have : (0 : ℝ) = 1 := by simpa [Fin.last] using h0.symm.trans h1
      linarith
    · have hloc : ∃ i : Fin n, t ∈ Icc (x i.castSucc) (x i.succ) := by
        suffices ∀ m : ℕ, (hm : m ≤ n) → 0 < m → t ∈ Icc (0 : ℝ) (x ⟨m, by omega⟩) →
            ∃ i : Fin n, i.val < m ∧ t ∈ Icc (x i.castSucc) (x i.succ) by
          obtain ⟨i, _, hi⟩ := this n le_rfl (Nat.pos_of_ne_zero hn0) ⟨ht.1, by simpa [Fin.last] using h1.symm ▸ ht.2⟩
          exact ⟨i, hi⟩
        intro m hm hm_pos
        induction m with
        | zero => exact absurd hm_pos (lt_irrefl 0)
        | succ m ih =>
          intro htm
          by_cases hm0 : m = 0
          · subst hm0
            exact ⟨⟨0, hm⟩, Nat.zero_lt_one, by simpa [h0] using htm⟩
          · rcases le_total t (x ⟨m, by omega⟩) with hle | hge
            · obtain ⟨i, hilt, hi⟩ := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0) ⟨htm.1, hle⟩
              exact ⟨i, Nat.lt_succ_of_lt hilt, hi⟩
            · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, ⟨hge, htm.2⟩⟩
      obtain ⟨i, hi⟩ := hloc
      obtain ⟨c, d, hcd⟩ := hcell i
      have hfi0 : f (x j₀) ≤ f (x i.castSucc) := hj₀ i.castSucc (Finset.mem_univ _)
      have hfi1 : f (x j₀) ≤ f (x i.succ) := hj₀ i.succ (Finset.mem_univ _)
      have hle_t : min (f (x i.castSucc)) (f (x i.succ)) ≤ f t := by
        rw [hcd t hi, hcd (x i.castSucc) ⟨le_rfl, hmono (Fin.castSucc_le_succ i)⟩,
          hcd (x i.succ) ⟨hmono (Fin.castSucc_le_succ i), le_rfl⟩]
        rcases le_total 0 c with hc | hc
        · exact le_trans (min_le_left _ _) (by nlinarith [hi.1])
        · exact le_trans (min_le_right _ _) (by nlinarith [hi.2])
      exact le_trans (le_min hfi0 hfi1) hle_t
  refine ⟨x j₀, hj₀_mem, ?_⟩
  apply le_antisymm
  · exact le_csInf ⟨f (x j₀), ⟨x j₀, hj₀_mem, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hlb t ht)
  · exact csInf_le ⟨f (x j₀), by rintro _ ⟨t, ht, rfl⟩; exact hlb t ht⟩ ⟨x j₀, hj₀_mem, rfl⟩

/-! No.No.No. Part E: Risk decomposition for finite-support populations -/

private lemma risk_eq_qbar_add {k : ℕ} (P : Population k) (hfin : FiniteSupport P) (r : Rule k) :
    risk P r = qbar P + ∑ a : Fin k, P.π a * ∫ t, r.α a t * (1 - 2 * t) ∂(P.μ a) := by
  unfold risk qbar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  obtain ⟨s, hs⟩ := hfin a
  have h1 := (integral_eq_finset_sum_of_supp hs (fun t => t)).1
  have h2 := (integral_eq_finset_sum_of_supp hs (fun t => r.α a t * (1 - 2 * t))).1
  have hpt : (fun t => r.α a t * (1 - t) + (1 - r.α a t) * t) =
      fun t => t + r.α a t * (1 - 2 * t) := by
    ext t; ring
  rw [hpt, integral_add h1 h2, mul_add]

private lemma rate_mem_Icc {k : ℕ} (P : Population k) (hfin : FiniteSupport P)
    (r : Rule k) (a : Fin k) : rate P r a ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  obtain ⟨s, hs⟩ := hfin a
  have hint := (integral_eq_finset_sum_of_supp hs (r.α a)).1
  unfold rate
  constructor
  · have h0 := integral_mono (integrable_const (0 : ℝ)) hint (fun t => (r.mem a t).1)
    simpa using h0
  · have h1 := integral_mono hint (integrable_const (1 : ℝ)) (fun t => (r.mem a t).2)
    simpa using h1

end Proof

/-- Complete proof of CS-J-FAIR-0023 `Goal`: DP-optimal risk equals `q̄ + min_{[0,1]} program`,
the minimum is attained, and `program` is convex and piecewise linear on `[0, 1]`. -/
theorem goal_true : Goal := by
  intro k P hfin
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h := P.π_sum
    simp at h
  have hpsi := fun a => psi_structure P hfin a
  -- Piecewise linearity of `program P` on `[0, 1]`.
  have hPL : PiecewiseLinearOn (program P) 0 1 := by
    unfold program
    exact piecewiseLinearOn_finset_sum Finset.univ (fun a t => P.π a * psi P a t)
      (fun a _ => piecewiseLinearOn_const_mul (P.π a) (hpsi a).2.2.2)
  -- Minimum attainment of `program P` on `[0, 1]`.
  have hMin : ∃ t ∈ Icc (0 : ℝ) 1, program P t = sInf (program P '' Icc (0 : ℝ) 1) :=
    piecewiseLinearOn_attains_min hPL
  -- Convexity of `program P` on `[0, 1]`.
  have hConv : ConvexOn ℝ (Icc (0 : ℝ) 1) (program P) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
    unfold program
    simp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hca := (hpsi a).2.2.1.2 hx hy hα hβ hαβ
    simp only [smul_eq_mul] at hca
    calc P.π a * psi P a (α * x + β * y)
        ≤ P.π a * (α * psi P a x + β * psi P a y) :=
          mul_le_mul_of_nonneg_left hca (P.π_nonneg a)
      _ = α * (P.π a * psi P a x) + β * (P.π a * psi P a y) := by ring
  -- Equality `bayesDP P = qbar P + sInf (program P '' Icc 0 1)`.
  have hEq : bayesDP P = qbar P + sInf (program P '' Icc (0 : ℝ) 1) := by
    obtain ⟨tStar, htStar, hprog_min⟩ := hMin
    -- Build the DP rule attaining `qbar P + program P t` for any `t ∈ [0, 1]`.
    have hex_rule : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : Rule k, r.DP P ∧ risk P r = qbar P + program P t := by
      intro t ht
      have hchoose : ∀ a : Fin k, ∃ β ∈ Acceptance,
          ∫ s, β s ∂(P.μ a) = t ∧ ∫ s, β s * (1 - 2 * s) ∂(P.μ a) = psi P a t :=
        fun a => (hpsi a).1 t ht
      choose β hβ_acc hβ_rate hβ_obj using hchoose
      let r : Rule k := ⟨β, fun a => (hβ_acc a).1, fun a => (hβ_acc a).2⟩
      refine ⟨r, ?_, ?_⟩
      · intro a b
        unfold rate
        rw [hβ_rate a, hβ_rate b]
      · rw [risk_eq_qbar_add P hfin r]
        unfold program
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hβ_obj a]
    -- Every DP rule has risk `≥ qbar P + sInf (program P '' Icc 0 1)`.
    have hbdd_prog : BddBelow (program P '' Icc (0 : ℝ) 1) := by
      obtain ⟨n, x, h0, h1, hmono, hcell⟩ := hPL
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin (n + 1) => program P (x j))
        ⟨0, Finset.mem_univ _⟩
      refine ⟨program P (x j₀), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      by_cases hn0 : n = 0
      · subst hn0
        have : (0 : ℝ) = 1 := by simpa [Fin.last] using h0.symm.trans h1
        linarith
      · have hloc : ∃ i : Fin n, t ∈ Icc (x i.castSucc) (x i.succ) := by
          suffices ∀ m : ℕ, (hm : m ≤ n) → 0 < m → t ∈ Icc (0 : ℝ) (x ⟨m, by omega⟩) →
              ∃ i : Fin n, i.val < m ∧ t ∈ Icc (x i.castSucc) (x i.succ) by
            obtain ⟨i, _, hi⟩ := this n le_rfl (Nat.pos_of_ne_zero hn0) ⟨ht.1, by simpa [Fin.last] using h1.symm ▸ ht.2⟩
            exact ⟨i, hi⟩
          intro m hm hm_pos
          induction m with
          | zero => exact absurd hm_pos (lt_irrefl 0)
          | succ m ih =>
            intro htm
            by_cases hm0 : m = 0
            · subst hm0
              exact ⟨⟨0, hm⟩, Nat.zero_lt_one, by simpa [h0] using htm⟩
            · rcases le_total t (x ⟨m, by omega⟩) with hle | hge
              · obtain ⟨i, hilt, hi⟩ := ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hm0) ⟨htm.1, hle⟩
                exact ⟨i, Nat.lt_succ_of_lt hilt, hi⟩
              · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, ⟨hge, htm.2⟩⟩
        obtain ⟨i, hi⟩ := hloc
        obtain ⟨c, d, hcd⟩ := hcell i
        have hfi0 : program P (x j₀) ≤ program P (x i.castSucc) := hj₀ i.castSucc (Finset.mem_univ _)
        have hfi1 : program P (x j₀) ≤ program P (x i.succ) := hj₀ i.succ (Finset.mem_univ _)
        have hle_t : min (program P (x i.castSucc)) (program P (x i.succ)) ≤ program P t := by
          rw [hcd t hi, hcd (x i.castSucc) ⟨le_rfl, hmono (Fin.castSucc_le_succ i)⟩,
            hcd (x i.succ) ⟨hmono (Fin.castSucc_le_succ i), le_rfl⟩]
          rcases le_total 0 c with hc | hc
          · exact le_trans (min_le_left _ _) (by nlinarith [hi.1])
          · exact le_trans (min_le_right _ _) (by nlinarith [hi.2])
        exact le_trans (le_min hfi0 hfi1) hle_t
    have hlb_dp : ∀ v ∈ risk P '' {r | r.DP P}, qbar P + sInf (program P '' Icc (0 : ℝ) 1) ≤ v := by
      rintro _ ⟨r, hrDP, rfl⟩
      let a₀ : Fin k := ⟨0, hk_pos⟩
      let t₀ : ℝ := rate P r a₀
      have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := rate_mem_Icc P hfin r a₀
      have hrisk_ge : qbar P + program P t₀ ≤ risk P r := by
        rw [risk_eq_qbar_add P hfin r]
        unfold program
        refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
        have hrate_a : ∫ s, r.α a s ∂(P.μ a) = t₀ := hrDP a a₀
        have hpsi_le := (hpsi a).2.1 (r.α a) ⟨r.meas a, r.mem a⟩ t₀ ht₀ hrate_a
        exact mul_le_mul_of_nonneg_left hpsi_le (P.π_nonneg a)
      have hinf_le : sInf (program P '' Icc (0 : ℝ) 1) ≤ program P t₀ :=
        csInf_le hbdd_prog ⟨t₀, ht₀, rfl⟩
      linarith
    obtain ⟨rStar, hrStarDP, hrStarRisk⟩ := hex_rule tStar htStar
    unfold bayesDP
    apply le_antisymm
    · rw [← hprog_min, ← hrStarRisk]
      exact csInf_le ⟨qbar P + sInf (program P '' Icc (0 : ℝ) 1), hlb_dp⟩ ⟨rStar, hrStarDP, rfl⟩
    · exact le_csInf ⟨risk P rStar, ⟨rStar, hrStarDP, rfl⟩⟩ hlb_dp
  exact ⟨hEq, hMin, hConv, hPL⟩

/-- Complete proof of CS-J-FAIR-0023 `Lower`: for every `k ≥ 2`, the balanced `Dirac(0)/Dirac(1)`
population attains demographic parity cost `1 / 2`. -/
theorem lower_true : Lower := by
  intro k hk
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let P : Population k :=
    { π := fun a => if a = i0 then (1 / 2 : ℝ) else if a = i1 then (1 / 2 : ℝ) else 0
      π_nonneg := fun a => by split_ifs <;> norm_num
      π_sum := by
        have h1 : ∑ a : Fin k, (if a = i0 then (1 / 2 : ℝ) else if a = i1 then (1 / 2 : ℝ) else 0) =
            (∑ a : Fin k, if a = i0 then (1 / 2 : ℝ) else 0) +
            (∑ a : Fin k, if a = i1 then (1 / 2 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h0 : a = i0
          · subst h0; simp [hi01]
          · by_cases h1 : a = i1
            · subst h1; simp [h0]
            · simp [h0, h1]
        rw [h1]
        simp
        norm_num
      μ := fun a => if a = i0 then Measure.dirac 0 else Measure.dirac 1
      prob := fun a => by split_ifs <;> infer_instance
      supp := fun a => by
        split_ifs
        · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
          simp
        · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
          simp }
  refine ⟨P, ?_⟩
  have hrisk_eval : ∀ r : Rule k, risk P r = (1 / 2 : ℝ) * r.α i0 0 + (1 / 2 : ℝ) * (1 - r.α i1 1) := by
    intro r
    unfold risk
    have hsplit : ∀ a : Fin k,
        P.π a * ∫ t, (r.α a t * (1 - t) + (1 - r.α a t) * t) ∂(P.μ a) =
          (if a = i0 then (1 / 2 : ℝ) * r.α i0 0 else 0) +
          (if a = i1 then (1 / 2 : ℝ) * (1 - r.α i1 1) else 0) := by
      intro a
      by_cases h0 : a = i0
      · subst h0
        simp [P, hi01]
      · by_cases h1 : a = i1
        · subst h1
          simp [P, h0]
        · simp [P, h0, h1]
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib]
    simp
  have hrate0 : ∀ r : Rule k, rate P r i0 = r.α i0 0 := fun r => by
    unfold rate
    simp [P]
  have hrate1 : ∀ r : Rule k, rate P r i1 = r.α i1 1 := fun r => by
    unfold rate
    simp [P, hi01.symm]
  -- `bayes P = 0` (attained by `α i0 _ = 0`, `α a _ = 1` for `a ≠ i0`).
  have hbayes : bayes P = 0 := by
    let rOpt : Rule k :=
      { α := fun a _ => if a = i0 then 0 else 1
        meas := fun a => by split_ifs <;> exact measurable_const
        mem := fun a _ => by split_ifs <;> norm_num }
    have hrOpt : risk P rOpt = 0 := by
      rw [hrisk_eval rOpt]
      simp [rOpt, hi01.symm]
    have hlb : ∀ v ∈ risk P '' univ, (0 : ℝ) ≤ v := by
      rintro _ ⟨r, _, rfl⟩
      rw [hrisk_eval r]
      have h0 := (r.mem i0 0).1
      have h1 := (r.mem i1 1).2
      linarith
    unfold bayes
    apply le_antisymm
    · rw [← hrOpt]
      exact csInf_le ⟨0, hlb⟩ ⟨rOpt, trivial, rfl⟩
    · exact le_csInf ⟨0, ⟨rOpt, trivial, hrOpt⟩⟩ hlb
  -- Every DP rule has risk `1 / 2`, so `bayesDP P = 1 / 2`.
  have hbayesDP : bayesDP P = 1 / 2 := by
    let rConst : Rule k :=
      { α := fun _ _ => 0
        meas := fun _ => measurable_const
        mem := fun _ _ => by norm_num }
    have hrConstDP : rConst.DP P := fun a b => by
      unfold rate
      simp [rConst]
    have hconst_risk : ∀ r : Rule k, r.DP P → risk P r = 1 / 2 := by
      intro r hrDP
      have heq : r.α i0 0 = r.α i1 1 := by
        rw [← hrate0 r, ← hrate1 r]
        exact hrDP i0 i1
      rw [hrisk_eval r, heq]
      ring
    have hset : risk P '' {r | r.DP P} = {1 / 2} := by
      ext v
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact Set.mem_singleton_iff.mpr (hconst_risk r hr)
      · intro hv
        rw [Set.mem_singleton_iff.mp hv]
        exact ⟨rConst, hrConstDP, hconst_risk rConst hrConstDP⟩
    unfold bayesDP
    rw [hset, csInf_singleton]
  unfold cost
  rw [hbayesDP, hbayes, sub_zero]

end Boundless.Problems.Fair.MultigroupOverlappingRates

theorem BR.solution : Boundless.Problems.Fair.MultigroupOverlappingRates.Goal :=
  Boundless.Problems.Fair.MultigroupOverlappingRates.goal_true
