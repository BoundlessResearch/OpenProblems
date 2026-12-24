import Boundless.Problems.Fair.IncompatibilityPriceUnified
import Mathlib.Tactic

open Finset Set Boundless.Problems.Fair.IncompatibilityPriceUnified

private noncomputable def pop0 : Population 2 where
  π := fun _ => 1 / 2
  π_mem := fun _ => ⟨by norm_num, by norm_num⟩
  π_sum := by norm_num
  w := fun a => if a then ![3 / 5, 2 / 5] else ![3 / 4, 1 / 4]
  w_nonneg := by
    intro a x
    cases a <;> fin_cases x <;> norm_num
  w_sum := by
    intro a
    cases a <;> simp [Fin.sum_univ_two] <;> norm_num
  η := fun _ => ![1, 0]
  η_mem := by
    intro a x
    fin_cases x <;> norm_num

private lemma baseRate_pop0_false : baseRate pop0 false = 3 / 4 := by
  unfold baseRate pop0
  simp [Fin.sum_univ_two]

private lemma baseRate_pop0_true : baseRate pop0 true = 3 / 5 := by
  unfold baseRate pop0
  simp [Fin.sum_univ_two]

private lemma totalAcc_le_one {m : ℕ} (P : Population m) (α : Bool → Fin m → ℝ)
    (hα : α ∈ Rules m) : totalAcc P α ≤ 1 := by
  have hacc : ∀ a, acc P α a ≤ 1 := by
    intro a
    unfold acc
    calc
      ∑ x, P.w a x * (P.η a x * α a x + (1 - P.η a x) * (1 - α a x))
          ≤ ∑ x, P.w a x * 1 := by
            apply Finset.sum_le_sum
            intro x _
            have hw := P.w_nonneg a x
            have hη := P.η_mem a x
            have ha := hα a x
            have h1 : P.η a x * α a x + (1 - P.η a x) * (1 - α a x) ≤ 1 := by
              nlinarith [hη.1, hη.2, ha.1, ha.2]
            exact mul_le_mul_of_nonneg_left h1 hw
      _ = 1 := by simp [P.w_sum a]
  unfold totalAcc
  rw [Fintype.sum_bool]
  have hπ0 := P.π_mem false
  have hπ1 := P.π_mem true
  nlinarith [P.π_sum, hπ0.1, hπ1.1, hacc false, hacc true]

private lemma bddAbove_img {m : ℕ} (P : Population m) (S : Set Def) :
    BddAbove (totalAcc P '' {α | α ∈ Rules m ∧ ∀ d ∈ S, Satisfies P α d}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨α, ⟨hα, _⟩, rfl⟩
  exact totalAcc_le_one P α hα

private lemma dea_totalAcc_eq_half {m : ℕ} (P : Population m)
    (hq : ∀ a, baseRate P a ∈ Ioo (0 : ℝ) 1)
    (hne : baseRate P false ≠ baseRate P true)
    (α : Bool → Fin m → ℝ)
    (hD : Satisfies P α .D) (hE : Satisfies P α .E) (hA : Satisfies P α .A) :
    totalAcc P α = 1 / 2 := by
  have hsel : ∀ a, selRate P α a =
      baseRate P a * tpr P α a + (1 - baseRate P a) * fpr P α a := by
    intro a
    have hqa : baseRate P a ≠ 0 := ne_of_gt (hq a).1
    have h1qa : 1 - baseRate P a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hq a).2)
    unfold selRate tpr fpr
    rw [mul_div_cancel₀ _ hqa, mul_div_cancel₀ _ h1qa, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hacc : ∀ a, acc P α a =
      baseRate P a * tpr P α a + (1 - baseRate P a) * (1 - fpr P α a) := by
    intro a
    have hqa : baseRate P a ≠ 0 := ne_of_gt (hq a).1
    have h1qa : 1 - baseRate P a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hq a).2)
    unfold acc tpr fpr
    have hsum1 : ∑ x, P.w a x * (1 - P.η a x) = 1 - baseRate P a := by
      unfold baseRate
      calc
        ∑ x, P.w a x * (1 - P.η a x) = ∑ x, (P.w a x - P.w a x * P.η a x) := by
          apply Finset.sum_congr rfl; intro x _; ring
        _ = (∑ x, P.w a x) - ∑ x, P.w a x * P.η a x := Finset.sum_sub_distrib _ _
        _ = 1 - ∑ x, P.w a x * P.η a x := by rw [P.w_sum a]
    rw [mul_div_cancel₀ _ hqa]
    have h2 : (1 - baseRate P a) * (1 - (∑ x, P.w a x * (1 - P.η a x) * α a x) / (1 - baseRate P a)) =
        (1 - baseRate P a) - ∑ x, P.w a x * (1 - P.η a x) * α a x := by
      field_simp [h1qa]
    rw [h2, ← hsum1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  dsimp [Satisfies] at hD hE hA
  have htf : tpr P α false = fpr P α false := by
    have hs0 := hsel false
    have hs1 := hsel true
    rw [← hE.1, ← hE.2] at hs1
    have hdiff : (baseRate P false - baseRate P true) * (tpr P α false - fpr P α false) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact sub_eq_zero.mp h
  have ht_half : tpr P α false = 1 / 2 := by
    have ha0 := hacc false
    have ha1 := hacc true
    rw [← hE.1, ← hE.2] at ha1
    rw [← htf] at ha0 ha1
    have hdiff : (baseRate P false - baseRate P true) * (2 * tpr P α false - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  have ha0 : acc P α false = 1 / 2 := by
    rw [hacc false, ← htf, ht_half]; ring
  have ha1 : acc P α true = 1 / 2 := by
    rw [hacc true, ← hE.1, ← hE.2, ← htf, ht_half]; ring
  unfold totalAcc
  rw [Fintype.sum_bool, ha0, ha1]
  linarith [P.π_sum]

private lemma best_dea_eq_half : best pop0 {.D, .E, .A} = 1 / 2 := by
  have hq : ∀ a, baseRate pop0 a ∈ Ioo (0 : ℝ) 1 := by
    intro a; cases a
    · rw [baseRate_pop0_false]; norm_num
    · rw [baseRate_pop0_true]; norm_num
  have hne : baseRate pop0 false ≠ baseRate pop0 true := by
    rw [baseRate_pop0_false, baseRate_pop0_true]; norm_num
  have hmem : (1 / 2 : ℝ) ∈ totalAcc pop0 '' {α | α ∈ Rules 2 ∧ ∀ d ∈ ({.D, .E, .A} : Set Def), Satisfies pop0 α d} := by
    refine ⟨fun _ _ => 1 / 2, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · intro d hd
      rcases hd with rfl | rfl | rfl
      · unfold Satisfies selRate pop0; simp [Fin.sum_univ_two]; norm_num
      · unfold Satisfies tpr fpr baseRate pop0; simp [Fin.sum_univ_two]; norm_num
      · unfold Satisfies acc pop0; simp [Fin.sum_univ_two]; norm_num
    · unfold totalAcc acc pop0; simp [Fin.sum_univ_two]; norm_num
  unfold best
  apply le_antisymm
  · apply csSup_le ⟨1 / 2, hmem⟩
    rintro _ ⟨α, ⟨_, hS⟩, rfl⟩
    have h := dea_totalAcc_eq_half pop0 hq hne α (hS .D (by simp)) (hS .E (by simp)) (hS .A (by simp))
    linarith
  · exact le_csSup (bddAbove_img pop0 {.D, .E, .A}) hmem

theorem BR.solution : Boundless.Problems.Fair.IncompatibilityPriceUnified.Goal := by
  refine ⟨2, pop0, ?_, ?_, ?_⟩
  · intro a; cases a
    · rw [baseRate_pop0_false]; norm_num
    · rw [baseRate_pop0_true]; norm_num
  · rw [baseRate_pop0_false, baseRate_pop0_true]; norm_num
  · have hDE : (1 / 2 : ℝ) < best pop0 {.D, .E} := by
      have hw : (27 / 40 : ℝ) ≤ best pop0 {.D, .E} := by
        unfold best
        apply le_csSup (bddAbove_img pop0 {.D, .E})
        refine ⟨fun _ _ => 1, ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
        · intro d hd
          rcases hd with rfl | rfl
          · unfold Satisfies selRate pop0; simp [Fin.sum_univ_two]; norm_num
          · unfold Satisfies tpr fpr baseRate pop0; simp [Fin.sum_univ_two]; norm_num
        · unfold totalAcc acc pop0; simp [Fin.sum_univ_two]; norm_num
      linarith
    have hDA : (1 / 2 : ℝ) < best pop0 {.D, .A} := by
      have hw : (3 / 4 : ℝ) ≤ best pop0 {.D, .A} := by
        unfold best
        apply le_csSup (bddAbove_img pop0 {.D, .A})
        refine ⟨fun a => if a then ![17 / 24, 3 / 16] else ![2 / 3, 0], ⟨?_, ?_⟩, ?_⟩
        · intro a x; cases a <;> fin_cases x <;> norm_num
        · intro d hd
          rcases hd with rfl | rfl
          · unfold Satisfies selRate pop0; simp [Fin.sum_univ_two]; norm_num
          · unfold Satisfies acc pop0; simp [Fin.sum_univ_two]; norm_num
        · unfold totalAcc acc pop0; simp [Fin.sum_univ_two]; norm_num
      linarith
    have hEA : (1 / 2 : ℝ) < best pop0 {.E, .A} := by
      have hw : (1 : ℝ) ≤ best pop0 {.E, .A} := by
        unfold best
        apply le_csSup (bddAbove_img pop0 {.E, .A})
        refine ⟨fun _ => ![1, 0], ⟨?_, ?_⟩, ?_⟩
        · intro a x; fin_cases x <;> norm_num
        · intro d hd
          rcases hd with rfl | rfl
          · unfold Satisfies tpr fpr baseRate pop0; simp [Fin.sum_univ_two]
          · unfold Satisfies acc pop0; simp [Fin.sum_univ_two]; norm_num
        · unfold totalAcc acc pop0; simp [Fin.sum_univ_two]; norm_num
      linarith
    unfold price
    rw [best_dea_eq_half]
    simp only [max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
