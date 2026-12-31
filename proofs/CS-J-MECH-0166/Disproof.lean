import Boundless.Problems.Curated.BidMonotonicityMid1ForVickreyNearestCoreS
import Mathlib

open DriveCurated.Batch234.TC1196

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace BR.MECH0166

/-- Winners `0..5` bid on single items `{j}`; losers `6..9` bid on bundles all containing item `0`. -/
def bnd : Fin 10 → Finset (Fin 6) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 2}, {0, 1, 3, 4}, {0, 2, 3, 4}, {0, 3, 4, 5}]

def A : AuctionSpec 10 6 := ⟨bnd⟩

def W : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}
def S6 : Finset (Fin 10) := {6, 3, 4, 5}
def S7 : Finset (Fin 10) := {7, 2, 5}
def S8 : Finset (Fin 10) := {8, 1, 5}
def S9 : Finset (Fin 10) := {9, 1, 2}

def b : Fin 10 → ℝ := ![20, 20, 20, 20, 20, 20, 39, 65, 65, 65]
def b2 : Fin 10 → ℝ := fun j => if j = 0 then b 0 + 1 else b j

lemma b2_val : b2 = ![21, 20, 20, 20, 20, 20, 39, 65, 65, 65] := by
  funext j; fin_cases j <;> simp [b2, b] <;> norm_num

lemma feas_cases (C : Finset (Fin 10)) (h : FeasibleCoalition A C) :
    C ⊆ W ∨ C ⊆ S6 ∨ C ⊆ S7 ∨ C ⊆ S8 ∨ C ⊆ S9 := by
  by_cases h6 : (6 : Fin 10) ∈ C
  · right; left
    intro x hx
    by_cases hx6 : x = 6
    · subst hx6; decide
    have hd := h 6 h6 x hx (Ne.symm hx6)
    fin_cases x <;> first | decide | (exfalso; revert hd; decide) | exact absurd rfl hx6
  by_cases h7 : (7 : Fin 10) ∈ C
  · right; right; left
    intro x hx
    by_cases hx7 : x = 7
    · subst hx7; decide
    have hd := h 7 h7 x hx (Ne.symm hx7)
    fin_cases x <;> first | decide | (exfalso; revert hd; decide) | exact absurd rfl hx7
  by_cases h8 : (8 : Fin 10) ∈ C
  · right; right; right; left
    intro x hx
    by_cases hx8 : x = 8
    · subst hx8; decide
    have hd := h 8 h8 x hx (Ne.symm hx8)
    fin_cases x <;> first | decide | (exfalso; revert hd; decide) | exact absurd rfl hx8
  by_cases h9 : (9 : Fin 10) ∈ C
  · right; right; right; right
    intro x hx
    by_cases hx9 : x = 9
    · subst hx9; decide
    have hd := h 9 h9 x hx (Ne.symm hx9)
    fin_cases x <;> first | decide | (exfalso; revert hd; decide) | exact absurd rfl hx9
  left
  intro x hx
  fin_cases x <;> first | decide | exact absurd hx h6 | exact absurd hx h7 | exact absurd hx h8 |
    exact absurd hx h9

lemma sum_mono (bb : Fin 10 → ℝ) (hb : ∀ x, 0 ≤ bb x) {T S : Finset (Fin 10)} (h : T ⊆ S) :
    ∑ x ∈ T, bb x ≤ ∑ x ∈ S, bb x :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hb x)

lemma sumW (f : Fin 10 → ℝ) : ∑ x ∈ W, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [W, Finset.sum_insert]; ring
lemma sumS6 (f : Fin 10 → ℝ) : ∑ x ∈ S6, f x = f 6 + f 3 + f 4 + f 5 := by
  simp [S6, Finset.sum_insert]; ring
lemma sumS7 (f : Fin 10 → ℝ) : ∑ x ∈ S7, f x = f 7 + f 2 + f 5 := by
  simp [S7, Finset.sum_insert]; ring
lemma sumS8 (f : Fin 10 → ℝ) : ∑ x ∈ S8, f x = f 8 + f 1 + f 5 := by
  simp [S8, Finset.sum_insert]; ring
lemma sumS9 (f : Fin 10 → ℝ) : ∑ x ∈ S9, f x = f 9 + f 1 + f 2 := by
  simp [S9, Finset.sum_insert]; ring

/-- Generic efficiency / VCG upper bound: a feasible coalition avoiding `j ∈ W`. -/
lemma welfare_avoid (bb : Fin 10 → ℝ) (hb : ∀ x, 0 ≤ bb x) (wm : ℝ)
    (h6 : bb 6 + bb 3 + bb 4 + bb 5 ≤ wm) (h7 : bb 7 + bb 2 + bb 5 ≤ wm)
    (h8 : bb 8 + bb 1 + bb 5 ≤ wm) (h9 : bb 9 + bb 1 + bb 2 ≤ wm)
    (j : Fin 10) (hj : j ∈ W) (hW : coalitionWelfare bb (W.erase j) ≤ wm)
    (T : Finset (Fin 10)) (hT : FeasibleCoalition A T) (hjT : j ∉ T) :
    coalitionWelfare bb T ≤ wm := by
  unfold coalitionWelfare at *
  rcases feas_cases T hT with h | h | h | h | h
  · have : T ⊆ W.erase j := fun x hx => Finset.mem_erase.2 ⟨fun e => hjT (e ▸ hx), h hx⟩
    exact (sum_mono bb hb this).trans hW
  · exact (sum_mono bb hb h).trans (by rw [sumS6]; exact h6)
  · exact (sum_mono bb hb h).trans (by rw [sumS7]; exact h7)
  · exact (sum_mono bb hb h).trans (by rw [sumS8]; exact h8)
  · exact (sum_mono bb hb h).trans (by rw [sumS9]; exact h9)

lemma feasW : FeasibleCoalition A W := by
  unfold FeasibleCoalition; decide

lemma efficient : IsEfficientWinners A b W := by
  refine ⟨feasW, fun C hC => ?_⟩
  unfold coalitionWelfare
  rw [sumW]
  rcases feas_cases C hC with h | h | h | h | h
  · simpa [sumW] using sum_mono b (by intro x; fin_cases x <;> simp [b] <;> norm_num) h
  · refine (sum_mono b (by intro x; fin_cases x <;> simp [b] <;> norm_num) h).trans ?_
    rw [sumS6]; simp [b]; norm_num
  · refine (sum_mono b (by intro x; fin_cases x <;> simp [b] <;> norm_num) h).trans ?_
    rw [sumS7]; simp [b]; norm_num
  · refine (sum_mono b (by intro x; fin_cases x <;> simp [b] <;> norm_num) h).trans ?_
    rw [sumS8]; simp [b]; norm_num
  · refine (sum_mono b (by intro x; fin_cases x <;> simp [b] <;> norm_num) h).trans ?_
    rw [sumS9]; simp [b]; norm_num

/-- Generic VCG lemma with `wmax = 105` for every winner. -/
lemma vcg_generic (bb : Fin 10 → ℝ) (hb : ∀ x, 0 ≤ bb x)
    (h6 : bb 6 + bb 3 + bb 4 + bb 5 ≤ 105) (h7 : bb 7 + bb 2 + bb 5 = 105)
    (h8 : bb 8 + bb 1 + bb 5 = 105) (h9 : bb 9 + bb 1 + bb 2 = 105)
    (hW : ∀ j ∈ W, coalitionWelfare bb (W.erase j) ≤ 105)
    (v : Fin 10 → ℝ) (hv0 : ∀ j ∉ W, v j = 0)
    (hv : ∀ j ∈ W, v j = 105 - coalitionWelfare bb (W.erase j)) :
    IsVCGPaymentVector A bb W v := by
  refine ⟨hv0, fun j hj => ⟨105, ?_, fun T hT hjT =>
    welfare_avoid bb hb 105 h6 h7.le h8.le h9.le j hj (hW j hj) T hT hjT, hv j hj⟩⟩
  have hjW : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    revert j; decide
  rcases hjW with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨S7, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS7]; exact h7⟩
  · exact ⟨S7, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS7]; exact h7⟩
  · exact ⟨S8, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS8]; exact h8⟩
  · exact ⟨S7, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS7]; exact h7⟩
  · exact ⟨S7, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS7]; exact h7⟩
  · exact ⟨S9, by unfold FeasibleCoalition; decide, by decide, by unfold coalitionWelfare; rw [sumS9]; exact h9⟩

/-- Generic core-membership lemma: only the four loser constraints matter. -/
lemma core_generic (bb p : Fin 10 → ℝ)
    (hp0 : ∀ j ∉ W, p j = 0) (hpb : ∀ j ∈ W, p j ≤ bb j) (hpn : ∀ j ∈ W, 0 ≤ p j)
    (hb : ∀ x, 0 ≤ bb x)
    (c6 : bb 6 ≤ p 0 + p 1 + p 2) (c7 : bb 7 ≤ p 0 + p 1 + p 3 + p 4)
    (c8 : bb 8 ≤ p 0 + p 2 + p 3 + p 4) (c9 : bb 9 ≤ p 0 + p 3 + p 4 + p 5) :
    InCore A bb W p := by
  refine ⟨hp0, hpb, fun C hC => ?_⟩
  have pmono : ∀ {T S : Finset (Fin 10)}, T ⊆ S → S ⊆ W → ∑ x ∈ T, p x ≤ ∑ x ∈ S, p x :=
    fun h hS => Finset.sum_le_sum_of_subset_of_nonneg h (fun x hx _ => hpn x (hS hx))
  rcases feas_cases C hC with h | h | h | h | h
  · have : C \ W = ∅ := Finset.sdiff_eq_empty_iff_subset.2 h
    rw [this, Finset.sum_empty]
    exact Finset.sum_nonneg (fun x hx => hpn x (Finset.mem_sdiff.1 hx).1)
  · have e1 : C \ W ⊆ {6} := (Finset.sdiff_subset_sdiff h le_rfl).trans (by decide)
    have e2 : ({0, 1, 2} : Finset (Fin 10)) ⊆ W \ C :=
      (by decide : ({0, 1, 2} : Finset (Fin 10)) ⊆ W \ S6).trans (Finset.sdiff_subset_sdiff le_rfl h)
    have l1 := sum_mono bb hb e1
    have l2 := pmono e2 Finset.sdiff_subset
    simp [Finset.sum_insert] at l1 l2
    linarith
  · have e1 : C \ W ⊆ {7} := (Finset.sdiff_subset_sdiff h le_rfl).trans (by decide)
    have e2 : ({0, 1, 3, 4} : Finset (Fin 10)) ⊆ W \ C :=
      (by decide : ({0, 1, 3, 4} : Finset (Fin 10)) ⊆ W \ S7).trans (Finset.sdiff_subset_sdiff le_rfl h)
    have l1 := sum_mono bb hb e1
    have l2 := pmono e2 Finset.sdiff_subset
    simp [Finset.sum_insert] at l1 l2
    linarith
  · have e1 : C \ W ⊆ {8} := (Finset.sdiff_subset_sdiff h le_rfl).trans (by decide)
    have e2 : ({0, 2, 3, 4} : Finset (Fin 10)) ⊆ W \ C :=
      (by decide : ({0, 2, 3, 4} : Finset (Fin 10)) ⊆ W \ S8).trans (Finset.sdiff_subset_sdiff le_rfl h)
    have l1 := sum_mono bb hb e1
    have l2 := pmono e2 Finset.sdiff_subset
    simp [Finset.sum_insert] at l1 l2
    linarith
  · have e1 : C \ W ⊆ {9} := (Finset.sdiff_subset_sdiff h le_rfl).trans (by decide)
    have e2 : ({0, 3, 4, 5} : Finset (Fin 10)) ⊆ W \ C :=
      (by decide : ({0, 3, 4, 5} : Finset (Fin 10)) ⊆ W \ S9).trans (Finset.sdiff_subset_sdiff le_rfl h)
    have l1 := sum_mono bb hb e1
    have l2 := pmono e2 Finset.sdiff_subset
    simp [Finset.sum_insert] at l1 l2
    linarith

/-- The four loser constraints satisfied by any core point. -/
lemma core_consequences (bb q : Fin 10 → ℝ) (hq : InCore A bb W q) :
    bb 6 ≤ q 0 + q 1 + q 2 ∧ bb 7 ≤ q 0 + q 1 + q 3 + q 4 ∧
    bb 8 ≤ q 0 + q 2 + q 3 + q 4 ∧ bb 9 ≤ q 0 + q 3 + q 4 + q 5 := by
  have k6 := hq.2.2 S6 (by unfold FeasibleCoalition; decide)
  have k7 := hq.2.2 S7 (by unfold FeasibleCoalition; decide)
  have k8 := hq.2.2 S8 (by unfold FeasibleCoalition; decide)
  have k9 := hq.2.2 S9 (by unfold FeasibleCoalition; decide)
  rw [show S6 \ W = {6} by decide, show W \ S6 = {0, 1, 2} by decide] at k6
  rw [show S7 \ W = {7} by decide, show W \ S7 = {0, 1, 3, 4} by decide] at k7
  rw [show S8 \ W = {8} by decide, show W \ S8 = {0, 2, 3, 4} by decide] at k8
  rw [show S9 \ W = {9} by decide, show W \ S9 = {0, 3, 4, 5} by decide] at k9
  simp [Finset.sum_insert] at k6 k7 k8 k9
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

def p : Fin 10 → ℝ := ![19, 10, 10, 18, 18, 10, 0, 0, 0, 0]
def v : Fin 10 → ℝ := ![5, 5, 5, 5, 5, 5, 0, 0, 0, 0]
noncomputable def p2 : Fin 10 → ℝ := ![301 / 15, 142 / 15, 142 / 15, 266 / 15, 266 / 15, 142 / 15, 0, 0, 0, 0]
def v2 : Fin 10 → ℝ := ![5, 4, 4, 4, 4, 4, 0, 0, 0, 0]

lemma memW_cases (j : Fin 10) (hj : j ∈ W) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  revert j; decide

lemma notW_cases (j : Fin 10) (hj : j ∉ W) : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
  revert j; decide

lemma hb_nn : ∀ x, 0 ≤ b x := by intro x; fin_cases x <;> simp [b] <;> norm_num
lemma hb2_nn : ∀ x, 0 ≤ b2 x := by rw [b2_val]; intro x; fin_cases x <;> simp <;> norm_num

lemma nearest1 : IsVickreyNearestPayment A b W p := by
  have hcore : InCore A b W p := by
    refine core_generic b p ?_ ?_ ?_ hb_nn ?_ ?_ ?_ ?_
    · intro j hj; rcases notW_cases j hj with rfl | rfl | rfl | rfl <;> simp [p]
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p, b] <;> norm_num
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p] <;> norm_num
    all_goals simp [p, b]; norm_num
  refine ⟨hcore, v, ?_, ?_⟩
  · refine vcg_generic b hb_nn (by simp [b]; norm_num) (by simp [b]; norm_num) (by simp [b]; norm_num)
      (by simp [b]; norm_num) ?_ v ?_ ?_
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [coalitionWelfare, W, Finset.sum_insert, b] <;> norm_num
    · intro j hj; rcases notW_cases j hj with rfl | rfl | rfl | rfl <;> simp [v]
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [coalitionWelfare, W, Finset.sum_insert, b, v] <;> norm_num
  · intro q hq
    obtain ⟨k6, k7, k8, k9⟩ := core_consequences b q hq
    simp only [b, Matrix.cons_val] at k6 k7 k8 k9
    rw [sumW, sumW]
    simp [p, v]
    nlinarith [sq_nonneg (q 0 - 19), sq_nonneg (q 1 - 10), sq_nonneg (q 2 - 10),
      sq_nonneg (q 3 - 18), sq_nonneg (q 4 - 18), sq_nonneg (q 5 - 10)]

lemma nearest2 : IsVickreyNearestPayment A b2 W p2 := by
  rw [b2_val]
  have hb2 : ∀ x, 0 ≤ (![21, 20, 20, 20, 20, 20, 39, 65, 65, 65] : Fin 10 → ℝ) x := by
    rw [← b2_val]; exact hb2_nn
  have hcore : InCore A ![21, 20, 20, 20, 20, 20, 39, 65, 65, 65] W p2 := by
    refine core_generic _ p2 ?_ ?_ ?_ hb2 ?_ ?_ ?_ ?_
    · intro j hj; rcases notW_cases j hj with rfl | rfl | rfl | rfl <;> simp [p2]
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p2] <;> norm_num
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p2] <;> norm_num
    all_goals simp [p2]; norm_num
  refine ⟨hcore, v2, ?_, ?_⟩
  · refine vcg_generic _ hb2 (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) ?_ v2 ?_ ?_
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [coalitionWelfare, W, Finset.sum_insert] <;> norm_num
    · intro j hj; rcases notW_cases j hj with rfl | rfl | rfl | rfl <;> simp [v2]
    · intro j hj; rcases memW_cases j hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [coalitionWelfare, W, Finset.sum_insert, v2] <;> norm_num
  · intro q hq
    obtain ⟨k6, k7, k8, k9⟩ := core_consequences _ q hq
    simp only [Matrix.cons_val] at k6 k7 k8 k9
    rw [sumW, sumW]
    simp [p2, v2]
    nlinarith [sq_nonneg (q 0 - 301 / 15), sq_nonneg (q 1 - 142 / 15), sq_nonneg (q 2 - 142 / 15),
      sq_nonneg (q 3 - 266 / 15), sq_nonneg (q 4 - 266 / 15), sq_nonneg (q 5 - 142 / 15)]

end BR.MECH0166

open BR.MECH0166 in
theorem BR.solution : ¬ VickreyNearestMIDLeOneConjecture := by
  intro h
  have key := h 10 6 A b hb_nn W 0 (by decide) efficient 1 one_pos p p2 nearest1 nearest2
  simp [p, p2] at key
  norm_num at key
