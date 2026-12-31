import Boundless.Problems.Curated.CS_H_CI_0106

open Boundless.Curated.CS_H_CI_0106

noncomputable section

namespace BR0106

/-- probability of treatment at odds `w` -/
def pr (w : ℝ) : ℝ := w / (1 + w)

lemma pr_pos {w : ℝ} (hw : 0 < w) : 0 < pr w := div_pos hw (by linarith)

lemma pr_lt_one {w : ℝ} (hw : 0 < w) : pr w < 1 := (div_lt_one (by linarith)).2 (by linarith)

lemma odds_pos_aux (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    0 < (1 - t) * a + t * b := by
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg t0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h)]

/-- the convex weight -/
lemma pr_convex (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      pr ((1 - t) * a + t * b) = (1 - l) * pr a + l * pr b := by
  have hw := odds_pos_aux a b t ha hb t0 t1
  refine ⟨t * (1 + b) / (1 + ((1 - t) * a + t * b)), div_nonneg (by nlinarith) (by linarith),
    (div_le_one (by linarith)).2 (by nlinarith [mul_nonneg (sub_nonneg.2 t1) ha.le]), ?_⟩
  unfold pr
  field_simp
  ring

variable {I : Type} [DecidableEq I] [Fintype I]

lemma assignment_pos (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) : 0 < assignment w s := by
  unfold assignment
  refine Finset.prod_pos fun i _ => ?_
  split_ifs
  · exact pr_pos (hw i)
  · have := pr_lt_one (hw i); unfold pr at this; linarith

omit [DecidableEq I] [Fintype I] in
lemma odds_pos (a b h : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hh : admissible h) (i : I) :
    0 < odds a b h i := odds_pos_aux (a i) (b i) (h i) (ha i) (hb i) (hh i).1 (hh i).2

lemma den_pos (A : Finset (Finset I)) (hA : A.Nonempty) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    0 < ∑ s ∈ A, assignment w s := Finset.sum_pos (fun s _ => assignment_pos w hw s) hA

/-- mediant lemma -/
lemma mediant (N0 N1 D0 D1 l M : ℝ) (hD0 : 0 < D0) (hD1 : 0 < D1) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (h0 : N0 / D0 ≤ M) (h1 : N1 / D1 ≤ M) :
    ((1 - l) * N0 + l * N1) / ((1 - l) * D0 + l * D1) ≤ M := by
  rw [div_le_iff₀ hD0] at h0
  rw [div_le_iff₀ hD1] at h1
  have hD : 0 < (1 - l) * D0 + l * D1 := by
    rcases eq_or_lt_of_le l0 with h | h
    · subst h; simpa using hD0
    · nlinarith [mul_pos h hD1, mul_nonneg (sub_nonneg.2 l1) hD0.le]
  rw [div_le_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 l1), mul_le_mul_of_nonneg_left h1 l0]

/-- splitting the assignment at coordinate `j`, affinely in the probability there -/
lemma assignment_update (w : I → ℝ) (j : I) (x : ℝ) (s : Finset I) :
    assignment (Function.update w j x) s =
      (if j ∈ s then pr x else 1 - pr x) *
        ∏ i ∈ Finset.univ.erase j, (if i ∈ s then pr (w i) else 1 - pr (w i)) := by
  unfold assignment
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp [pr]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rfl

omit [Fintype I] in
lemma odds_update (a b h : I → ℝ) (j : I) (t : ℝ) :
    odds a b (Function.update h j t) = Function.update (odds a b h) j ((1 - t) * a j + t * b j) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [odds]
  · simp [odds, Function.update_of_ne hij]

omit [Fintype I] in
lemma update_self_eq (h : I → ℝ) (j : I) : Function.update h j (h j) = h := by simp

/-- value of the conditional at `h` -/
def value (A : Finset (Finset I)) (f : Finset I → ℝ) (a b h : I → ℝ) : ℝ :=
  conditional A f (odds a b h)

lemma value_split (A : Finset (Finset I)) (f : Finset I → ℝ) (a b h : I → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hh : admissible h) (j : I) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      value A f a b h =
        ((1 - l) * (∑ s ∈ A, f s * assignment (odds a b (Function.update h j 0)) s) +
          l * (∑ s ∈ A, f s * assignment (odds a b (Function.update h j 1)) s)) /
        ((1 - l) * (∑ s ∈ A, assignment (odds a b (Function.update h j 0)) s) +
          l * (∑ s ∈ A, assignment (odds a b (Function.update h j 1)) s)) := by
  obtain ⟨l, l0, l1, hl⟩ := pr_convex (a j) (b j) (h j) (ha j) (hb j) (hh j).1 (hh j).2
  refine ⟨l, l0, l1, ?_⟩
  have key : ∀ s, assignment (odds a b h) s =
      (1 - l) * assignment (odds a b (Function.update h j 0)) s +
        l * assignment (odds a b (Function.update h j 1)) s := by
    intro s
    have e : odds a b h = Function.update (odds a b h) j ((1 - h j) * a j + h j * b j) := by
      rw [← odds_update, update_self_eq]
    rw [e, odds_update, odds_update, assignment_update, assignment_update, assignment_update, hl]
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
    split_ifs <;> ring
  unfold value conditional
  simp only [key, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine congrArg₂ _ ?_ ?_ <;>
    refine Finset.sum_congr rfl fun s _ => by ring

/-- the indicator weights of a corner -/
def ind (c : I → Bool) (i : I) : ℝ := if c i then 1 else 0

omit [DecidableEq I] [Fintype I] in
lemma ind_adm (c : I → Bool) : admissible (ind c) := by
  intro i; unfold ind; split_ifs <;> norm_num

omit [DecidableEq I] [Fintype I] in
lemma corner_eq (a b : I → ℝ) (c : I → Bool) : corner a b c = odds a b (ind c) := by
  funext i; unfold corner odds ind; split_ifs <;> ring

lemma upper (A : Finset (Finset I)) (hA : A.Nonempty) (f : Finset I → ℝ) (a b : I → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ c : I → Bool, ∀ h, admissible h → value A f a b h ≤ value A f a b (ind c) := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun c : I → Bool => value A f a b (ind c))
    Finset.univ_nonempty
  refine ⟨c, ?_⟩
  set M := value A f a b (ind c)
  have claim : ∀ S : Finset I, ∀ h, admissible h → (∀ i ∉ S, h i = 0 ∨ h i = 1) →
      value A f a b h ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h hh h01
      let c' : I → Bool := fun i => decide (h i = 1)
      have : h = ind c' := by
        funext i
        unfold ind c'
        rcases h01 i (Finset.notMem_empty i) with e | e <;> simp [e]
      rw [this]
      exact hc c' (Finset.mem_univ _)
    | @insert j S hj ih =>
      intro h hh h01
      have adm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → admissible (Function.update h j t) := by
        intro t t0 t1 i
        by_cases hij : i = j
        · subst hij; simp [t0, t1]
        · rw [Function.update_of_ne hij]; exact hh i
      have out : ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ i ∉ S, Function.update h j t i = 0 ∨
          Function.update h j t i = 1 := by
        intro t ht i hi
        by_cases hij : i = j
        · subst hij; simpa using ht
        · rw [Function.update_of_ne hij]
          exact h01 i (by simp [hij, hi])
      have v0 := ih _ (adm 0 le_rfl zero_le_one) (out 0 (Or.inl rfl))
      have v1 := ih _ (adm 1 zero_le_one le_rfl) (out 1 (Or.inr rfl))
      obtain ⟨l, l0, l1, e⟩ := value_split A f a b h ha hb hh j
      rw [e]
      exact mediant _ _ _ _ l M
        (den_pos A hA _ (odds_pos a b _ ha hb (adm 0 le_rfl zero_le_one)))
        (den_pos A hA _ (odds_pos a b _ ha hb (adm 1 zero_le_one le_rfl))) l0 l1 v0 v1
  intro h hh
  exact claim Finset.univ h hh (fun i hi => absurd (Finset.mem_univ i) hi)

lemma value_neg (A : Finset (Finset I)) (f : Finset I → ℝ) (a b h : I → ℝ) :
    value A (fun s => -f s) a b h = -value A f a b h := by
  unfold value conditional
  simp only [neg_mul, Finset.sum_neg_distrib, neg_div]

theorem envelope : Envelope := by
  intro I _ _ A hA f a b ha hb
  refine ⟨fun h hh => den_pos A hA _ (odds_pos a b h ha hb hh), ?_⟩
  obtain ⟨hi, hhi⟩ := upper A hA f a b ha hb
  obtain ⟨lo, hlo⟩ := upper A hA (fun s => -f s) a b ha hb
  refine ⟨lo, hi, ?_, ?_⟩
  · refine ⟨⟨ind lo, ind_adm lo, by rw [corner_eq]⟩, ?_⟩
    rintro r ⟨h, hh, rfl⟩
    have := hlo h hh
    rw [value_neg, value_neg] at this
    rw [corner_eq]
    exact neg_le_neg_iff.1 this
  · refine ⟨⟨ind hi, ind_adm hi, by rw [corner_eq]⟩, ?_⟩
    rintro r ⟨h, hh, rfl⟩
    rw [corner_eq]
    exact hhi h hh

lemma pairs_value (w : Bool → ℝ) (hw : ∀ i, 0 < w i) :
    conditional pairs hit w = w true / (w true + w false) := by
  have ht := hw true
  have hf := hw false
  have hne : ({true} : Finset Bool) ≠ {false} := by decide
  unfold conditional pairs
  rw [Finset.sum_pair hne, Finset.sum_pair hne]
  have h1 : 1 + w true ≠ 0 := (by linarith : (0:ℝ) < 1 + w true).ne'
  have h2 : 1 + w false ≠ 0 := (by linarith : (0:ℝ) < 1 + w false).ne'
  have h3 : w true + w false ≠ 0 := (by linarith : (0:ℝ) < w true + w false).ne'
  have h4 : w false + w true ≠ 0 := (by linarith : (0:ℝ) < w false + w true).ne'
  simp [hit, assignment]
  field_simp
  ring_nf
  rw [← add_mul, mul_inv_cancel₀ h4]

theorem pairCorrection : PairCorrection := by
  intro a b ha hb
  simp only
  set U := max (a true) (b true) with hU
  set L := min (a false) (b false) with hL
  have hU0 : 0 < U := lt_max_of_lt_left (ha true)
  have hL0 : 0 < L := lt_min (ha false) (hb false)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let c : Bool → Bool := fun i => if i then decide (a true ≤ b true)
      else decide (b false ≤ a false)
    refine ⟨ind c, ind_adm c, ?_⟩
    rw [pairs_value _ (odds_pos a b _ ha hb (ind_adm c)), ← corner_eq]
    have et : corner a b c true = U := by
      by_cases hc : a true ≤ b true
      · simp [corner, c, hc, hU]
      · simp [corner, c, hc, hU, max_eq_left (not_le.1 hc).le]
    have ef : corner a b c false = L := by
      by_cases hc : b false ≤ a false
      · simp [corner, c, hc, hL]
      · simp [corner, c, hc, hL, min_eq_left (not_le.1 hc).le]
    rw [et, ef]
  · rintro r ⟨h, hh, rfl⟩
    rw [pairs_value _ (odds_pos a b h ha hb hh)]
    have wt := odds_pos a b h ha hb hh true
    have wf := odds_pos a b h ha hb hh false
    have ut : odds a b h true ≤ U := by
      unfold odds
      have := (hh true).1; have := (hh true).2
      have h1 : a true ≤ U := le_max_left _ _
      have h2 : b true ≤ U := le_max_right _ _
      nlinarith
    have lf : L ≤ odds a b h false := by
      unfold odds
      have := (hh false).1; have := (hh false).2
      have h1 : L ≤ a false := min_le_left _ _
      have h2 : L ≤ b false := min_le_right _ _
      nlinarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro G hG
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    constructor <;> intro h <;> nlinarith

end BR0106

theorem BR.solution : Boundless.Curated.CS_H_CI_0106.OpenProblem :=
  ⟨BR0106.envelope, BR0106.pairCorrection⟩
