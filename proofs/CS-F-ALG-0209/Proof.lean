import Boundless.Problems.Curated.LogLinearityOfAlphaWeightBalancedBinaryTree
import Mathlib

/-! CS-F-ALG-0209 (whole): alpha-weight-balanced binary trees are log-linear for every rational
alpha = a/b in (0, 1/3]. Root splits with both sides at least a third of the leaves are always
admissible, so log(count) is superadditive on pairs of ratio in [1/2, 2]; a de Bruijn-Erdos type
Fekete lemma then gives convergence of lg(count n)/n to its supremum, which is positive. -/

namespace DriveCurated.Batch252.DB1048

theorem br_fm_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

theorem br_aux_fuel (a b : ℕ) : ∀ F F' m : ℕ, m ≤ F → m ≤ F' →
    weightBalancedTreesAux a b F m = weightBalancedTreesAux a b F' m := by
  intro F
  induction F with
  | zero =>
    intro F' m hm _
    have : m = 0 := by omega
    subst this
    cases F' <;> simp [weightBalancedTreesAux]
  | succ F ih =>
    intro F' m hm hm'
    cases m with
    | zero => cases F' <;> simp [weightBalancedTreesAux]
    | succ n =>
      cases F' with
      | zero => omega
      | succ F' =>
        simp only [weightBalancedTreesAux]
        apply br_fm_congr
        intro l hl
        have hl' : l ≤ n := by simp at hl; omega
        split_ifs
        · rw [ih F' l (by omega) (by omega), ih F' (n - l) (by omega) (by omega)]
        · rfl

theorem br_aux_eq (a b F m : ℕ) (h : m ≤ F) :
    weightBalancedTreesAux a b F m = weightBalancedTrees a b m :=
  br_aux_fuel a b F m m h le_rfl

theorem br_count_succ (a b n : ℕ) : countWeightBalanced a b (n + 1) =
    ((List.range (n + 1)).map (fun l =>
      if a * (n + 2) ≤ b * (l + 1) ∧ a * (n + 2) ≤ b * (n - l + 1) then
        countWeightBalanced a b l * countWeightBalanced a b (n - l) else 0)).sum := by
  unfold countWeightBalanced weightBalancedTrees
  simp only [weightBalancedTreesAux]
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro l hl
  have hl' : l ≤ n := by simp at hl; omega
  split_ifs
  · rw [br_aux_eq a b n l hl', br_aux_eq a b n (n - l) (by omega)]
    simp [List.length_flatMap, List.sum_replicate]
    rfl
  · rfl

theorem br_count_ge (a b l r : ℕ) (h1 : a * (l + r + 2) ≤ b * (l + 1))
    (h2 : a * (l + r + 2) ≤ b * (r + 1)) :
    countWeightBalanced a b l * countWeightBalanced a b r ≤ countWeightBalanced a b (l + r + 1) := by
  rw [br_count_succ]
  have hr : l + r - l = r := by omega
  refine le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem
    (List.mem_range.mpr (show l < l + r + 1 by omega))))
  simp [hr, h1, h2]

theorem br_count_zero (a b : ℕ) : countWeightBalanced a b 0 = 1 := by
  simp [countWeightBalanced, weightBalancedTrees, weightBalancedTreesAux]

theorem br_count_pos (a b : ℕ) (hab : 3 * a ≤ b) : ∀ n, 1 ≤ countWeightBalanced a b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [br_count_zero]
    | succ m =>
      have hl := ih (m / 2) (by omega)
      have hr := ih (m - m / 2) (by omega)
      have e : m / 2 + (m - m / 2) + 1 = m + 1 := by omega
      have c1 : m / 2 + (m - m / 2) + 2 ≤ 3 * (m / 2 + 1) := by omega
      have c2 : m / 2 + (m - m / 2) + 2 ≤ 3 * (m - m / 2 + 1) := by omega
      have key := br_count_ge a b (m / 2) (m - m / 2) (by nlinarith) (by nlinarith)
      rw [e] at key
      nlinarith

theorem br_count_two (a b : ℕ) (hab : 3 * a ≤ b) : 2 ≤ countWeightBalanced a b 2 := by
  have h1 : countWeightBalanced a b 1 = 1 := by
    rw [br_count_succ]; simp [br_count_zero]; omega
  rw [br_count_succ]
  simp [List.range_succ, br_count_zero, h1]
  split_ifs <;> omega

theorem br_list_sum_le (g h : ℕ → ℕ) : ∀ m : ℕ, (∀ i, i < m → g i ≤ h i) →
    ((List.range m).map g).sum ≤ ∑ i ∈ Finset.range m, h i := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hgh
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    have := ih (fun i hi => hgh i (by omega))
    have := hgh m (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

theorem br_count_le_catalan (a b : ℕ) : ∀ n, countWeightBalanced a b n ≤ catalan n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [br_count_zero, catalan_zero]
    | succ m =>
      rw [br_count_succ, catalan_succ,
        Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i)) (m + 1)]
      apply br_list_sum_le
      intro i hi
      split_ifs
      · exact Nat.mul_le_mul (ih i (by omega)) (ih (m - i) (by omega))
      · exact Nat.zero_le _

theorem br_count_le_four_pow (a b n : ℕ) : countWeightBalanced a b n ≤ 4 ^ n := by
  have h1 := br_count_le_catalan a b n
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.centralBinom_le_four_pow n
  nlinarith


theorem br_mult (h : ℕ → ℝ)
    (hsup : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ 2 * v → v ≤ 2 * u → h u + h v ≤ h (u + v))
    (w0 : ℕ) (hw0 : 1 ≤ w0) : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * h w0 ≤ h (k * w0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this; simp
    · obtain ⟨k1, hk1⟩ : ∃ k1, k1 = k / 2 := ⟨_, rfl⟩
      obtain ⟨k2, hk2'⟩ : ∃ k2, k2 = k - k / 2 := ⟨_, rfl⟩
      have e : k1 + k2 = k := by omega
      have a1 : 1 ≤ k1 := by omega
      have a2 : k1 ≤ k2 := by omega
      have a3 : k2 ≤ 2 * k1 := by omega
      have i1 := ih k1 (by omega) a1
      have i2 := ih k2 (by omega) (by omega)
      have hs := hsup (k1 * w0) (k2 * w0) (by nlinarith) (by nlinarith) (by nlinarith)
        (by nlinarith)
      have e2 : k1 * w0 + k2 * w0 = k * w0 := by rw [← e, add_mul]
      rw [e2] at hs
      have e3 : (k : ℝ) = k1 + k2 := by exact_mod_cast e.symm
      rw [e3]
      linarith

theorem br_lin (h : ℕ → ℝ)
    (hsup : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ 2 * v → v ≤ 2 * u → h u + h v ≤ h (u + v))
    (hnn : ∀ w : ℕ, 1 ≤ w → 0 ≤ h w)
    (w0 : ℕ) (hw0 : 1 ≤ w0) (t : ℝ) (ht : 0 ≤ t)
    (hmul : ∀ k : ℕ, 1 ≤ k → t * ((k * w0 : ℕ) : ℝ) ≤ h (k * w0)) :
    ∀ w : ℕ, 1 ≤ w → t * ((w : ℝ) - 3 * w0) ≤ h w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hsmall : w ≤ 3 * w0
    · have : (w : ℝ) ≤ 3 * w0 := by exact_mod_cast hsmall
      have := hnn w hw
      nlinarith
    · rw [not_le] at hsmall
      obtain ⟨k, hk⟩ : ∃ k, k = 2 * w / (3 * w0) := ⟨_, rfl⟩
      have hpos : 0 < 3 * w0 := by omega
      have f1 : 3 * w0 * k ≤ 2 * w := by
        rw [hk, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      have f2 : 2 * w < 3 * w0 * (k + 1) := by
        rw [hk]; exact Nat.lt_mul_div_succ _ hpos
      obtain ⟨u, hu⟩ : ∃ u, u = k * w0 := ⟨_, rfl⟩
      have g1 : 3 * u ≤ 2 * w := by rw [hu]; linarith [f1, Nat.mul_comm w0 k]
      have g2 : 2 * w < 3 * u + 3 * w0 := by
        rw [hu]; nlinarith [f2]
      have hk1 : 1 ≤ k := by
        by_contra hcon
        have : k = 0 := by omega
        subst this
        omega
      have hu1 : 1 ≤ u := by rw [hu]; nlinarith
      obtain ⟨v, hv⟩ : ∃ v, v = w - u := ⟨_, rfl⟩
      have hv1 : 1 ≤ v := by omega
      have hwuv : u + v = w := by omega
      have hs := hsup u v hu1 hv1 (by omega) (by omega)
      rw [hwuv] at hs
      have i1 := hmul k hk1
      rw [← hu] at i1
      have i2 := ih v (by omega) hv1
      have e : (w : ℝ) = u + v := by exact_mod_cast hwuv.symm
      rw [e]
      nlinarith

theorem br_fekete (h : ℕ → ℝ) (K : ℝ)
    (hsup : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ 2 * v → v ≤ 2 * u → h u + h v ≤ h (u + v))
    (hnn : ∀ w : ℕ, 1 ≤ w → 0 ≤ h w)
    (hub : ∀ w : ℕ, 1 ≤ w → h w ≤ K * w) :
    ∃ s : ℝ, (∀ w : ℕ, 1 ≤ w → h w ≤ s * w) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ w : ℕ, N ≤ w → (s - ε) * w ≤ h w := by
  set S := Set.range (fun j : ℕ => h (j + 1) / ((j : ℝ) + 1)) with hS
  have hbdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨j, rfl⟩
    have := hub (j + 1) (by omega)
    push_cast at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨sSup S, ?_, ?_⟩
  · intro w hw
    have hmem : h w / (w : ℝ) ∈ S := by
      refine ⟨w - 1, ?_⟩
      have : w - 1 + 1 = w := by omega
      simp only
      rw [show ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) by exact_mod_cast this, this]
    have := le_csSup hbdd hmem
    have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
    rwa [div_le_iff₀ hwpos] at this
  · intro ε hε
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show sSup S - ε / 2 < sSup S by linarith)
    set w0 := j + 1 with hw0def
    have hw0 : 1 ≤ w0 := by omega
    have hw0r : ((w0 : ℕ) : ℝ) = (j : ℝ) + 1 := by rw [hw0def]; push_cast; ring
    set t := h w0 / (w0 : ℝ) with htdef
    have hj' : sSup S - ε / 2 < t := by
      rw [htdef, hw0r]; exact hj
    have hw0pos : (0 : ℝ) < w0 := by exact_mod_cast hw0
    have ht : 0 ≤ t := div_nonneg (hnn w0 hw0) hw0pos.le
    have htw : t * w0 = h w0 := by rw [htdef]; field_simp
    have hmul : ∀ k : ℕ, 1 ≤ k → t * ((k * w0 : ℕ) : ℝ) ≤ h (k * w0) := by
      intro k hk
      have := br_mult h hsup w0 hw0 k hk
      push_cast
      calc t * ((k : ℝ) * w0) = k * (t * w0) := by ring
        _ = k * h w0 := by rw [htw]
        _ ≤ h (k * w0) := this
    have hlin := br_lin h hsup hnn w0 hw0 t ht hmul
    refine ⟨Nat.ceil (6 * t * w0 / ε) + 1, fun w hw => ?_⟩
    have hw1 : 1 ≤ w := by omega
    have hwr : 6 * t * w0 / ε ≤ (w : ℝ) := by
      have := Nat.le_ceil (6 * t * w0 / ε)
      have h2 : ((Nat.ceil (6 * t * w0 / ε) : ℕ) : ℝ) ≤ w := by exact_mod_cast (by omega : Nat.ceil (6 * t * w0 / ε) ≤ w)
      linarith
    rw [div_le_iff₀ hε] at hwr
    have := hlin w hw1
    have hwnn : (0 : ℝ) ≤ w := by positivity
    nlinarith

theorem br_nat_le_of_log (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : Real.log (A : ℝ) ≤ Real.log (B : ℝ)) : A ≤ B := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact_mod_cast (Real.log_le_log_iff hA' hB').mp h

theorem br_log_count_sup (a b : ℕ) (hab : 3 * a ≤ b) :
    ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ 2 * v → v ≤ 2 * u →
      Real.log (countWeightBalanced a b (u - 1)) + Real.log (countWeightBalanced a b (v - 1)) ≤
        Real.log (countWeightBalanced a b (u + v - 1)) := by
  intro u v hu hv huv hvu
  have h1 : a * ((u - 1) + (v - 1) + 2) ≤ b * ((u - 1) + 1) := by
    have e1 : (u - 1) + (v - 1) + 2 = u + v := by omega
    have e2 : (u - 1) + 1 = u := by omega
    rw [e1, e2]; nlinarith
  have h2 : a * ((u - 1) + (v - 1) + 2) ≤ b * ((v - 1) + 1) := by
    have e1 : (u - 1) + (v - 1) + 2 = u + v := by omega
    have e2 : (v - 1) + 1 = v := by omega
    rw [e1, e2]; nlinarith
  have key := br_count_ge a b (u - 1) (v - 1) h1 h2
  have e3 : (u - 1) + (v - 1) + 1 = u + v - 1 := by omega
  rw [e3] at key
  have p1 := br_count_pos a b hab (u - 1)
  have p2 := br_count_pos a b hab (v - 1)
  have q1 : (0 : ℝ) < countWeightBalanced a b (u - 1) := by exact_mod_cast p1
  have q2 : (0 : ℝ) < countWeightBalanced a b (v - 1) := by exact_mod_cast p2
  rw [← Real.log_mul q1.ne' q2.ne']
  apply Real.log_le_log (mul_pos q1 q2)
  exact_mod_cast key

end DriveCurated.Batch252.DB1048

open DriveCurated.Batch252.DB1048 in
theorem BR.solution : DriveCurated.Batch252.DB1048.WeightBalancedTreesLogLinear := by
  intro a b ha hab
  set f : ℕ → ℕ := countWeightBalanced a b with hfdef
  have fpos : ∀ n, 1 ≤ f n := br_count_pos a b hab
  have fposR : ∀ n, (0 : ℝ) < f n := fun n => by exact_mod_cast fpos n
  set h : ℕ → ℝ := fun w => Real.log (f (w - 1)) with hhdef
  have hsup : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u ≤ 2 * v → v ≤ 2 * u → h u + h v ≤ h (u + v) :=
    br_log_count_sup a b hab
  have hnn : ∀ w : ℕ, 1 ≤ w → 0 ≤ h w := by
    intro w _
    exact Real.log_nonneg (by exact_mod_cast fpos (w - 1))
  have hub : ∀ w : ℕ, 1 ≤ w → h w ≤ Real.log 4 * w := by
    intro w _
    have h1 : f (w - 1) ≤ 4 ^ w :=
      (br_count_le_four_pow a b (w - 1)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : ((f (w - 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ w := by exact_mod_cast h1
    calc h w = Real.log (f (w - 1)) := rfl
      _ ≤ Real.log ((4 : ℝ) ^ w) := Real.log_le_log (fposR _) h2
      _ = Real.log 4 * w := by rw [Real.log_pow]; ring
  obtain ⟨s, hs_up, hs_low⟩ := br_fekete h (Real.log 4) hsup hnn hub
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- s > 0 from f 2 ≥ 2
  have hs_pos : 0 < s := by
    have h3 := hs_up 3 (by norm_num)
    have h2' : (2 : ℝ) ≤ f 2 := by exact_mod_cast br_count_two a b hab
    have : Real.log 2 ≤ h 3 := Real.log_le_log (by norm_num) h2'
    push_cast at h3
    linarith
  set c : ℝ := s / Real.log 2 with hcdef
  have hc : 0 < c := div_pos hs_pos hL
  have hcL : c * Real.log 2 = s := by rw [hcdef]; field_simp
  refine ⟨fun q => (⌊2 * c * q⌋₊, 2 * q), ?_, ?_, ?_, ?_⟩
  · intro q hq; dsimp only; omega
  · refine ⟨⌈5 / (2 * c)⌉₊ + 1, by omega, ?_⟩
    dsimp only
    set q0 := ⌈5 / (2 * c)⌉₊ + 1 with hq0
    have hq0r : 5 / (2 * c) ≤ (q0 : ℝ) := by
      have := Nat.le_ceil (5 / (2 * c)); rw [hq0]; push_cast; linarith
    have h5 : (5 : ℝ) ≤ 2 * c * q0 := by
      rw [div_le_iff₀ (by positivity)] at hq0r; linarith
    have hp : 5 ≤ ⌊2 * c * (q0 : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h5)
    have : 1 ≤ q0 := by omega
    nlinarith
  · intro q1 q2 hq1 hq12
    dsimp only
    have hq1r : (1 : ℝ) ≤ q1 := by exact_mod_cast hq1
    have hq12r : (q1 : ℝ) ≤ q2 := by exact_mod_cast hq12
    have a1 : (⌊2 * c * (q1 : ℝ)⌋₊ : ℝ) ≤ 2 * c * q1 := Nat.floor_le (by positivity)
    have a2 : (⌊2 * c * (q2 : ℝ)⌋₊ : ℝ) ≤ 2 * c * q2 := Nat.floor_le (by positivity)
    have b1 : 2 * c * (q1 : ℝ) < ⌊2 * c * (q1 : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    have b2 : 2 * c * (q2 : ℝ) < ⌊2 * c * (q2 : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    set p1 := ⌊2 * c * (q1 : ℝ)⌋₊
    set p2 := ⌊2 * c * (q2 : ℝ)⌋₊
    constructor
    · have : (p1 : ℝ) * (2 * q2) * q1 ≤ p2 * (2 * q1) * q1 + 2 * (2 * q1) * (2 * q2) := by
        have e1 : (p1 : ℝ) * (2 * q2) * q1 ≤ 2 * c * q1 * (2 * q2) * q1 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 (by positivity))
            (by positivity)
        have e2 : (2 * c * q2 - 1) * (2 * q1) * q1 ≤ p2 * (2 * q1) * q1 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (by positivity)) (by positivity)
        nlinarith
      exact_mod_cast this
    · have : (p2 : ℝ) * (2 * q1) * q1 ≤ p1 * (2 * q2) * q1 + 2 * (2 * q1) * (2 * q2) := by
        have e1 : (p2 : ℝ) * (2 * q1) * q1 ≤ 2 * c * q2 * (2 * q1) * q1 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a2 (by positivity))
            (by positivity)
        have e2 : (2 * c * q1 - 1) * (2 * q2) * q1 ≤ p1 * (2 * q2) * q1 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (by positivity)) (by positivity)
        nlinarith
      exact_mod_cast this
  · intro q hq
    dsimp only
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have a1 : (⌊2 * c * (q : ℝ)⌋₊ : ℝ) ≤ 2 * c * q := Nat.floor_le (by positivity)
    have b1 : 2 * c * (q : ℝ) < ⌊2 * c * (q : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    set p := ⌊2 * c * (q : ℝ)⌋₊ with hp
    obtain ⟨N1, hN1⟩ := hs_low (Real.log 2 / q) (by positivity)
    refine ⟨N1 + ⌈2 * q * s / Real.log 2⌉₊, fun n hn => ?_⟩
    have hn1 : N1 ≤ n + 1 := by omega
    have hn2 : 2 * q * s / Real.log 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil (2 * q * s / Real.log 2)
      have h' : ((⌈2 * q * s / Real.log 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 * q * s / Real.log 2⌉₊ ≤ n)
      linarith
    rw [div_le_iff₀ hL] at hn2
    have hnr : (0 : ℝ) ≤ n := by positivity
    set F := Real.log (f n) with hF
    have hF0 : 0 ≤ F := Real.log_nonneg (by exact_mod_cast fpos n)
    have hFup : F ≤ s * (n + 1) := by
      have := hs_up (n + 1) (by omega)
      simpa [hhdef, hF] using this
    have hFlow : (s - Real.log 2 / q) * (n + 1) ≤ F := by
      have := hN1 (n + 1) hn1
      simpa [hhdef, hF] using this
    have hFlow' : (s - Real.log 2 / q) * n ≤ F := by
      by_cases hsg : 0 ≤ s - Real.log 2 / q
      · nlinarith
      · rw [not_le] at hsg; nlinarith
    -- key real facts
    have hsc : s = c * Real.log 2 := hcL.symm
    have hLq : Real.log 2 / q * q = Real.log 2 := by field_simp
    have pL : (p : ℝ) * Real.log 2 ≤ 2 * q * s := by rw [hsc]; nlinarith
    have pL2 : 2 * q * s < ((p : ℝ) + 1) * Real.log 2 := by rw [hsc]; nlinarith
    refine ⟨fpos n, ?_, ?_⟩
    · apply br_nat_le_of_log _ _ (Nat.one_le_two_pow) (Nat.mul_le_mul (Nat.one_le_pow _ _ (fpos n)) Nat.one_le_two_pow)
      push_cast
      rw [Real.log_mul (pow_pos (fposR n) _).ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      rw [← hF]
      -- p q n L ≤ 2q q F + 2q n L
      have k1 : (p : ℝ) * q * n * Real.log 2 ≤ 2 * q * s * q * n := by
        have := mul_le_mul_of_nonneg_right pL (show (0 : ℝ) ≤ q * n by positivity)
        nlinarith
      have k2 : q * s * n ≤ q * F + n * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hFlow' (show (0 : ℝ) ≤ q by positivity)
        have e : (q : ℝ) * ((s - Real.log 2 / q) * n) = q * s * n - n * (Real.log 2 / q * q) := by ring
        rw [e, hLq] at this
        linarith
      nlinarith
    · apply br_nat_le_of_log _ _ (Nat.one_le_pow _ _ (fpos n)) Nat.one_le_two_pow
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      rw [← hF]
      -- 2q q F ≤ (p q + 2q) n L
      have k1 : 2 * q * q * F ≤ 2 * q * q * (s * (n + 1)) :=
        mul_le_mul_of_nonneg_left hFup (by positivity)
      have k2 : 2 * q * s * (q * n) ≤ ((p : ℝ) + 1) * Real.log 2 * (q * n) :=
        mul_le_mul_of_nonneg_right pL2.le (by positivity)
      have k3 : 2 * q * s * q ≤ n * Real.log 2 * q :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
      nlinarith
