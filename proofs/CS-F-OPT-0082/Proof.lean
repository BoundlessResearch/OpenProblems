import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.MeanInequalities
import Boundless.Problems.Curated.AsymptoticallyTightLeadingCoefficientForInexa




open scoped BigOperators
open Finset
namespace HLower
noncomputable section
open DriveCurated.Batch235.DB995

def Simplex {d : ℕ} (u : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1

def clipped {d : ℕ} (a : Fin d → ℝ) (l t : ℝ) : Fin d → ℝ :=
  fun i => max 0 ((a i - t) / l)

noncomputable def total {d : ℕ} (a : Fin d → ℝ) (l t : ℝ) : ℝ :=
  ∑ i, clipped a l t i

theorem continuous_total {d : ℕ} (a : Fin d → ℝ) (l : ℝ) :
    Continuous (total a l) := by
  unfold total clipped
  fun_prop

theorem threshold_exists {d : ℕ} (a : Fin d → ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ t : ℝ, 0 ≤ t ∧ total a l t ≤ 1 ∧ t * (1 - total a l t) = 0 := by
  by_cases h : total a l 0 ≤ 1
  · exact ⟨0, le_rfl, h, by simp⟩
  let B : ℝ := ∑ i, max (a i) 0
  have hB : 0 ≤ B := sum_nonneg fun i _ => le_max_right _ _
  have hb i : a i ≤ B :=
    (le_max_left _ _).trans (single_le_sum (f := fun j => max (a j) 0)
      (fun j _ => le_max_right _ _) (mem_univ i))
  have hzero : total a l B = 0 := by
    unfold total clipped
    apply sum_eq_zero
    intro i _
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb i)) hl.le)
  have hmem : (1 : ℝ) ∈ Set.Icc (total a l B) (total a l 0) := by
    rw [hzero]
    exact ⟨by norm_num, le_of_lt (lt_of_not_ge h)⟩
  have him := intermediate_value_Icc' hB (continuous_total a l).continuousOn hmem
  obtain ⟨t, ht, ht1⟩ := him
  exact ⟨t, ht.1, ht1.le, by rw [ht1]; ring⟩

noncomputable def threshold {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l) : ℝ :=
  Classical.choose (threshold_exists a hl)

theorem threshold_spec {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l) :
    0 ≤ threshold a l hl ∧ total a l (threshold a l hl) ≤ 1 ∧
      threshold a l hl * (1 - total a l (threshold a l hl)) = 0 :=
  Classical.choose_spec (threshold_exists a hl)

noncomputable def project {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l) :
    Fin d → ℝ := clipped a l (threshold a l hl)

theorem project_simplex {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l) :
    Simplex (project a l hl) := by
  exact ⟨fun i => le_max_left _ _, (threshold_spec a l hl).2.1⟩

theorem project_zero {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l)
    (i : Fin d) (hi : a i ≤ 0) : project a l hl i = 0 := by
  unfold project clipped
  apply max_eq_left
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [(threshold_spec a l hl).1]) hl.le

theorem project_positive_eq {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l)
    (i : Fin d) (hi : 0 < project a l hl i) :
    l * project a l hl i = a i - threshold a l hl := by
  unfold project clipped at *
  have hh : 0 < (a i - threshold a l hl) / l := by
    by_contra! h
    rw [max_eq_left h] at hi
    exact (lt_irrefl 0 hi)
  rw [max_eq_right hh.le]
  field_simp

theorem project_kkt {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l)
    (v : Fin d → ℝ) (hv : Simplex v) :
    ∑ i, (a i - l * project a l hl i) * (v i - project a l hl i) ≤ 0 := by
  let u := project a l hl
  let t := threshold a l hl
  have hu := project_simplex a l hl
  have ht := threshold_spec a l hl
  have hcoord : ∀ i : Fin d, (a i - l * u i) * (v i - u i) ≤ t * (v i - u i) := by
    intro i
    by_cases h : 0 < u i
    · have hh := project_positive_eq a l hl i h
      change l * u i = a i - t at hh
      rw [show a i - l * u i = t by linarith]
    · have hz : u i = 0 := le_antisymm (le_of_not_gt h) (hu.1 i)
      have hat : a i ≤ t := by
        by_contra! hh
        have hp := div_pos (sub_pos.mpr hh) hl
        change 0 < (a i - t) / l at hp
        have hmax : (a i - t) / l ≤ u i := le_max_right _ _
        linarith
      rw [hz]
      simp only [mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hat (hv.1 i)
  change ∑ i, (a i - l * u i) * (v i - u i) ≤ 0
  calc
    _ ≤ ∑ i, t * (v i - u i) := sum_le_sum fun i _ => hcoord i
    _ = t * ((∑ i, v i) - ∑ i, u i) := by rw [← mul_sum, sum_sub_distrib]
    _ ≤ t * (1 - ∑ i, u i) := mul_le_mul_of_nonneg_left (by linarith [hv.2]) ht.1
    _ = 0 := ht.2.2

noncomputable def objective {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, (a i * v i - l / 2 * (v i)^2)

theorem strong_opt {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l)
    (v : Fin d → ℝ) (hv : Simplex v) :
    objective a l v + l / 2 * sqNorm (vecSub v (project a l hl)) ≤
      objective a l (project a l hl) := by
  let u := project a l hl
  have hk := project_kkt a l hl v hv
  change ∑ i, (a i - l * u i) * (v i - u i) ≤ 0 at hk
  have hid : objective a l v + l / 2 * sqNorm (vecSub v u) -
      objective a l u = ∑ i, (a i - l * u i) * (v i - u i) := by
    unfold objective sqNorm vecDot vecSub
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change objective a l v + l / 2 * sqNorm (vecSub v u) ≤ objective a l u
  linarith

theorem norm_nonneg {d : ℕ} (w : Fin d → ℝ) : 0 ≤ sqNorm w := by
  unfold sqNorm vecDot
  exact sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem simplex_coord_le_one {d : ℕ} {u : Fin d → ℝ} (hu : Simplex u) (i : Fin d) :
    u i ≤ 1 :=
  (single_le_sum (f := u) (fun j _ => hu.1 j) (mem_univ i)).trans hu.2

theorem simplex_norm_le_one {d : ℕ} {u : Fin d → ℝ} (hu : Simplex u) : sqNorm u ≤ 1 := by
  unfold sqNorm vecDot
  exact (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin d))) =>
    by nlinarith [mul_nonneg (hu.1 i) (sub_nonneg.mpr (simplex_coord_le_one hu i))])).trans hu.2

theorem simplex_diam {d : ℕ} {u v : Fin d → ℝ} (hu : Simplex u) (hv : Simplex v) :
    sqNorm (vecSub v u) ≤ 2 := by
  have h : sqNorm (vecSub v u) ≤ sqNorm u + sqNorm v := by
    unfold sqNorm vecDot vecSub
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [mul_nonneg (hu.1 i) (hv.1 i)]
  linarith [simplex_norm_le_one hu, simplex_norm_le_one hv]

/-- A gap of one regularizer unit between two score coordinates precludes
the lower score from having a positive coefficient. -/
theorem project_lower_zero {d : ℕ} (a : Fin d → ℝ) (l : ℝ) (hl : 0 < l)
    {i j : Fin d} (hne : i ≠ j) (hgap : a j + l ≤ a i) :
    project a l hl j = 0 := by
  let u := project a l hl
  have hu := project_simplex a l hl
  by_contra! hj
  have hp : 0 < u j := lt_of_le_of_ne (hu.1 j) (Ne.symm hj)
  have heqj := project_positive_eq a l hl j hp
  change l * u j = a j - threshold a l hl at heqj
  have hposi : 0 < (a i - threshold a l hl) / l := by
    apply div_pos _ hl
    nlinarith [mul_pos hl hp]
  have hi : 0 < u i := lt_of_lt_of_le hposi (le_max_right _ _)
  have heqi := project_positive_eq a l hl i hi
  change l * u i = a i - threshold a l hl at heqi
  have hle := simplex_coord_le_one hu i
  have hmul := mul_le_mul_of_nonneg_left hle hl.le
  nlinarith [mul_pos hl hp]
end
end HLower


open scoped BigOperators
open Finset
namespace HLower
noncomputable section
open DriveCurated.Batch235.DB995

def score {d : ℕ} (N : ℕ) (b l M : ℝ) (x0 x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i.val ≤ N then b + M * (x i - x0 i) - l * (i.val : ℝ) else 0

def coeff {d : ℕ} (N : ℕ) (b l M : ℝ) (hl : 0 < l) (x0 x : Fin d → ℝ) : Fin d → ℝ :=
  project (score N b l M x0 x) l hl

def funval {d : ℕ} (N : ℕ) (b l M : ℝ) (hl : 0 < l) (x0 x : Fin d → ℝ) : ℝ :=
  -b + objective (score N b l M x0 x) l (coeff N b l M hl x0 x)

def oracle {d : ℕ} (N : ℕ) (b l M : ℝ) (hl : 0 < l) (x0 x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => M * coeff N b l M hl x0 x i

def minimizer {d : ℕ} (N : ℕ) (b l M : ℝ) (x0 : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i.val ≤ N then x0 i - (b - l * (i.val : ℝ)) / M else x0 i

theorem coeff_outside_zero {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x : Fin d → ℝ)
    (i : Fin d) (hi : N < i.val) :
    coeff N b l M hl x0 x i = 0 := by
  apply project_zero
  simp [score, Nat.not_le.mpr hi]

theorem coeff_simplex {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x : Fin d → ℝ) :
    Simplex (coeff N b l M hl x0 x) := project_simplex _ _ _

theorem dot_score_difference {d N : ℕ} {b l M : ℝ}
    (x0 x y u : Fin d → ℝ) (hu : ∀ i, N < i.val → u i = 0) :
    objective (score N b l M x0 y) l u - objective (score N b l M x0 x) l u =
      M * vecDot u (vecSub y x) := by
  unfold objective vecDot vecSub
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ N
  · simp only [score, if_pos hi]; ring
  · simp [score, hi, hu i (lt_of_not_ge hi)]

theorem val_lb {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x : Fin d → ℝ)
    {u : Fin d → ℝ} (hu : Simplex u) :
    -b + objective (score N b l M x0 x) l u ≤ funval N b l M hl x0 x := by
  have hm := strong_opt (score N b l M x0 x) l hl u hu
  have hp := mul_nonneg (by positivity : 0 ≤ l / 2)
    (norm_nonneg (vecSub u (coeff N b l M hl x0 x)))
  unfold funval coeff at *
  linarith

theorem val_min {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (hM : 0 < M) (x0 : Fin d → ℝ) :
    funval N b l M hl x0 (minimizer N b l M x0) = -b := by
  have ha : score N b l M x0 (minimizer N b l M x0) = fun _ => 0 := by
    funext i
    by_cases hi : i.val ≤ N
    · simp only [score, minimizer, if_pos hi]
      field_simp
      <;> ring
    · simp [score, hi]
  have hc : coeff N b l M hl x0 (minimizer N b l M x0) = fun _ => 0 := by
    funext i
    unfold coeff
    rw [ha]
    exact project_zero _ _ _ _ le_rfl
  unfold funval
  rw [ha, hc]
  simp [objective]

theorem val_nonneg_shift {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x : Fin d → ℝ) :
    -b ≤ funval N b l M hl x0 x := by
  have hz : Simplex (fun _ : Fin d => (0 : ℝ)) := by simp [Simplex]
  simpa [objective] using val_lb (N := N) (b := b) (M := M) hl x0 x hz

theorem subgrad_val {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x y : Fin d → ℝ) :
    funval N b l M hl x0 x + vecDot (oracle N b l M hl x0 x) (vecSub y x) ≤
    funval N b l M hl x0 y := by
  let u := coeff N b l M hl x0 x
  have h := val_lb (N := N) (b := b) (M := M) hl x0 y (coeff_simplex (N := N) (b := b) (M := M) hl x0 x)
  have heq := dot_score_difference (N := N) (b := b) (l := l) (M := M) x0 x y u
    (fun i hi => coeff_outside_zero hl x0 x i hi)
  have hd : vecDot (oracle N b l M hl x0 x) (vecSub y x) = M * vecDot u (vecSub y x) := by
    unfold vecDot oracle u
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  change -b + objective (score N b l M x0 x) l u + _ ≤ _
  linarith

theorem bregman_bound {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x y : Fin d → ℝ) :
    let u := coeff N b l M hl x0 x
    let v := coeff N b l M hl x0 y
    funval N b l M hl x0 y - funval N b l M hl x0 x -
      vecDot (oracle N b l M hl x0 x) (vecSub y x) ≤
        M * vecDot (vecSub v u) (vecSub y x) - l / 2 * sqNorm (vecSub v u) := by
  dsimp only
  let u := coeff N b l M hl x0 x
  let v := coeff N b l M hl x0 y
  have hv := coeff_simplex (N := N) (b := b) (M := M) hl x0 y
  have hx := strong_opt (score N b l M x0 x) l hl v hv
  change objective (score N b l M x0 x) l v + l / 2 * sqNorm (vecSub v u) ≤
    objective (score N b l M x0 x) l u at hx
  have heq := dot_score_difference (N := N) (b := b) (l := l) (M := M) x0 x y v
    (fun i hi => coeff_outside_zero hl x0 y i hi)
  have hd : vecDot (oracle N b l M hl x0 x) (vecSub y x) =
      M * vecDot u (vecSub y x) := by
    unfold vecDot oracle u
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hsub : vecDot (vecSub v u) (vecSub y x) = vecDot v (vecSub y x) - vecDot u (vecSub y x) := by
    unfold vecDot vecSub
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change (-b + objective (score N b l M x0 y) l v) -
    (-b + objective (score N b l M x0 x) l u) - _ ≤ _
  rw [hd, hsub]
  linarith

theorem young_dot {d : ℕ} {a M : ℝ} (ha : 0 < a) (u w : Fin d → ℝ) :
    M * vecDot u w ≤ a / 2 * sqNorm w + (M^2 / a) / 2 * sqNorm u := by
  unfold sqNorm vecDot
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hsq := sq_nonneg (a * w i - M * u i)
  have h : 0 ≤ (a * w i - M * u i)^2 / (2*a) :=
    div_nonneg hsq (by positivity)
  have heq : (a * w i - M * u i)^2 / (2*a) =
      a / 2 * (w i * w i) + (M^2 / a) / 2 * (u i * u i) - M * (u i * w i) := by
    field_simp
    <;> ring
  rw [heq] at h
  linarith

theorem inexact_val {d N : ℕ} {b l M κ q : ℝ}
    (hl : 0 < l) (hκ : 0 < κ)
    (hscale : ∀ δ : ℝ, 0 < δ → M^2 * δ ^ q ≤ κ * (δ + l))
    (x0 x y : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    funval N b l M hl x0 y ≤ funval N b l M hl x0 x +
      vecDot (oracle N b l M hl x0 x) (vecSub y x) +
        ((κ / (δ ^ q)) / 2) * sqNorm (vecSub y x) + δ := by
  let a : ℝ := κ / δ ^ q
  have ha : 0 < a := div_pos hκ (Real.rpow_pos_of_pos hδ _)
  let u := coeff N b l M hl x0 x
  let v := coeff N b l M hl x0 y
  have hb := bregman_bound (N := N) (b := b) (M := M) hl x0 x y
  change _ ≤ M * vecDot (vecSub v u) (vecSub y x) - l / 2 * sqNorm (vecSub v u) at hb
  have hy := young_dot ha (M := M) (vecSub v u) (vecSub y x)
  have h2 : sqNorm (vecSub v u) ≤ 2 :=
    simplex_diam (coeff_simplex hl x0 x) (coeff_simplex hl x0 y)
  have hz := norm_nonneg (vecSub v u)
  have hcoef : M^2 / a ≤ δ + l := by
    apply (div_le_iff₀ ha).2
    change M^2 ≤ (δ+l) * (κ / δ^q)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).2 (by nlinarith [hscale δ hδ])
  have hmul : (M^2 / a - l) / 2 * sqNorm (vecSub v u) ≤
      (δ / 2) * sqNorm (vecSub v u) :=
    mul_le_mul_of_nonneg_right (by linarith) hz
  have hmul2 : (δ / 2) * sqNorm (vecSub v u) ≤ δ := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)]
  change _ ≤ _ + _ + a / 2 * _ + _
  linarith

def instanceWith {d N : ℕ} (b l M κ D q : ℝ) (hl : 0 < l) (hM : 0 < M)
    (hκ : 0 < κ)
    (hscale : ∀ δ : ℝ, 0 < δ → M^2 * δ ^ q ≤ κ * (δ + l))
    (x0 : Fin d → ℝ)
    (hdist : sqNorm (vecSub x0 (minimizer N b l M x0)) ≤ D*D) :
    InexactlySmoothInstance d κ D q where
  f := funval N b l M hl x0
  g := oracle N b l M hl x0
  x₀ := x0
  xStar := minimizer N b l M x0
  isMin x := by rw [val_min hl hM]; exact val_nonneg_shift hl x0 x
  distBound := hdist
  subgrad := subgrad_val hl x0
  inexactSmooth x y δ hδ := inexact_val hl hκ hscale x0 x y δ hδ
end
end HLower


open scoped BigOperators
open Finset
namespace HLower
noncomputable section
open DriveCurated.Batch235.DB995

def FixedTail {d : ℕ} (t : ℕ) (x0 x : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, t ≤ i.val → x i = x0 i

theorem oracle_zero_tail {d N t : ℕ} {b l M : ℝ} (hl : 0 < l)
    (hd : N < d) (ht : t ≤ N) {x0 x : Fin d → ℝ} (hf : FixedTail t x0 x) :
    ∀ i : Fin d, t < i.val → oracle N b l M hl x0 x i = 0 := by
  intro i hi
  by_cases hin : N < i.val
  · simp [oracle, coeff_outside_zero hl x0 x i hin]
  · have ht' : t < d := lt_of_le_of_lt ht hd
    let j : Fin d := ⟨t, ht'⟩
    have hji : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
    have ha : score N b l M x0 x i + l ≤ score N b l M x0 x j := by
      have hij : (t : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hi
      have htj : j.val ≤ N := ht
      have heqi := hf i hi.le
      have heqj := hf j (by simp [j])
      have hle : i.val ≤ N := le_of_not_gt hin
      simp only [score, if_pos hle, if_pos htj, heqi, heqj, sub_self, mul_zero, add_zero]
      change b - l * (i.val : ℝ) + l ≤ b - l * (t : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left hij hl.le]
    have hz : coeff N b l M hl x0 x i = 0 :=
      project_lower_zero _ _ hl hji ha
    simp [oracle, hz]

theorem span_fixed_tail {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (hd : N < d)
    {x0 xN : Fin d → ℝ}
    (hspan : IsSubgradientSpanOutput (oracle N b l M hl x0) x0 N xN) :
    FixedTail N x0 xN := by
  obtain ⟨traj, h0, hN, hstep⟩ := hspan
  have ht : ∀ t : ℕ, ∀ ht : t < N + 1, FixedTail t x0 (traj ⟨t, ht⟩) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hlt
      cases t with
      | zero =>
        intro i hi
        rw [h0]
      | succ t =>
        have htn : t < N := by omega
        obtain ⟨cs, hc⟩ := hstep ⟨t, htn⟩
        intro i hi
        rw [hc i]
        have hz : (∑ j : Fin (t+1), cs j *
            oracle N b l M hl x0 (traj ⟨j.val, by omega⟩) i) = 0 := by
          apply sum_eq_zero
          intro j _
          have hj := ih j.val (by omega) (by omega)
          have hzj := oracle_zero_tail (N := N) (b := b) (M := M) hl hd
            (show j.val ≤ N by omega) hj i (by omega)
          rw [hzj, mul_zero]
        rw [hz, add_zero]
  rw [← hN]
  exact ht N (by omega)

def unit {d : ℕ} (i : Fin d) : Fin d → ℝ := fun j => if j = i then 1 else 0

theorem unit_simplex {d : ℕ} (i : Fin d) : Simplex (unit i) := by
  constructor
  · intro j; simp [unit]; split <;> norm_num
  · simp [unit]

theorem unit_objective {d : ℕ} (i : Fin d) (a : Fin d → ℝ) (l : ℝ) :
    objective a l (unit i) = a i - l / 2 := by
  unfold objective
  rw [sum_eq_single i]
  · simp [unit]
  · intro j _ hne
    simp [unit, hne]
  · simp

theorem tail_gap {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (hM : 0 < M)
    (hd : N < d) {x0 x : Fin d → ℝ} (ht : FixedTail N x0 x) :
    b - l * (N : ℝ) - l / 2 ≤
      funval N b l M hl x0 x - funval N b l M hl x0 (minimizer N b l M x0) := by
  let i : Fin d := ⟨N, hd⟩
  have hb := val_lb (N := N) (b := b) (M := M) hl x0 x (unit_simplex i)
  rw [unit_objective] at hb
  have ha : score N b l M x0 x i = b - l * (N : ℝ) := by
    have hfix := ht i (by simp [i])
    simp [score, i, hfix]
  rw [ha] at hb
  rw [val_min hl hM]
  linarith

theorem parametric_lower {d N : ℕ} {b l M κ D q : ℝ}
    (hl : 0 < l) (hM : 0 < M) (hκ : 0 < κ) (hd : N < d)
    (hscale : ∀ δ : ℝ, 0 < δ → M^2 * δ ^ q ≤ κ * (δ + l))
    (x0 : Fin d → ℝ)
    (hdist : sqNorm (vecSub x0 (minimizer N b l M x0)) ≤ D*D) :
    ∃ inst : InexactlySmoothInstance d κ D q,
      inst.x₀ = x0 ∧ ∀ xN : Fin d → ℝ,
        IsSubgradientSpanOutput inst.g x0 N xN →
          b - l * (N : ℝ) - l/2 ≤ inst.f xN - inst.f inst.xStar := by
  refine ⟨instanceWith b l M κ D q hl hM hκ hscale x0 hdist, rfl, ?_⟩
  intro xN hs
  exact tail_gap hl hM hd (span_fixed_tail hl hd hs)

theorem sum_square_range (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, (c - (i : ℝ))^2 =
      (n : ℝ)*c^2 - c*(n : ℝ)*((n : ℝ)-1) +
      (n : ℝ)*((n : ℝ)-1)*(2*(n : ℝ)-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem minimizer_distance_formula {d N : ℕ} {b l M : ℝ} (hM : 0 < M)
    (hd : N < d) (x0 : Fin d → ℝ) :
    M^2 * sqNorm (vecSub x0 (minimizer N b l M x0)) =
      ∑ i ∈ range (N+1), (b-l*(i : ℝ))^2 := by
  unfold sqNorm vecDot vecSub
  rw [mul_sum]
  have heq : (∑ i : Fin d, M^2 * ((x0 i - minimizer N b l M x0 i) *
        (x0 i - minimizer N b l M x0 i))) =
      ∑ i : Fin d, if i.val ≤ N then (b-l*(i.val : ℝ))^2 else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ N
    · simp only [minimizer, if_pos hi]
      field_simp
      <;> ring
    · simp [minimizer, hi]
  rw [heq]
  change (∑ i : Fin d, (fun j : ℕ => if j ≤ N then (b-l*(j:ℝ))^2 else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ N then (b-l*(j:ℝ))^2 else 0) d]
  -- Remove the zero tail outside the first N+1 coordinates.
  have hsub : range (N+1) ⊆ range d := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub (fun i hi hout => by
    have hg : ¬ i ≤ N := by simpa using hout
    simp [hg])]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ N := by simpa using hi
  simp [hle]

theorem midpoint_distance {d N : ℕ} {l M s : ℝ} (hl : 0 < l) (hM : 0 < M)
    (hd : N < d) (x0 : Fin d → ℝ) :
    let a : ℝ := (N:ℝ)+1
    let b : ℝ := l*((s+1)*a - 1/2)
    M^2 * sqNorm (vecSub x0 (minimizer N b l M x0)) =
      l^2 * (a^3 * (s^2+s+1/3) - a/12) := by
  dsimp
  rw [minimizer_distance_formula hM hd]
  have heq : (∑ i ∈ range (N+1), (l*((s+1)*((N:ℝ)+1)-1/2)-l*(i:ℝ))^2) =
      l^2 * ∑ i ∈ range (N+1), (((s+1)*((N:ℝ)+1)-1/2)-(i:ℝ))^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq, sum_square_range]
  push_cast
  ring

theorem midpoint_hard_instance {d N : ℕ} {l M κ D q s : ℝ}
    (hl : 0 < l) (hM : 0 < M) (hκ : 0 < κ) (hd : N < d)
    (hscale : ∀ δ : ℝ, 0 < δ → M^2 * δ ^ q ≤ κ * (δ + l))
    (x0 : Fin d → ℝ)
    (hdist : l^2 * ((N:ℝ)+1)^3 * (s^2+s+1/3) ≤ M^2 * D^2) :
    ∃ inst : InexactlySmoothInstance d κ D q,
      inst.x₀ = x0 ∧ ∀ xN : Fin d → ℝ,
        IsSubgradientSpanOutput inst.g x0 N xN →
          l*s*((N:ℝ)+1) ≤ inst.f xN - inst.f inst.xStar := by
  let a : ℝ := (N:ℝ)+1
  let b : ℝ := l*((s+1)*a - 1/2)
  have heq := midpoint_distance (N := N) (s := s) hl hM hd x0
  change M^2 * sqNorm (vecSub x0 (minimizer N b l M x0)) =
      l^2 * (a^3*(s^2+s+1/3)-a/12) at heq
  have hp : 0 ≤ l^2 * (a/12) := by dsimp [a]; positivity
  have hnorm : sqNorm (vecSub x0 (minimizer N b l M x0)) ≤ D*D := by
    have hh : M^2 * sqNorm (vecSub x0 (minimizer N b l M x0)) ≤ M^2 * (D*D) := by
      change l^2*a^3*(s^2+s+1/3) ≤ M^2*D^2 at hdist
      rw [heq]; nlinarith
    exact le_of_mul_le_mul_left hh (by positivity)
  obtain ⟨inst, hx0, hi⟩ := parametric_lower hl hM hκ hd hscale x0 hnorm
  refine ⟨inst, hx0, fun x hx => ?_⟩
  have hh := hi x hx
  have hid : b - l*(N:ℝ) - l/2 = l*s*((N:ℝ)+1) := by
    dsimp [b,a]
    ring
  rwa [hid] at hh
end
end HLower


open scoped BigOperators
namespace HLower
noncomputable section
open DriveCurated.Batch235.DB995

def weight (q : ℝ) : ℝ := q^q * (1-q)^(1-q)

theorem weight_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < weight q := by
  rcases hq0.eq_or_lt with rfl | hq0
  · norm_num [weight, Real.rpow_zero, Real.rpow_one]
  rcases hq1.eq_or_lt with rfl | hq1
  · norm_num [weight, Real.rpow_zero, Real.rpow_one]
  exact mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos (by linarith) _)

theorem weighted_budget {q l δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl : 0 < l) (hδ : 0 < δ) :
    δ^q * l^(1-q) ≤ weight q * (δ+l) := by
  rcases hq0.eq_or_lt with rfl | hq0
  · norm_num [weight, Real.rpow_zero, Real.rpow_one]
    linarith
  rcases hq1.eq_or_lt with rfl | hq1
  · norm_num [weight, Real.rpow_zero, Real.rpow_one]
    linarith
  have h1 : 0 < 1-q := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted hq0.le h1.le
    (div_nonneg hδ.le hq0.le) (div_nonneg hl.le h1.le)
    (show q+(1-q)=1 by ring)
  rw [show q*(δ/q)+(1-q)*(l/(1-q)) = δ+l by field_simp] at h
  rw [Real.div_rpow hδ.le hq0.le, Real.div_rpow hl.le h1.le] at h
  have hprod := mul_le_mul_of_nonneg_right h (weight_pos hq0.le hq1.le).le
  have heq : (δ^q/q^q*(l^(1-q)/(1-q)^(1-q)))*weight q =
      δ^q*l^(1-q) := by
    unfold weight
    have hp := (Real.rpow_pos_of_pos hq0 q).ne'
    have hp' := (Real.rpow_pos_of_pos h1 (1-q)).ne'
    field_simp
  rw [heq] at hprod
  nlinarith

def shape (s : ℝ) : ℝ := s^2+s+1/3

theorem shape_pos {s : ℝ} (hs : 0 < s) : 0 < shape s := by
  unfold shape
  positivity

def chainCoeff (q s : ℝ) : ℝ := s / (weight q * shape s)^((1:ℝ)/(q+1))

theorem coefficient_lower {d N : ℕ} {κ D q s : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s)
    (hd : N < d) (x0 : Fin d → ℝ) :
    ∃ inst : InexactlySmoothInstance d κ D q,
      inst.x₀ = x0 ∧ ∀ xN : Fin d → ℝ,
        IsSubgradientSpanOutput inst.g x0 N xN →
          chainCoeff q s * minimaxRateScale κ D q N ≤ inst.f xN - inst.f inst.xStar := by
  let a : ℝ := (N:ℝ)+1
  let W : ℝ := weight q
  let A : ℝ := shape s
  let p : ℝ := 1/(q+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hW : 0 < W := weight_pos hq0 hq1
  have hA : 0 < A := shape_pos hs
  have hq : 0 < q+1 := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  let T : ℝ := κ*D^2/(W*A*a^3)
  let l : ℝ := T^p
  let M : ℝ := Real.sqrt (κ*l^(1-q)/W)
  have hT : 0 < T := by dsimp [T]; positivity
  have hl : 0 < l := Real.rpow_pos_of_pos hT _
  have hMm : 0 < κ*l^(1-q)/W := by positivity
  have hM : 0 < M := Real.sqrt_pos.2 hMm
  have hMsq : M^2 = κ*l^(1-q)/W := Real.sq_sqrt hMm.le
  have hpow : l^(q+1) = T := by
    dsimp [l]
    rw [← Real.rpow_mul hT.le, show p*(q+1)=1 by dsimp [p]; field_simp, Real.rpow_one]
  have hscale (δ : ℝ) (hδ : 0 < δ) : M^2*δ^q ≤ κ*(δ+l) := by
    rw [hMsq]
    have hbud := weighted_budget hq0 hq1 hl hδ
    change δ^q * l^(1-q) ≤ W*(δ+l) at hbud
    have hh := mul_le_mul_of_nonneg_left hbud hκ.le
    apply le_of_mul_le_mul_right ?_ hW
    calc
      _ = κ*(δ^q*l^(1-q))  := by field_simp
      _ ≤ κ*(W*(δ+l)) := hh
      _ = _ := by ring
  have hdist : l^2 * a^3 * (s^2+s+1/3) ≤ M^2*D^2 := by
    change l^2*a^3*A ≤ M^2*D^2
    have h2 : l^2 = l^(q+1)*l^(1-q) := by
      rw [← Real.rpow_add hl, show q+1+(1-q)=(2:ℝ) by ring]
      norm_num
    rw [h2, hpow, hMsq]
    dsimp [T]
    apply le_of_eq
    field_simp
    <;> ring
  obtain ⟨inst,hx,hi⟩ := midpoint_hard_instance hl hM hκ hd hscale x0 hdist
  refine ⟨inst,hx,fun x h => ?_⟩
  have heq : l*s*a = chainCoeff q s * minimaxRateScale κ D q N := by
    unfold chainCoeff minimaxRateScale
    change T^p*s*a = (s/(W*A)^p) * (κ^p*D^((2:ℝ)/(q+1))/a^((2-q)/(q+1)))
    dsimp [T]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hκ.le (sq_nonneg D),
      Real.mul_rpow (mul_nonneg hW.le hA.le) (by positivity)]
    have hDpow : (D^2)^p = D^((2:ℝ)/(q+1)) := by
      rw [show D^2 = D^(2:ℝ) by norm_num, ← Real.rpow_mul hD.le]
      congr 1
      dsimp [p]; ring
    have hapow : (a^3)^p = a^(3*p) := by
      rw [show a^3 = a^(3:ℝ) by norm_num, ← Real.rpow_mul ha.le]
    have harr : 3*p = (2-q)/(q+1)+1 := by
      dsimp [p]; field_simp; ring
    rw [hDpow, hapow, harr, Real.rpow_add ha, Real.rpow_one]
    have hwa : 0 < (W*A)^p := Real.rpow_pos_of_pos (mul_pos hW hA) _
    have hap : 0 < a^((2-q)/(q+1)) := Real.rpow_pos_of_pos ha _
    field_simp
  rw [← heq]
  exact hi x h

theorem endpoint_coeff (s : ℝ) (hs : 0 < s) :
    s/(s+1) ≤ chainCoeff 1 s := by
  have hW : weight 1 = 1 := by norm_num [weight, Real.rpow_zero, Real.rpow_one]
  have hshape : shape s ≤ (s+1)^2 := by unfold shape; nlinarith
  have hs1 : 0 < s+1 := by linarith
  have hroot : Real.sqrt (shape s) ≤ s+1 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hs1.le,hshape⟩
  have hp : 0 < Real.sqrt (shape s) := Real.sqrt_pos.2 (shape_pos hs)
  unfold chainCoeff
  rw [hW, one_mul, show (1:ℝ)/(1+1)=1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_left hs.le hp hroot

/-- The exact catalogue bound at q=1, in every dimension d>=N+2.
No asymptotic dimension extension is required. -/
theorem exact_q_one (κ D : ℝ) (hκ : 0 < κ) (hD : 0 < D) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N d : ℕ, N₀ ≤ N → N+2 ≤ d →
      ∀ x0 : Fin d → ℝ, ∃ inst : InexactlySmoothInstance d κ D 1,
        inst.x₀ = x0 ∧ ∀ xN : Fin d → ℝ,
          IsSubgradientSpanOutput inst.g x0 N xN →
            (leadingCoeff 1-ε)*minimaxRateScale κ D 1 N ≤ inst.f xN - inst.f inst.xStar := by
  intro ε hε
  let s := 1/ε
  have hs : 0 < s := by dsimp [s]; positivity
  have hsc : 1-ε ≤ s/(s+1) := by
    have hss : ε*s=1 := by dsimp [s]; field_simp
    apply (le_div_iff₀ (show 0<s+1 by positivity)).2
    nlinarith
  have hlead : leadingCoeff 1 = 1 := by
    unfold leadingCoeff
    norm_num [Real.rpow_zero, Real.one_rpow]
  refine ⟨0, fun N d _ hd x0 => ?_⟩
  obtain ⟨inst,hx,hi⟩ := coefficient_lower hκ hD (q := 1) (s := s)
    (by norm_num) (by norm_num) hs (show N<d by omega) x0
  refine ⟨inst,hx,fun x h => ?_⟩
  rw [hlead]
  have hr : 0 ≤ minimaxRateScale κ D 1 N := by
    unfold minimaxRateScale
    positivity
  exact (mul_le_mul_of_nonneg_right (hsc.trans (endpoint_coeff s hs)) hr).trans (hi x h)
end
end HLower


open scoped BigOperators
open Finset
namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

def clipped {d : ℕ} (a l : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i => max 0 ((a i-t)/l i)

def total {d : ℕ} (a l : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ i, clipped a l t i

theorem continuous_total {d : ℕ} (a l : Fin d → ℝ) : Continuous (total a l) := by
  unfold total clipped
  fun_prop

theorem threshold_exists {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ t : ℝ, 0 ≤ t ∧ total a l t ≤ 1 ∧ t*(1-total a l t)=0 := by
  by_cases h : total a l 0 ≤ 1
  · exact ⟨0,le_rfl,h,by simp⟩
  let B : ℝ := ∑ i, max (a i) 0
  have hB : 0≤B := sum_nonneg fun i _ => le_max_right _ _
  have hb i : a i ≤ B :=
    (le_max_left _ _).trans (single_le_sum (f := fun j => max (a j) 0)
      (fun j _ => le_max_right _ _) (mem_univ i))
  have hz : total a l B=0 := by
    unfold total clipped
    apply sum_eq_zero
    intro i _
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb i)) (hl i).le)
  have hm : (1:ℝ) ∈ Set.Icc (total a l B) (total a l 0) := by
    rw [hz]
    exact ⟨by norm_num,le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨t,ht,ht1⟩ := intermediate_value_Icc' hB (continuous_total a l).continuousOn hm
  exact ⟨t,ht.1,ht1.le,by rw [ht1]; ring⟩

def threshold {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i) : ℝ :=
  Classical.choose (threshold_exists a l hl)

theorem threshold_spec {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i) :
    0≤threshold a l hl ∧ total a l (threshold a l hl)≤1 ∧
      threshold a l hl*(1-total a l (threshold a l hl))=0 :=
  Classical.choose_spec (threshold_exists a l hl)

def project {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i) : Fin d → ℝ :=
  clipped a l (threshold a l hl)

theorem project_simplex {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i) :
    Simplex (project a l hl) :=
  ⟨fun i => le_max_left _ _, (threshold_spec a l hl).2.1⟩

theorem project_zero {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i)
    (i : Fin d) (hi : a i≤0) : project a l hl i=0 := by
  unfold project clipped
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [(threshold_spec a l hl).1]) (hl i).le)

theorem project_positive_eq {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i)
    (i : Fin d) (hi : 0<project a l hl i) :
    l i * project a l hl i = a i-threshold a l hl := by
  unfold project clipped at *
  have hp : 0<(a i-threshold a l hl)/l i := by
    by_contra! h
    rw [max_eq_left h] at hi
    exact (lt_irrefl 0 hi)
  rw [max_eq_right hp.le]
  have hn := (hl i).ne'
  field_simp

theorem project_kkt {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i)
    (v : Fin d → ℝ) (hv : Simplex v) :
    ∑ i, (a i-l i*project a l hl i)*(v i-project a l hl i) ≤ 0 := by
  let u := project a l hl
  let t := threshold a l hl
  have hu := project_simplex a l hl
  have ht := threshold_spec a l hl
  have hc i : (a i-l i*u i)*(v i-u i) ≤ t*(v i-u i) := by
    by_cases h : 0<u i
    · have hh := project_positive_eq a l hl i h
      change l i*u i=a i-t at hh
      rw [show a i-l i*u i=t by linarith]
    · have hz : u i=0 := le_antisymm (le_of_not_gt h) (hu.1 i)
      have hat : a i≤t := by
        by_contra! hh
        have hp := div_pos (sub_pos.mpr hh) (hl i)
        have hmax : (a i-t)/l i≤u i := le_max_right _ _
        linarith
      rw [hz]
      simp
      exact mul_le_mul_of_nonneg_right hat (hv.1 i)
  change ∑ i, (a i-l i*u i)*(v i-u i) ≤0
  calc
    _ ≤ ∑ i, t*(v i-u i) := sum_le_sum fun i _ => hc i
    _ = t*((∑ i,v i)-∑ i,u i) := by rw [← mul_sum,sum_sub_distrib]
    _ ≤ t*(1-∑ i,u i) := mul_le_mul_of_nonneg_left (by linarith [hv.2]) ht.1
    _ = 0 := ht.2.2

def objective {d : ℕ} (a l v : Fin d → ℝ) : ℝ :=
  ∑ i, (a i*v i-l i/2*(v i)^2)

def penalty {d : ℕ} (l u v : Fin d → ℝ) : ℝ :=
  ∑ i, l i/2*(v i-u i)^2

theorem penalty_nonneg {d : ℕ} (l u v : Fin d → ℝ) (hl : ∀ i, 0<l i) :
    0 ≤ penalty l u v := by
  unfold penalty
  exact sum_nonneg fun i _ => mul_nonneg (by linarith [hl i]) (sq_nonneg _)

theorem strong_opt {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i)
    (v : Fin d → ℝ) (hv : Simplex v) :
    objective a l v + penalty l (project a l hl) v ≤ objective a l (project a l hl) := by
  let u := project a l hl
  have hk := project_kkt a l hl v hv
  change ∑ i, (a i-l i*u i)*(v i-u i) ≤0 at hk
  have hid : objective a l v + penalty l u v - objective a l u =
      ∑ i,(a i-l i*u i)*(v i-u i) := by
    unfold objective penalty
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change objective a l v + penalty l u v ≤ objective a l u
  linarith

/-- It is the EARLIER coefficient's regularizer that determines exclusion. -/
theorem project_lower_zero {d : ℕ} (a l : Fin d → ℝ) (hl : ∀ i, 0<l i)
    {i j : Fin d} (hgap : a j+l i≤a i) :
    project a l hl j=0 := by
  let u := project a l hl
  have hu := project_simplex a l hl
  by_contra! hj
  have hp : 0<u j := lt_of_le_of_ne (hu.1 j) (Ne.symm hj)
  have heqj := project_positive_eq a l hl j hp
  change l j*u j=a j-threshold a l hl at heqj
  have hpos : 0<(a i-threshold a l hl)/l i := by
    apply div_pos _ (hl i)
    nlinarith [mul_pos (hl j) hp,hl i]
  have hi : 0<u i := lt_of_lt_of_le hpos (le_max_right _ _)
  have heqi := project_positive_eq a l hl i hi
  change l i*u i=a i-threshold a l hl at heqi
  have hle := simplex_coord_le_one hu i
  have hmul := mul_le_mul_of_nonneg_left hle (hl i).le
  nlinarith [mul_pos (hl j) hp]

end
end HVariable


open scoped BigOperators
open Finset
namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

def score {d : ℕ} (N : ℕ) (b M : Fin d → ℝ) (x0 x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i.val≤N then b i+M i*(x i-x0 i) else 0

def coeff {d : ℕ} (N : ℕ) (b l M : Fin d → ℝ) (hl : ∀ i, 0 < l i) (x0 x : Fin d → ℝ) :
    Fin d → ℝ := project (score N b M x0 x) l hl

def funval {d : ℕ} (N : ℕ) (b l M : Fin d → ℝ) (hl : ∀ i, 0 < l i) (x0 x : Fin d → ℝ) : ℝ :=
  objective (score N b M x0 x) l (coeff N b l M hl x0 x)

def oracle {d : ℕ} (N : ℕ) (b l M : Fin d → ℝ) (hl : ∀ i, 0 < l i) (x0 x : Fin d → ℝ) :
    Fin d → ℝ := fun i => M i*coeff N b l M hl x0 x i

def minimizer {d : ℕ} (N : ℕ) (b M x0 : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i.val≤N then x0 i-b i/M i else x0 i

theorem coeff_outside {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x : Fin d → ℝ)
    (i : Fin d) (hi : N < i.val) : coeff N b l M hl x0 x i=0 := by
  apply project_zero
  simp [score, Nat.not_le.mpr hi]

theorem coeff_simplex {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x : Fin d → ℝ) :
    Simplex (coeff N b l M hl x0 x) := project_simplex _ _ _

theorem val_lb {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x : Fin d → ℝ)
    {u : Fin d → ℝ} (hu : Simplex u) :
    objective (score N b M x0 x) l u ≤ funval N b l M hl x0 x := by
  have h := strong_opt (score N b M x0 x) l hl u hu
  have hpen := penalty_nonneg l (coeff N b l M hl x0 x) u hl
  change objective (score N b M x0 x) l u + penalty l (coeff N b l M hl x0 x) u ≤
      funval N b l M hl x0 x at h
  linarith

theorem val_min {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (hM : ∀ i,0 < M i)
    (x0 : Fin d → ℝ) :
    funval N b l M hl x0 (minimizer N b M x0)=0 := by
  have ha : score N b M x0 (minimizer N b M x0) = fun _ => 0 := by
    funext i
    by_cases hi : i.val≤N
    · simp only [score,minimizer,if_pos hi]
      have hm := (hM i).ne'
      field_simp; ring
    · simp [score,hi]
  have hc : coeff N b l M hl x0 (minimizer N b M x0)=fun _=>0 := by
    funext i
    unfold coeff
    rw [ha]
    exact project_zero _ _ _ _ le_rfl
  unfold funval
  rw [ha,hc]
  simp [objective]

theorem val_nonneg {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x : Fin d → ℝ) :
    0 ≤ funval N b l M hl x0 x := by
  have hz : Simplex (fun _ : Fin d => (0:ℝ)) := by simp [Simplex]
  simpa [objective] using val_lb (N := N) (b := b) (M := M) hl x0 x hz

theorem obj_difference {d N : ℕ} {b l M : Fin d → ℝ} (x0 x y u : Fin d → ℝ)
    (hu : ∀ i, N < i.val → u i=0) :
    objective (score N b M x0 y) l u - objective (score N b M x0 x) l u =
      ∑ i, M i*u i*(y i-x i) := by
  unfold objective
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val≤N
  · simp only [score,if_pos hi]; ring
  · simp [score,hi,hu i (lt_of_not_ge hi)]

theorem subgrad_val {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x y : Fin d → ℝ) :
    funval N b l M hl x0 x + vecDot (oracle N b l M hl x0 x) (vecSub y x) ≤
      funval N b l M hl x0 y := by
  let u := coeff N b l M hl x0 x
  have h := val_lb (N := N) (b := b) (M := M) hl x0 y (coeff_simplex (N := N) (b := b) (M := M) hl x0 x)
  have heq := obj_difference (N := N) (b := b) (l := l) (M := M) x0 x y u
    (fun i hi => coeff_outside hl x0 x i hi)
  change objective (score N b M x0 x) l u + ∑ i,M i*u i*(y i-x i) ≤ _
  linarith

theorem bregman_bound {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (x0 x y : Fin d → ℝ) :
    let u := coeff N b l M hl x0 x
    let v := coeff N b l M hl x0 y
    funval N b l M hl x0 y-funval N b l M hl x0 x-
      vecDot (oracle N b l M hl x0 x) (vecSub y x) ≤
        ∑ i, (M i*(v i-u i)*(y i-x i)-l i/2*(v i-u i)^2) := by
  dsimp only
  let u := coeff N b l M hl x0 x
  let v := coeff N b l M hl x0 y
  have hx := strong_opt (score N b M x0 x) l hl v
    (coeff_simplex (N := N) (b := b) (M := M) hl x0 y)
  change objective (score N b M x0 x) l v + penalty l u v ≤
      objective (score N b M x0 x) l u at hx
  have heq := obj_difference (N := N) (b := b) (l := l) (M := M) x0 x y v
    (fun i hi => coeff_outside hl x0 y i hi)
  have hsum : (∑ i, (M i*(v i-u i)*(y i-x i)-l i/2*(v i-u i)^2)) =
      (∑ i,M i*v i*(y i-x i))-(∑ i,M i*u i*(y i-x i))-penalty l u v := by
    unfold penalty
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change objective (score N b M x0 y) l v-objective (score N b M x0 x) l u-
    (∑ i,M i*u i*(y i-x i))≤_
  rw [hsum]
  linarith

theorem weighted_young {d : ℕ} (l M u v w : Fin d → ℝ) (a δ : ℝ) (ha : 0 < a) (hδ : 0≤δ)
    (hs : ∀ i, M i^2/a≤δ+l i) (hu : Simplex u) (hv : Simplex v) :
    ∑ i,(M i*(v i-u i)*w i-l i/2*(v i-u i)^2) ≤ a/2*sqNorm w+δ := by
  have hc i : M i*(v i-u i)*w i-l i/2*(v i-u i)^2 ≤
      a/2*(w i*w i)+δ/2*((v i-u i)*(v i-u i)) := by
    have h0 : 0≤(a*w i-M i*(v i-u i))^2/(2*a) := div_nonneg (sq_nonneg _) (by positivity)
    have he : (a*w i-M i*(v i-u i))^2/(2*a) =
        a/2*(w i*w i)+(M i^2/a)/2*(v i-u i)^2-M i*(v i-u i)*w i := by
      field_simp; ring
    rw [he] at h0
    have hm := mul_le_mul_of_nonneg_right (show (M i^2/a)/2≤(δ+l i)/2 by linarith [hs i]) (sq_nonneg (v i-u i))
    nlinarith
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin d))) => hc i)
  have hsum : (∑ i, (a/2*(w i*w i)+δ/2*((v i-u i)*(v i-u i)))) =
      a/2*sqNorm w+δ/2*sqNorm (vecSub v u) := by
    simp [sqNorm,vecDot,vecSub,sum_add_distrib,← mul_sum]
  rw [hsum] at h
  have hd := simplex_diam hu hv
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤δ/2 by positivity)]

theorem inexact_val {d N : ℕ} {b l M : Fin d → ℝ} {κ q : ℝ} (hl : ∀ i,0 < l i)
    (hκ : 0<κ) (hscale : ∀ i (δ : ℝ), 0<δ → M i^2*δ^q≤κ*(δ+l i))
    (x0 x y : Fin d → ℝ) (δ : ℝ) (hδ : 0<δ) :
    funval N b l M hl x0 y ≤ funval N b l M hl x0 x +
      vecDot (oracle N b l M hl x0 x) (vecSub y x)+((κ/(δ^q))/2)*sqNorm (vecSub y x)+δ := by
  let a := κ/δ^q
  have ha : 0 < a := div_pos hκ (Real.rpow_pos_of_pos hδ _)
  have hb := bregman_bound (N := N) (b := b) (M := M) hl x0 x y
  have hs i : M i^2/a≤δ+l i := by
    apply (div_le_iff₀ ha).2
    change M i^2≤(δ+l i)*(κ/δ^q)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).2 (by nlinarith [hscale i δ hδ])
  have hY := weighted_young l M (coeff N b l M hl x0 x) (coeff N b l M hl x0 y)
    (vecSub y x) a δ ha hδ.le hs (coeff_simplex hl x0 x) (coeff_simplex hl x0 y)
  dsimp only at hb
  change _ ≤ _+_+a/2*_+_
  exact (by linarith [hb.trans hY])

def instanceWith {d N : ℕ} (b l M : Fin d → ℝ) (κ D q : ℝ)
    (hl : ∀ i,0 < l i) (hM : ∀ i,0 < M i) (hκ : 0<κ)
    (hscale : ∀ i (δ : ℝ),0<δ→ M i^2*δ^q≤κ*(δ+l i))
    (x0 : Fin d → ℝ) (hdist : sqNorm (vecSub x0 (minimizer N b M x0))≤D*D) :
    InexactlySmoothInstance d κ D q where
  f := funval N b l M hl x0
  g := oracle N b l M hl x0
  x₀ := x0
  xStar := minimizer N b M x0
  isMin x := by rw [val_min hl hM]; exact val_nonneg hl x0 x
  distBound := hdist
  subgrad := subgrad_val hl x0
  inexactSmooth x y δ hδ := inexact_val hl hκ hscale x0 x y δ hδ

end
end HVariable


open scoped BigOperators
open Finset
namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

theorem oracle_zero_tail {d N t : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i)
    (hd : N < d) (ht : t≤N)
    (hgap : ∀ i j : Fin d, i.val < j.val → j.val≤N → b j+l i≤b i)
    {x0 x : Fin d → ℝ} (hf : FixedTail t x0 x) :
    ∀ i : Fin d, t < i.val → oracle N b l M hl x0 x i=0 := by
  intro i hi
  by_cases hin : N < i.val
  · simp [oracle,coeff_outside hl x0 x i hin]
  · let j : Fin d := ⟨t,lt_of_le_of_lt ht hd⟩
    have hij : i.val≤N := le_of_not_gt hin
    have ha : score N b M x0 x i+l j≤score N b M x0 x j := by
      have hai := hf i hi.le
      have haj := hf j (by simp [j])
      have hj : j.val≤N := ht
      simp only [score,if_pos hij,if_pos hj,hai,haj,sub_self,mul_zero,add_zero]
      exact hgap j i hi hij
    have hz : coeff N b l M hl x0 x i=0 := project_lower_zero _ _ hl ha
    simp [oracle,hz]

theorem span_fixed_tail {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i)
    (hd : N < d)
    (hgap : ∀ i j : Fin d, i.val < j.val → j.val≤N → b j+l i≤b i)
    {x0 xN : Fin d → ℝ} (hspan : IsSubgradientSpanOutput (oracle N b l M hl x0) x0 N xN) :
    FixedTail N x0 xN := by
  obtain ⟨traj,h0,hN,hstep⟩ := hspan
  have ht : ∀ t : ℕ, ∀ ht : t < N+1, FixedTail t x0 (traj ⟨t,ht⟩) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hlt
      cases t with
      | zero =>
        intro i hi
        rw [h0]
      | succ t =>
        obtain ⟨cs,hc⟩ := hstep ⟨t,by omega⟩
        intro i hi
        rw [hc i]
        have hz : (∑ j : Fin (t+1), cs j*oracle N b l M hl x0 (traj ⟨j.val,by omega⟩) i)=0 := by
          apply sum_eq_zero
          intro j _
          have hj := ih j.val (by omega) (by omega)
          have hzj := oracle_zero_tail (M := M) hl hd (show j.val≤N by omega) hgap hj i (by omega)
          rw [hzj,mul_zero]
        rw [hz,add_zero]
  rw [← hN]
  exact ht N (by omega)

theorem unit_objective {d : ℕ} (i : Fin d) (a l : Fin d → ℝ) :
    objective a l (HLower.unit i)=a i-l i/2 := by
  unfold objective
  rw [sum_eq_single i]
  · simp [HLower.unit]
  · intro j _ hne
    simp [HLower.unit,hne]
  · simp

theorem tail_gap {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i) (hM : ∀ i,0 < M i)
    (hd : N < d) {x0 x : Fin d → ℝ} (ht : FixedTail N x0 x) :
    b ⟨N,hd⟩-l ⟨N,hd⟩/2 ≤
      funval N b l M hl x0 x-funval N b l M hl x0 (minimizer N b M x0) := by
  let i : Fin d := ⟨N,hd⟩
  have hb := val_lb (N := N) (b := b) (M := M) hl x0 x (HLower.unit_simplex i)
  rw [unit_objective] at hb
  have ha : score N b M x0 x i=b i := by
    have hf := ht i (by simp [i])
    simp [score,i,hf]
  rw [ha] at hb
  rw [val_min hl hM,sub_zero]
  exact hb

theorem parametric_lower {d N : ℕ} {b l M : Fin d → ℝ} {κ D q : ℝ}
    (hl : ∀ i,0 < l i) (hM : ∀ i,0 < M i) (hκ : 0<κ) (hd : N < d)
    (hscale : ∀ i δ,0<δ→M i^2*δ^q≤κ*(δ+l i))
    (hgap : ∀ i j : Fin d, i.val < j.val → j.val≤N → b j+l i≤b i)
    (x0 : Fin d → ℝ) (hdist : sqNorm (vecSub x0 (minimizer N b M x0))≤D*D) :
    ∃ inst : InexactlySmoothInstance d κ D q,
      inst.x₀=x0 ∧ ∀ xN : Fin d → ℝ, IsSubgradientSpanOutput inst.g x0 N xN →
        b ⟨N,hd⟩-l ⟨N,hd⟩/2 ≤ inst.f xN-inst.f inst.xStar := by
  refine ⟨instanceWith b l M κ D q hl hM hκ hscale x0 hdist,rfl,?_⟩
  intro xN hs
  exact tail_gap hl hM hd (span_fixed_tail hl hd hgap hs)

theorem distance_range {d N : ℕ} (b M : ℕ → ℝ) (x0 : Fin d → ℝ) (hd : N < d) :
    sqNorm (vecSub x0 (minimizer N (fun i => b i.val) (fun i => M i.val) x0)) =
      ∑ i ∈ range (N+1), (b i/M i)^2 := by
  unfold sqNorm vecDot vecSub
  have he : (∑ i : Fin d, (x0 i-minimizer N (fun j=>b j.val) (fun j=>M j.val) x0 i)*
      (x0 i-minimizer N (fun j=>b j.val) (fun j=>M j.val) x0 i)) =
      ∑ i : Fin d, if i.val≤N then (b i.val/M i.val)^2 else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val≤N
    · simp [minimizer,hi]; ring
    · simp [minimizer,hi]
  rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j≤N then (b j/M j)^2 else 0) d]
  have hsub : range (N+1) ⊆ range d := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub (fun i hi hout => by
    have h : ¬ i≤N := by simpa using hout
    simp [h])]
  apply sum_congr rfl
  intro i hi
  have h : i≤N := by simpa using hi
  simp [h]
end
end HVariable


open scoped BigOperators
open Finset
namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

def ex (q : ℝ) : ℝ := (1-q)/(q+1)

def prof (g s L c : ℝ) (i : ℕ) : ℝ := g*(L/(c+(i:ℝ)))^s

def reg (g s L c : ℝ) (i : ℕ) : ℝ := prof g s L c i-prof g s L c (i+1)

theorem ex_pos {q : ℝ} (hq0 : 0≤q) (hq1 : q < 1) : 0 < ex q := by
  unfold ex
  exact div_pos (by linarith) (by linarith)

theorem ex_le_one {q : ℝ} (hq0 : 0≤q) : ex q≤1 := by
  unfold ex
  exact (div_le_iff₀ (by linarith : 0 < q+1)).2 (by linarith)

theorem prof_pos {g s L c : ℝ} (hg : 0 < g) (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    0 < prof g s L c i := by
  unfold prof
  positivity

theorem prof_antitone {g s L c : ℝ} (hg : 0 < g) (hs : 0 < s) (hL : 0 < L) (hc : 0 < c) :
    Antitone (prof g s L c) := by
  intro i j hij
  unfold prof
  apply mul_le_mul_of_nonneg_left _ hg.le
  apply Real.rpow_le_rpow (by positivity) _ hs.le
  apply div_le_div_of_nonneg_left hL.le (by positivity)
  have hh : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
  linarith

theorem reg_pos {g s L c : ℝ} (hg : 0 < g) (hs : 0 < s) (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    0 < reg g s L c i := by
  unfold reg
  apply sub_pos.mpr
  unfold prof
  apply mul_lt_mul_of_pos_left _ hg
  apply Real.rpow_lt_rpow (by positivity) _ hs
  apply div_lt_div_of_pos_left hL (by positivity)
  push_cast
  linarith

/-- Concavity of t^s, obtained directly from weighted AM-GM. -/
theorem concave_tangent {s x : ℝ} (hs : 0 < s) (hs1 : s≤1) (hx : 0≤x) :
    x^s≤1+s*(x-1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hs.le (show 0≤1-s by linarith)
      hx (show 0≤(1:ℝ) by norm_num) (show s+(1-s)=1 by ring)
  rw [Real.one_rpow,mul_one] at h
  linarith

/-- Exact finite-difference bound, no asymptotic Taylor approximation. -/
theorem reg_lower {g s L c : ℝ} (hg : 0 < g) (hs : 0 < s) (hs1 : s≤1)
    (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    prof g s L c i*s/(c+(i:ℝ)+1) ≤ reg g s L c i := by
  let x : ℝ := c+(i:ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : 0 < x+1 := by positivity
  have ht := concave_tangent hs hs1 (div_nonneg hx.le hxp.le)
  have ht' : (x/(x+1))^s≤1-s/(x+1) := by
    have hh : 1+s*(x/(x+1)-1)=1-s/(x+1) := by field_simp; ring
    rwa [hh] at ht
  have hprof : prof g s L c (i+1)=prof g s L c i*(x/(x+1))^s := by
    unfold prof
    push_cast
    rw [← add_assoc c (i:ℝ) 1]
    change g*(L/(x+1))^s = g*(L/x)^s*(x/(x+1))^s
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  have hmul := mul_le_mul_of_nonneg_left ht' (prof_pos (s := s) hg hL hc i).le
  unfold reg
  rw [hprof]
  change prof g s L c i*s/(x+1)≤_
  rw [mul_div_assoc]
  nlinarith

def amp (κ q l : ℝ) : ℝ := Real.sqrt (κ*l^(1-q)/weight q)

theorem amp_pos {κ q l : ℝ} (hκ : 0<κ) (hq0 : 0≤q) (hq1 : q≤1) (hl : 0 < l) :
    0 < amp κ q l := by
  unfold amp
  exact Real.sqrt_pos.2 (div_pos (mul_pos hκ (Real.rpow_pos_of_pos hl _)) (weight_pos hq0 hq1))

theorem amp_sq {κ q l : ℝ} (hκ : 0<κ) (hq0 : 0≤q) (hq1 : q≤1) (hl : 0 < l) :
    (amp κ q l)^2=κ*l^(1-q)/weight q := by
  unfold amp
  exact Real.sq_sqrt (div_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hl.le _)) (weight_pos hq0 hq1).le)

theorem amp_budget {κ q l δ : ℝ} (hκ : 0<κ) (hq0 : 0≤q) (hq1 : q≤1)
    (hl : 0 < l) (hδ : 0<δ) :
    (amp κ q l)^2*δ^q≤κ*(δ+l) := by
  rw [amp_sq hκ hq0 hq1 hl]
  apply le_of_mul_le_mul_right ?_ (weight_pos hq0 hq1)
  calc
    _ = κ*(δ^q*l^(1-q)) := by field_simp [(weight_pos hq0 hq1).ne']
    _ ≤ κ*(weight q*(δ+l)) := mul_le_mul_of_nonneg_left (weighted_budget hq0 hq1 hl hδ) hκ.le
    _ = _ := by ring

theorem prof_power {q g L c : ℝ} (hq0 : 0≤q) (hq1 : q < 1)
    (hg : 0 < g) (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    (prof g (ex q) L c i)^(q+1)=g^(q+1)*(L/(c+(i:ℝ)))^(1-q) := by
  unfold prof
  rw [Real.mul_rpow hg.le (by positivity),← Real.rpow_mul (by positivity)]
  congr 2
  unfold ex
  have ha : q+1≠0 := by linarith
  field_simp

/-- Per-coordinate squared displacement for the optimized nonuniform profile. -/
theorem displacement_bound {q κ g L c : ℝ} (hq0 : 0≤q) (hq1 : q < 1)
    (hκ : 0<κ) (hg : 0 < g) (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    (prof g (ex q) L c i / amp κ q (reg g (ex q) L c i))^2 ≤
      weight q/κ * (g^(q+1)*(L*(1+1/c))^(1-q)/(ex q)^(1-q)) := by
  let s := ex q
  let b := prof g s L c i
  let l := reg g s L c i
  let x := c+(i:ℝ)
  let r := 1-q
  have hs : 0 < s := ex_pos hq0 hq1
  have hs1 : s≤1 := ex_le_one hq0
  have hb : 0 < b := prof_pos hg hL hc i
  have hl : 0 < l := reg_pos hg hs hL hc i
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : 0 < x+1 := by positivity
  have hr : 0 < r := by dsimp [r]; linarith
  have hW := weight_pos hq0 hq1.le
  have hM := amp_pos hκ hq0 hq1.le hl
  have hlow : b*s/(x+1)≤l := reg_lower hg hs hs1 hL hc i
  have hlpow : (b*s/(x+1))^r ≤ l^r :=
    Real.rpow_le_rpow (by positivity) hlow hr.le
  have hpowpos : 0 < (b*s/(x+1))^r := Real.rpow_pos_of_pos (by positivity) _
  have hbp : b^(q+1)=g^(q+1)*(L/x)^r := prof_power hq0 hq1 hg hL hc i
  have hbp2 : b^2 = b^(q+1)*b^r := by
    rw [← Real.rpow_add hb,show q+1+r=2 by dsimp [r]; ring]
    norm_num
  have hratio : (x+1)/x≤1+1/c := by
    have hcx : c≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hinv := one_div_le_one_div_of_le hc hcx
    have he : (x+1)/x=1+1/x := by field_simp
    rw [he]
    linarith
  change (b/amp κ q l)^2 ≤ weight q/κ*(g^(q+1)*(L*(1+1/c))^r/s^r)
  calc
    _ = weight q/κ*(b^2/l^r) := by
      rw [div_pow,amp_sq hκ hq0 hq1.le hl]
      change b^2/(κ*l^r/weight q)=_
      have hp : 0 < l^r := Real.rpow_pos_of_pos hl _
      field_simp
    _ ≤ weight q/κ*(b^2/(b*s/(x+1))^r) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hpowpos hlpow) (by positivity)
    _ = weight q/κ*(g^(q+1)*(L*((x+1)/x))^r/s^r) := by
      rw [hbp2,Real.div_rpow (by positivity) hxp.le, Real.mul_rpow hb.le hs.le,hbp]
      rw [Real.mul_rpow hL.le (by positivity),Real.div_rpow hxp.le hx.le,
        Real.div_rpow hL.le hx.le] <;> skip
      have hp1 : 0 < b^r := Real.rpow_pos_of_pos hb _
      have hp2 : 0 < s^r := Real.rpow_pos_of_pos hs _
      have hp3 : 0 < x^r := Real.rpow_pos_of_pos hx _
      have hp4 : 0 < (x+1)^r := Real.rpow_pos_of_pos hxp _
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hg.le _)
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hratio hL.le) hr.le

end
end HVariable


open scoped BigOperators
open Finset
namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

theorem lead_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < leadingCoeff q := by
  have hA : 0 < q+1 := by linarith
  unfold leadingCoeff
  apply div_pos (Real.rpow_pos_of_pos hA _)
  rcases hq0.eq_or_lt with rfl | hq
  · norm_num [Real.rpow_zero]
  · exact Real.rpow_pos_of_pos hq _

/-- The sharp constant arises from the profile's exponent, not a numerical fit. -/
theorem lead_power {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (leadingCoeff q)^(q+1) = (ex q)^(1-q)/weight q := by
  have hA : 0 < q+1 := by linarith
  have hr : 0 < 1-q := by linarith
  have hQ : 0 < q^q := by
    rcases hq0.eq_or_lt with rfl | hq
    · norm_num [Real.rpow_zero]
    · exact Real.rpow_pos_of_pos hq _
  unfold leadingCoeff ex weight
  rw [Real.div_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hq0 _) _
      ,← Real.rpow_mul hA.le,← Real.rpow_mul hq0]
  rw [show ((q-1)/(q+1))*(q+1)=q-1 by field_simp,
      show (q/(q+1))*(q+1)=q by field_simp]
  rw [Real.div_rpow hr.le hA.le,show q-1=-(1-q) by ring,Real.rpow_neg hA.le]
  have hRp := (Real.rpow_pos_of_pos hr (1-q)).ne'
  have hAp := (Real.rpow_pos_of_pos hA (1-q)).ne'
  field_simp

theorem rate_pos {κ D q : ℝ} (hκ : 0 < κ) (hD : 0 < D) (N : ℕ) :
    0 < minimaxRateScale κ D q N := by
  unfold minimaxRateScale
  positivity

theorem rate_power {κ D q : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hq0 : 0 ≤ q) (N : ℕ) :
    (minimaxRateScale κ D q N)^(q+1)=κ*D^2/(((N:ℝ)+1)^(2-q)) := by
  have ha : 0 < (N:ℝ)+1 := by positivity
  have hA : 0 < q+1 := by linarith
  unfold minimaxRateScale
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg ha.le _) _,
      Real.mul_rpow (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hD.le _),
      ← Real.rpow_mul hκ.le,← Real.rpow_mul hD.le,← Real.rpow_mul ha.le]
  rw [show (1/(q+1))*(q+1)=1 by field_simp,
      show (2/(q+1))*(q+1)=2 by field_simp,
      show ((2-q)/(q+1))*(q+1)=2-q by field_simp]
  norm_num

theorem profile_instance {d N : ℕ} {κ D q c g : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : 1 ≤ c) (hg : 0 < g) (hd : N < d)
    (ha : c^2 ≤ (N:ℝ)+1)
    (hbudget : weight q/κ*(g^(q+1)*((N:ℝ)+1)^(2-q)*(1+1/c)^2/(ex q)^(1-q)) ≤ D*D)
    (x0 : Fin d → ℝ) :
    ∃ inst : InexactlySmoothInstance d κ D q,
      inst.x₀=x0 ∧ ∀ xN : Fin d → ℝ, IsSubgradientSpanOutput inst.g x0 N xN →
        g ≤ inst.f xN-inst.f inst.xStar := by
  let a : ℝ := (N:ℝ)+1
  let s := ex q
  let r := 1-q
  let L := a+c
  let f := 1+1/c
  let b := prof g s L c
  let l := reg g s L c
  let M := fun i => amp κ q (l i)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hc0 : 0 < c := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hf : 1 ≤ f := by dsimp [f]; linarith [show 0 ≤ 1/c by positivity]
  have hf0 : 0 < f := by linarith
  have hs := ex_pos hq0 hq1
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hW := weight_pos hq0 hq1.le
  have hl i : 0 < l i := reg_pos hg hs hL hc0 i
  have hM i : 0 < M i := amp_pos hκ hq0 hq1.le (hl i)
  have hscale i δ (hδ : 0 < δ) : M i^2*δ^q ≤ κ*(δ+l i) :=
    amp_budget hκ hq0 hq1.le (hl i) hδ
  have hgap (i j : Fin d) (hij : i.val < j.val) (_ : j.val ≤ N) :
      b j.val+l i.val ≤ b i.val := by
    have hanti := prof_antitone hg hs hL hc0 (show i.val+1 ≤ j.val by omega)
    change b j.val ≤ b (i.val+1) at hanti
    change b j.val+(b i.val-b (i.val+1)) ≤ b i.val
    linarith
  have hLs : L ≤ a*f := by
    have hca : c ≤ a/c := (le_div_iff₀ hc0).2 (by change c*c ≤ a; nlinarith)
    change a+c ≤ a*(1+1/c)
    calc
      _  ≤  a+a/c := by linarith
      _ = _ := by ring
  have hterm i : (b i/M i)^2 ≤ weight q/κ*(g^(q+1)*(a*f^2)^r/s^r) := by
    refine (displacement_bound hq0 hq1 hκ hg hL hc0 i).trans ?_
    change weight q/κ*(g^(q+1)*(L*f)^r/s^r) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hg.le _)
    apply Real.rpow_le_rpow (by positivity) _ hr.le
    have hh := mul_le_mul_of_nonneg_right hLs hf0.le
    nlinarith
  have hdist : sqNorm (vecSub x0 (minimizer N (fun i=>b i.val) (fun i=>M i.val) x0)) ≤ D*D := by
    rw [distance_range b M x0 hd]
    have hsum : (∑ i∈range (N+1), (b i/M i)^2) ≤ 
        a*(weight q/κ*(g^(q+1)*(a*f^2)^r/s^r)) := by
      calc
        _  ≤  ∑ _∈range (N+1), weight q/κ*(g^(q+1)*(a*f^2)^r/s^r) :=
          sum_le_sum fun i _ => hterm i
        _ = _ := by simp [a]
    refine hsum.trans ?_
    have hfac : (f^2)^r ≤ f^2 := by
      have hh : (1:ℝ) ≤ f^2 := by nlinarith
      simpa using Real.rpow_le_rpow_of_exponent_le hh hr1
    rw [Real.mul_rpow ha0.le (sq_nonneg f)]
    have har : a*a^r=a^(2-q) := by
      calc
        a*a^r = a^(1:ℝ)*a^r := by rw [Real.rpow_one]
        _ = a^(1+r) := (Real.rpow_add ha0 1 r).symm
        _ = a^(2-q) := by congr 1; dsimp [r]; ring
    have heq : a*(weight q/κ*(g^(q+1)*(a^r*(f^2)^r)/s^r)) =
        weight q/κ*(g^(q+1)*a^(2-q)*(f^2)^r/s^r) := by rw [← har]; ring
    rw [heq]
    refine le_trans ?_ hbudget
    change _ ≤ weight q/κ*(g^(q+1)*a^(2-q)*f^2/s^r)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    exact mul_le_mul_of_nonneg_left hfac (by positivity)
  obtain ⟨inst,hx,hi⟩ := parametric_lower (b := fun i : Fin d => b i.val)
    (l := fun i : Fin d => l i.val) (M := fun i : Fin d => M i.val)
    (fun i => hl i.val) (fun i => hM i.val) hκ hd
    (fun i δ hδ => hscale i.val δ hδ) hgap x0 hdist
  have hlast : b (N+1)=g := by
    unfold b prof
    push_cast
    have hden : c+((N:ℝ)+1)=L := by dsimp [L,a]; ring
    rw [hden,div_self hL.ne',Real.one_rpow,mul_one]
  have hgaplast : g ≤ b N-l N/2 := by
    have hb := (hl N).le
    change 0 ≤ b N-b (N+1) at hb
    change g ≤ b N-(b N-b (N+1))/2
    linarith
  refine ⟨inst,hx,fun xN h => hgaplast.trans (hi xN h)⟩

theorem almost_sharp {κ D q : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N d : ℕ, N₀ ≤ N → N+2 ≤ d → ∀ x0 : Fin d → ℝ,
      ∃ inst : InexactlySmoothInstance d κ D q,
        inst.x₀=x0 ∧ ∀ xN : Fin d → ℝ, IsSubgradientSpanOutput inst.g x0 N xN →
          (leadingCoeff q-ε)*minimaxRateScale κ D q N ≤ inst.f xN-inst.f inst.xStar := by
  let Lc := leadingCoeff q
  have hLc : 0 < Lc := lead_pos hq0 hq1.le
  let c := 1+3*Lc/ε
  have hc : 1 ≤ c := by dsimp [c]; linarith [show 0 ≤ 3*Lc/ε by positivity]
  have hc0 : 0 < c := by linarith
  let f := (1+1/c)^2
  have hf : 1 ≤ f := by
    have hh : 0 ≤ 1/c := by positivity
    dsimp [f]
    nlinarith
  have hf0 : 0 < f := by linarith
  have hcInv : 1/c ≤ 1 := by
    apply (div_le_iff₀ hc0).2
    simpa using hc
  have hfac : f-1 ≤ 3/c := by
    have hh : 0 ≤ 1/c := by positivity
    have hmul := mul_nonneg hh (sub_nonneg.mpr hcInv)
    dsimp [f]
    rw [show (3:ℝ)/c=3*(1/c) by ring]
    nlinarith
  have hdiv : 3*Lc/c ≤ ε := by
    apply (div_le_iff₀ hc0).2
    dsimp [c]
    have hh : ε*(3*Lc/ε)=3*Lc := by field_simp
    linarith
  have hcloseness : Lc-ε ≤ Lc/f := by
    apply (le_div_iff₀ hf0).2
    have hh := mul_le_mul_of_nonneg_left hfac hLc.le
    have h3 : Lc*(3/c) ≤ ε := by
      rw [← mul_div_assoc]
      simpa [mul_comm] using hdiv
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hf)]
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (c^2)
  refine ⟨N₀,?_⟩
  intro N d hN hd x0
  let a : ℝ := (N:ℝ)+1
  let g := Lc*minimaxRateScale κ D q N/f
  have ha : c^2 ≤ a := by
    have h : (N₀:ℝ) ≤ N := by exact_mod_cast hN
    dsimp [a]
    linarith
  have hg : 0 < g := div_pos (mul_pos hLc (rate_pos hκ hD N)) hf0
  have hA : 0 < q+1 := by linarith
  have hW := weight_pos hq0 hq1.le
  have hs := ex_pos hq0 hq1
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hpow : g^(q+1)=(ex q)^(1-q)/weight q*(κ*D^2/a^(2-q))/f^(q+1) := by
    unfold g
    rw [Real.div_rpow (mul_nonneg hLc.le (rate_pos hκ hD N).le) hf0.le,
      Real.mul_rpow hLc.le (rate_pos hκ hD N).le]
    change (leadingCoeff q)^(q+1)*(minimaxRateScale κ D q N)^(q+1)/f^(q+1)=_
    rw [lead_power hq0 hq1,rate_power hκ hD hq0]
  have hbudget : weight q/κ*(g^(q+1)*a^(2-q)*f/(ex q)^(1-q)) ≤ D*D := by
    rw [hpow]
    have hEq : weight q/κ*((ex q)^(1-q)/weight q*(κ*D^2/a^(2-q))/f^(q+1)*
        a^(2-q)*f/(ex q)^(1-q)) = D^2*(f/f^(q+1)) := by
      have h1 := (Real.rpow_pos_of_pos hs (1-q)).ne'
      have h2 := (Real.rpow_pos_of_pos ha0 (2-q)).ne'
      have h3 := (Real.rpow_pos_of_pos hf0 (q+1)).ne'
      field_simp
    rw [hEq]
    have hden : f ≤ f^(q+1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hf (show (1:ℝ) ≤ q+1 by linarith)
    have hratio : f/f^(q+1) ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hf0 _)).2 hden
    nlinarith [mul_le_mul_of_nonneg_left hratio (sq_nonneg D)]
  obtain ⟨inst,hx,hi⟩ := profile_instance hκ hD hq0 hq1 hc hg (show N < d by omega) ha hbudget x0
  refine ⟨inst,hx,fun x hx => ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hcloseness (rate_pos (q := q) hκ hD N).le
  have hh : (Lc-ε)*minimaxRateScale κ D q N ≤ g := by
    unfold g
    rwa [show Lc/f*minimaxRateScale κ D q N = Lc*minimaxRateScale κ D q N/f by ring] at hmul
  exact hh.trans (hi x hx)
end
end HVariable

/-- Exact original catalogue proposition, including q=0 and q=1. -/
theorem BR.solution : DriveCurated.Batch235.DB995.InexactlySmoothLeadingCoeffConjecture := by
  intro κ D q hκ hD hq0 hq1
  rcases hq1.eq_or_lt with rfl | hq
  · exact HLower.exact_q_one κ D hκ hD
  · exact HVariable.almost_sharp hκ hD hq0 hq


open scoped BigOperators
open Finset
namespace HLower
noncomputable section
open DriveCurated.Batch235.DB995

/-- A global quadratic upper model makes its subgradient unique. -/
theorem unique_of_quadratic_model {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x g z : Fin d → ℝ) (a : ℝ) (ha : 0 < a)
    (hupper : ∀ y, f y ≤ f x+vecDot g (vecSub y x)+a/2*sqNorm (vecSub y x))
    (hsub : ∀ y, f x+vecDot z (vecSub y x) ≤ f y) : z=g := by
  funext i
  let t := (z i-g i)/a
  let y : Fin d → ℝ := fun j => if j=i then x j+t else x j
  have hdot (v : Fin d → ℝ) : vecDot v (vecSub y x)=v i*t := by
    unfold vecDot vecSub
    rw [sum_eq_single i]
    · simp [y]
    · intro j _ hj; simp [y,hj]
    · simp
  have hn : sqNorm (vecSub y x)=t^2 := by
    unfold sqNorm vecDot vecSub
    rw [sum_eq_single i]
    · simp [y,pow_two]
    · intro j _ hj; simp [y,hj]
    · simp
  have hu := hupper y
  have hl := hsub y
  rw [hdot,hn] at hu
  rw [hdot] at hl
  have hlin : (z i-g i)*t≤a/2*t^2 := by linarith
  have ht : a*t=z i-g i := by dsimp [t]; field_simp
  rw [← ht] at hlin
  by_contra! hh
  have htn : t≠0 := by
    unfold t
    exact div_ne_zero (sub_ne_zero.mpr hh) ha.ne'
  nlinarith [mul_pos ha (sq_pos_of_ne_zero htn)]

theorem const_quadratic_upper {d N : ℕ} {b l M : ℝ} (hl : 0 < l)
    (x0 x y : Fin d → ℝ) :
    let a := 1+M^2/l
    funval N b l M hl x0 y ≤ funval N b l M hl x0 x+
      vecDot (oracle N b l M hl x0 x) (vecSub y x)+a/2*sqNorm (vecSub y x) := by
  dsimp only
  let a := 1+M^2/l
  have ha : 0 < a := by dsimp [a]; positivity
  have hb := bregman_bound (N := N) (b := b) (M := M) hl x0 x y
  dsimp only at hb
  let w := vecSub (coeff N b l M hl x0 y) (coeff N b l M hl x0 x)
  have hy := young_dot ha (M := M) w (vecSub y x)
  have hc : M^2/a≤l := by
    apply (div_le_iff₀ ha).2
    unfold a
    rw [mul_add,mul_one,show l*(M^2/l)=M^2 by field_simp]
    linarith
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (show (M^2/a-l)/2≤0 by linarith) (norm_nonneg w)
  change _ ≤ _+_+a/2*_
  change _ ≤ M*vecDot w (vecSub y x)-l/2*sqNorm w at hb
  linarith

theorem const_unique_oracle {d N : ℕ} {b l M : ℝ} (hl : 0 < l) (x0 x z : Fin d → ℝ)
    (hz : ∀ y, funval N b l M hl x0 x+vecDot z (vecSub y x)≤funval N b l M hl x0 y) :
    z=oracle N b l M hl x0 x :=
  unique_of_quadratic_model _ _ _ _ (1+M^2/l) (by positivity)
    (const_quadratic_upper hl x0 x) hz
end
end HLower

namespace HVariable
noncomputable section
open DriveCurated.Batch235.DB995 HLower

theorem var_quadratic_upper {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i)
    (x0 x y : Fin d → ℝ) :
    let a := 1+∑ i, M i^2/l i
    funval N b l M hl x0 y ≤ funval N b l M hl x0 x+
      vecDot (oracle N b l M hl x0 x) (vecSub y x)+a/2*sqNorm (vecSub y x) := by
  dsimp only
  let a := 1+∑ i, M i^2/l i
  have haa : 0≤∑ i,M i^2/l i := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have ha : 0 < a := by dsimp [a]; linarith
  have hb := bregman_bound (N := N) (b := b) (M := M) hl x0 x y
  dsimp only at hb
  have hs (i : Fin d) : M i^2/a≤0+l i := by
    apply (div_le_iff₀ ha).2
    have hh : M i^2/l i≤a := by
      have hs := single_le_sum (f := fun j => M j^2/l j)
        (fun j _ => div_nonneg (sq_nonneg _) (hl j).le) (mem_univ i)
      dsimp [a]
      linarith
    have hh' := (div_le_iff₀ (hl i)).1 hh
    nlinarith
  have hY := weighted_young l M (coeff N b l M hl x0 x) (coeff N b l M hl x0 y)
    (vecSub y x) a 0 ha le_rfl hs (coeff_simplex hl x0 x) (coeff_simplex hl x0 y)
  have hY' : _≤a/2*sqNorm (vecSub y x)+0 := hY
  change _ ≤ _+_+a/2*_
  linarith [hb.trans hY']

theorem var_unique_oracle {d N : ℕ} {b l M : Fin d → ℝ} (hl : ∀ i,0 < l i)
    (x0 x z : Fin d → ℝ)
    (hz : ∀ y, funval N b l M hl x0 x+vecDot z (vecSub y x)≤funval N b l M hl x0 y) :
    z=oracle N b l M hl x0 x := by
  have hh : 0≤∑ i,M i^2/l i := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  exact unique_of_quadratic_model _ _ _ _ _ (by linarith) (var_quadratic_upper hl x0 x) hz
end
end HVariable
