import Boundless.Problems.Curated.PlanarWeakEpsilonNets
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace PlanarWeakEpsilonNetsLower

open Finset
open Boundless.Problems.Curated.PlanarWeakEpsilonNets

private noncomputable def xVal (i : ℕ) : ℝ :=
  (4 : ℝ) ^ i

private noncomputable def yVal (m j : ℕ) : ℝ :=
  (4 * xVal m) ^ j

private noncomputable def gridPt (m : ℕ) (p : Fin m × Fin m) : Plane :=
  WithLp.toLp 2 ![xVal p.1.val, yVal m p.2.val]

private lemma xVal_pos (i : ℕ) : 0 < xVal i := by
  unfold xVal
  positivity

private lemma xVal_ge_one (i : ℕ) : (1 : ℝ) ≤ xVal i := by
  unfold xVal
  exact one_le_pow₀ (by norm_num)

private lemma xVal_strictMono : StrictMono xVal := by
  intro a b hab
  unfold xVal
  exact pow_lt_pow_right₀ (by norm_num) hab

private lemma xVal_mono {a b : ℕ} (h : a ≤ b) : xVal a ≤ xVal b :=
  xVal_strictMono.monotone h

private lemma xVal_succ (i : ℕ) : xVal (i + 1) = 4 * xVal i := by
  unfold xVal
  rw [pow_succ']

private lemma yVal_pos (m j : ℕ) : 0 < yVal m j := by
  unfold yVal
  have hx : 0 < xVal m := xVal_pos m
  positivity

private lemma yVal_ge_one (m j : ℕ) : (1 : ℝ) ≤ yVal m j := by
  unfold yVal
  have hx : 1 ≤ xVal m := xVal_ge_one m
  exact one_le_pow₀ (by linarith)

private lemma yVal_strictMono (m : ℕ) : StrictMono (yVal m) := by
  intro a b hab
  unfold yVal
  have hx : 1 ≤ xVal m := xVal_ge_one m
  exact pow_lt_pow_right₀ (by linarith) hab

private lemma yVal_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : yVal m a ≤ yVal m b :=
  (yVal_strictMono m).monotone h

private lemma yVal_succ (m j : ℕ) : yVal m (j + 1) = 4 * xVal m * yVal m j := by
  unfold yVal
  rw [pow_succ']

private lemma gridPt_zero (m : ℕ) (p : Fin m × Fin m) : gridPt m p 0 = xVal p.1.val :=
  rfl

private lemma gridPt_one (m : ℕ) (p : Fin m × Fin m) : gridPt m p 1 = yVal m p.2.val :=
  rfl

private lemma gridPt_injective (m : ℕ) : Function.Injective (gridPt m) := by
  intro p q h
  have h0 : xVal p.1.val = xVal q.1.val := by
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simpa [gridPt] using this
  have h1 : yVal m p.2.val = yVal m q.2.val := by
    have := congr_fun (congr_arg WithLp.ofLp h) 1
    simpa [gridPt] using this
  ext
  · exact xVal_strictMono.injective h0
  · exact (yVal_strictMono m).injective h1

private noncomputable def gridSet (m : ℕ) : Finset Plane :=
  Finset.univ.image (gridPt m)

private lemma gridSet_card (m : ℕ) : (gridSet m).card = m * m := by
  unfold gridSet
  rw [Finset.card_image_of_injective _ (gridPt_injective m), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]

private noncomputable def idxX (m : ℕ) (q : Plane) : ℕ := by
  classical
  exact ((Finset.range m).filter (fun i => xVal i ≤ q 0)).sup id

private noncomputable def idxY (m : ℕ) (q : Plane) : ℕ := by
  classical
  exact
    if h : ∃ j ∈ Finset.range m, q 1 ≤ yVal m j then
      ((Finset.range m).filter (fun j => q 1 ≤ yVal m j)).min'
        (by
          rcases h with ⟨j, hj, hle⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hle⟩⟩)
    else 0

private lemma idxX_spec {m : ℕ} (hm : 0 < m) {q : Plane} (hq : 1 ≤ q 0) :
    idxX m q < m ∧ xVal (idxX m q) ≤ q 0 ∧ ∀ a < m, xVal a ≤ q 0 → a ≤ idxX m q := by
  classical
  set F := (Finset.range m).filter (fun i => xVal i ≤ q 0)
  have h0F : 0 ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ?_⟩
    simpa [xVal] using hq
  have hne : F.Nonempty := ⟨0, h0F⟩
  have hmem : F.sup id ∈ F := by
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup F hne id
    rw [heq]
    exact ha
  have hmem' := Finset.mem_filter.mp hmem
  refine ⟨Finset.mem_range.mp hmem'.1, hmem'.2, ?_⟩
  intro a ham haq
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ham, haq⟩
  exact Finset.le_sup (f := id) haF

private lemma idxY_spec {m : ℕ} {q : Plane} {b : ℕ} (hb : b < m) (hqb : q 1 ≤ yVal m b) :
    idxY m q < m ∧ q 1 ≤ yVal m (idxY m q) ∧ idxY m q ≤ b := by
  classical
  have hex : ∃ j ∈ Finset.range m, q 1 ≤ yVal m j := ⟨b, Finset.mem_range.mpr hb, hqb⟩
  set F := (Finset.range m).filter (fun j => q 1 ≤ yVal m j)
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hqb⟩
  have hdef : idxY m q = F.min' ⟨b, hbF⟩ := by
    unfold idxY
    split_ifs with h
    · rfl
    · exact (h hex).elim
  rw [hdef]
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem F ⟨b, hbF⟩)
  exact ⟨Finset.mem_range.mp hmin_mem.1, hmin_mem.2, Finset.min'_le F b hbF⟩

private lemma mem_convexHull_grid_coords {m : ℕ} (S : Finset (Fin m × Fin m)) {q : Plane}
    (hq : q ∈ convexHull ℝ ((S.image (gridPt m) : Finset Plane) : Set Plane)) :
    ∃ w : Fin m × Fin m → ℝ,
      (∀ p ∈ S, 0 ≤ w p) ∧
      (∑ p ∈ S, w p = 1) ∧
      (q 0 = ∑ p ∈ S, w p * xVal p.1.val) ∧
      (q 1 = ∑ p ∈ S, w p * yVal m p.2.val) := by
  classical
  rw [Finset.convexHull_eq] at hq
  rcases hq with ⟨w₀, hw₀, hsum₀, hcom⟩
  refine ⟨fun p => w₀ (gridPt m p), ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hw₀ (gridPt m p) (Finset.mem_image_of_mem _ hp)
  · rw [← Finset.sum_image (f := w₀) (g := gridPt m) (fun x _ y _ h => gridPt_injective m h)]
    exact hsum₀
  · have h0 := congr_fun (congr_arg WithLp.ofLp hcom) 0
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum₀] at h0
    simp only [Finset.sum_image (fun x _ y _ h => gridPt_injective m h)] at h0
    have hsum_eval :
        (WithLp.ofLp (∑ p ∈ S, w₀ (gridPt m p) • gridPt m p)) 0 =
        ∑ p ∈ S, w₀ (gridPt m p) * xVal p.1.val := by
      have hlin :
          (∑ p ∈ S, w₀ (gridPt m p) • gridPt m p) 0 =
          ∑ p ∈ S, (w₀ (gridPt m p) • gridPt m p) 0 := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has _ =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          simp
      simp [gridPt, smul_eq_mul]
    exact h0.symm.trans hsum_eval
  · have h1 := congr_fun (congr_arg WithLp.ofLp hcom) 1
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum₀] at h1
    simp only [Finset.sum_image (fun x _ y _ h => gridPt_injective m h)] at h1
    have hsum_eval :
        (WithLp.ofLp (∑ p ∈ S, w₀ (gridPt m p) • gridPt m p)) 1 =
        ∑ p ∈ S, w₀ (gridPt m p) * yVal m p.2.val := by
      have hlin :
          (∑ p ∈ S, w₀ (gridPt m p) • gridPt m p) 1 =
          ∑ p ∈ S, (w₀ (gridPt m p) • gridPt m p) 1 := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has _ =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          simp
      simp [gridPt, smul_eq_mul]
    exact h1.symm.trans hsum_eval

private lemma convexHull_grid_stair_witness {m : ℕ} (hm : 0 < m) (S : Finset (Fin m × Fin m))
    {a b : ℕ} (ha : a < m) (hb : b < m)
    (hS : ∀ p ∈ S, a ≤ p.1.val ∧ p.2.val ≤ b)
    {q : Plane}
    (hq : q ∈ convexHull ℝ ((S.image (gridPt m) : Finset Plane) : Set Plane)) :
    a ≤ idxX m q ∧ idxY m q ≤ b ∧ ∃ p ∈ S, idxX m q ≤ p.1.val ∧ p.2.val ≤ idxY m q := by
  classical
  rcases mem_convexHull_grid_coords S hq with ⟨w, hw, hsum, hq0, hq1⟩
  have hxa : xVal a ≤ q 0 := by
    rw [hq0]
    calc
      xVal a = ∑ p ∈ S, w p * xVal a := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ p ∈ S, w p * xVal p.1.val := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left (xVal_mono (hS p hp).1) (hw p hp)
  have hq0_ge1 : 1 ≤ q 0 := le_trans (xVal_ge_one a) hxa
  have hq1_ge1 : 1 ≤ q 1 := by
    rw [hq1]
    calc
      (1 : ℝ) = ∑ p ∈ S, w p * 1 := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ p ∈ S, w p * yVal m p.2.val := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left (yVal_ge_one m p.2.val) (hw p hp)
  have hyb : q 1 ≤ yVal m b := by
    rw [hq1]
    calc
      ∑ p ∈ S, w p * yVal m p.2.val ≤ ∑ p ∈ S, w p * yVal m b := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_left (yVal_mono m (hS p hp).2) (hw p hp)
      _ = yVal m b := by rw [← Finset.sum_mul, hsum, one_mul]
  obtain ⟨_, hi0_le, hi0_max⟩ := idxX_spec hm hq0_ge1
  obtain ⟨_, hj1_ge, hj1_le_b⟩ := idxY_spec hb hyb
  refine ⟨hi0_max a ha hxa, hj1_le_b, ?_⟩
  by_contra hnone
  push Not at hnone
  set Slo := S.filter (fun p => p.2.val ≤ idxY m q)
  set Shi := S.filter (fun p => idxY m q < p.2.val)
  have hpart : ∀ f : Fin m × Fin m → ℝ, ∑ p ∈ S, f p = ∑ p ∈ Slo, f p + ∑ p ∈ Shi, f p := by
    intro f
    have hdisj : Disjoint Slo Shi := by
      refine Finset.disjoint_filter.mpr fun p _ h1 h2 => Nat.not_lt.mpr h1 h2
    have hunion : Slo ∪ Shi = S := by
      ext p
      simp only [Slo, Shi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        rcases le_or_gt p.2.val (idxY m q) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hxm_pos : 0 < xVal m := xVal_pos m
  have hq1_pos : 0 < q 1 := by linarith
  have hShi_mass : ∑ p ∈ Shi, w p ≤ 1 / (4 * xVal m) := by
    have h1 :
        (∑ p ∈ Shi, w p) * (4 * xVal m * q 1) ≤ ∑ p ∈ Shi, w p * yVal m p.2.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hy1 : 4 * xVal m * q 1 ≤ 4 * xVal m * yVal m (idxY m q) :=
        mul_le_mul_of_nonneg_left hj1_ge (by positivity)
      have hy2 : 4 * xVal m * yVal m (idxY m q) ≤ yVal m p.2.val := by
        rw [← yVal_succ]
        exact yVal_mono m hp'.2
      exact mul_le_mul_of_nonneg_left (le_trans hy1 hy2) (hw p hp'.1)
    have h2 : ∑ p ∈ Shi, w p * yVal m p.2.val ≤ q 1 := by
      rw [hq1, hpart]
      have hlo_nn : 0 ≤ ∑ p ∈ Slo, w p * yVal m p.2.val := by
        refine Finset.sum_nonneg fun p hp => ?_
        exact mul_nonneg (hw p (Finset.mem_filter.mp hp).1) (le_of_lt (yVal_pos m p.2.val))
      linarith
    have h3 : (∑ p ∈ Shi, w p) * (4 * xVal m * q 1) ≤ q 1 := le_trans h1 h2
    have h4 : (∑ p ∈ Shi, w p) * (4 * xVal m) ≤ 1 := by
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    exact h4
  rcases Nat.eq_zero_or_pos (idxX m q) with hi0_zero | hi0_pos
  · have hSlo_empty : Slo = ∅ := by
      ext p
      simp only [Slo, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp hple
      have := hnone p hp (by omega)
      omega
    have h1 : (1 : ℝ) = ∑ p ∈ Shi, w p := by
      rw [← hsum, hpart, hSlo_empty, Finset.sum_empty, zero_add]
    have hxm_ge1 : (1 : ℝ) ≤ xVal m := xVal_ge_one m
    have hlt : 1 / (4 * xVal m) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  · have hSlo_mass : ∑ p ∈ Slo, w p ≤ 1 := by
      rw [← hsum, hpart]
      have hhi_nn : 0 ≤ ∑ p ∈ Shi, w p :=
        Finset.sum_nonneg fun p hp => hw p (Finset.mem_filter.mp hp).1
      linarith
    have hSlo_x : ∑ p ∈ Slo, w p * xVal p.1.val ≤ xVal (idxX m q) / 4 := by
      have hstep :
          ∑ p ∈ Slo, w p * xVal p.1.val ≤ ∑ p ∈ Slo, w p * xVal (idxX m q - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_filter.mp hp
        have hlt : p.1.val < idxX m q := by
          by_contra hge
          push Not at hge
          have := hnone p hp'.1 hge
          omega
        exact mul_le_mul_of_nonneg_left (xVal_mono (by omega)) (hw p hp'.1)
      have hsucc : xVal (idxX m q) = 4 * xVal (idxX m q - 1) := by
        have := xVal_succ (idxX m q - 1)
        rwa [Nat.sub_add_cancel hi0_pos] at this
      calc
        ∑ p ∈ Slo, w p * xVal p.1.val ≤ (∑ p ∈ Slo, w p) * xVal (idxX m q - 1) := by
          rw [Finset.sum_mul]
          exact hstep
        _ ≤ 1 * xVal (idxX m q - 1) :=
          mul_le_mul_of_nonneg_right hSlo_mass (le_of_lt (xVal_pos _))
        _ = xVal (idxX m q) / 4 := by linarith
    have hShi_x : ∑ p ∈ Shi, w p * xVal p.1.val ≤ 1 / 4 := by
      calc
        ∑ p ∈ Shi, w p * xVal p.1.val ≤ ∑ p ∈ Shi, w p * xVal m := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact mul_le_mul_of_nonneg_left (xVal_mono (le_of_lt p.1.isLt))
            (hw p (Finset.mem_filter.mp hp).1)
        _ = (∑ p ∈ Shi, w p) * xVal m := by rw [Finset.sum_mul]
        _ ≤ (1 / (4 * xVal m)) * xVal m :=
          mul_le_mul_of_nonneg_right hShi_mass (le_of_lt hxm_pos)
        _ = 1 / 4 := by field_simp
    have hxi0_ge4 : (4 : ℝ) ≤ xVal (idxX m q) := by
      have h1 : xVal 1 ≤ xVal (idxX m q) := xVal_mono hi0_pos
      simpa [xVal] using h1
    have hq0_lt : q 0 < xVal (idxX m q) := by
      rw [hq0, hpart]
      linarith
    linarith

private def boxWidth (t s : ℕ) : ℕ :=
  2 ^ (t + 1 - s)

private def boxHeight (s : ℕ) : ℕ :=
  2 ^ (s + 1)

private def inBox (t a b s : ℕ) (i j : ℕ) : Prop :=
  a ≤ i ∧ i < a + boxWidth t s ∧ b + 1 - boxHeight s ≤ j ∧ j ≤ b

private instance (t a b s i j : ℕ) : Decidable (inBox t a b s i j) := by
  unfold inBox
  infer_instance

private def boxFinset (t a b s : ℕ) : Finset (Fin (2 ^ (t + 2)) × Fin (2 ^ (t + 2))) :=
  Finset.univ.filter (fun p => inBox t a b s p.1.val p.2.val)

private def quarterFinset (t a b s : ℕ) : Finset (Fin (2 ^ (t + 2)) × Fin (2 ^ (t + 2))) :=
  Finset.univ.filter (fun p =>
    a + boxWidth t s / 2 ≤ p.1.val ∧ p.1.val < a + boxWidth t s ∧
    b + 1 - boxHeight s ≤ p.2.val ∧ p.2.val < b + 1 - boxHeight s / 2)

private lemma quarter_subset_box (t a b s : ℕ) :
    quarterFinset t a b s ⊆ boxFinset t a b s := by
  intro p hp
  have hh : 2 ≤ boxHeight s := by
    unfold boxHeight
    rw [pow_succ']
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  rw [quarterFinset, Finset.mem_filter] at hp
  rw [boxFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ p, ?_⟩
  unfold inBox
  omega

private lemma quarter_disjoint {t a b s₁ s₂ : ℕ} (hs₂ : s₂ < t) (hlt : s₁ < s₂) :
    Disjoint (quarterFinset t a b s₁) (quarterFinset t a b s₂) := by
  refine Finset.disjoint_filter.mpr fun p _ h1 h2 => ?_
  have hw : boxWidth t s₂ ≤ boxWidth t s₁ / 2 := by
    unfold boxWidth
    have hpow : 2 ^ (t + 1 - s₂) * 2 ≤ 2 ^ (t + 1 - s₁) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

private lemma quarter_card {t a b s : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (ha : a < 2 ^ (t + 1)) (hb1 : 2 ^ (t + 1) ≤ b) (hb2 : b < 2 ^ (t + 2)) :
    (quarterFinset t a b s).card = 2 ^ t := by
  set m := 2 ^ (t + 2)
  have hw_eq : boxWidth t s = 2 * 2 ^ (t - s) := by
    unfold boxWidth
    have hsub : t + 1 - s = (t - s) + 1 := by omega
    rw [hsub, pow_succ']
  have hh_eq : boxHeight s = 2 * 2 ^ s := by
    unfold boxHeight
    rw [pow_succ']
  have hw_half : boxWidth t s / 2 = 2 ^ (t - s) := by omega
  have hh_half : boxHeight s / 2 = 2 ^ s := by omega
  have hw_le : boxWidth t s ≤ 2 ^ t := by
    unfold boxWidth
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hh_le : boxHeight s ≤ 2 ^ t := by
    unfold boxHeight
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2t : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
  have h2t2 : 2 ^ (t + 2) = 4 * 2 ^ t := by
    have : t + 2 = (t + 1) + 1 := rfl
    rw [this, pow_succ', h2t]
    ring
  let I := Finset.Ico (a + boxWidth t s / 2) (a + boxWidth t s)
  let J := Finset.Ico (b + 1 - boxHeight s) (b + 1 - boxHeight s / 2)
  have hcardIJ : (I ×ˢ J).card = 2 ^ t := by
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]
    have hI : a + boxWidth t s - (a + boxWidth t s / 2) = 2 ^ (t - s) := by omega
    have hJ : b + 1 - boxHeight s / 2 - (b + 1 - boxHeight s) = 2 ^ s := by omega
    rw [hI, hJ, ← pow_add, Nat.sub_add_cancel (le_of_lt hst)]
  rw [← hcardIJ]
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [quarterFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hp.1, hp.2.1⟩,
      Finset.mem_Ico.mpr ⟨hp.2.2.1, hp.2.2.2⟩⟩
  · intro p _ q _ h
    ext
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_Ico.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_Ico.mp hy with ⟨hy1, hy2⟩
    have hx_lt : xy.1 < m := by omega
    have hy_lt : xy.2 < m := by omega
    refine ⟨(⟨xy.1, hx_lt⟩, ⟨xy.2, hy_lt⟩), ?_, rfl⟩
    simp only [quarterFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx1, hx2, hy1, hy2⟩

private lemma anchors_hit_card_le (t s i j : ℕ) (hst : s < t) :
    ((Finset.range (2 ^ (t + 1)) ×ˢ Finset.Ico (2 ^ (t + 1)) (2 ^ (t + 2))).filter
      (fun ab => inBox t ab.1 ab.2 s i j)).card ≤ 2 ^ (t + 2) := by
  let A := Finset.Ico (i + 1 - boxWidth t s) (i + 1)
  let B := Finset.Ico j (j + boxHeight s)
  have hsub :
      (Finset.range (2 ^ (t + 1)) ×ˢ Finset.Ico (2 ^ (t + 1)) (2 ^ (t + 2))).filter
        (fun ab => inBox t ab.1 ab.2 s i j) ⊆ A ×ˢ B := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨_, hbox⟩
    rcases hbox with ⟨h1, h2, h3, h4⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  calc
    ((Finset.range (2 ^ (t + 1)) ×ˢ Finset.Ico (2 ^ (t + 1)) (2 ^ (t + 2))).filter
      (fun ab => inBox t ab.1 ab.2 s i j)).card ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ boxWidth t s * boxHeight s := by
      rw [Nat.card_Ico, Nat.card_Ico]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = 2 ^ (t + 2) := by
      unfold boxWidth boxHeight
      rw [← pow_add]
      congr 1
      omega

private lemma exists_good_anchor (t : ℕ) (ht : 2 ≤ t) (X : Finset Plane)
    (hX : X.card ≤ 2 ^ (t - 1)) :
    let m := 2 ^ (t + 2)
    ∃ a b : ℕ, a < 2 ^ (t + 1) ∧ 2 ^ (t + 1) ≤ b ∧ b < m ∧
      let goodS := (Finset.Ico 1 t).filter (fun s =>
        ∀ q ∈ X, ¬ inBox t a b s (idxX m q) (idxY m q))
      t - 1 ≤ 2 * goodS.card := by
  classical
  set m := 2 ^ (t + 2)
  set Anch := Finset.range (2 ^ (t + 1)) ×ˢ Finset.Ico (2 ^ (t + 1)) (2 ^ (t + 2))
  have hAnch_card : Anch.card = 2 ^ (2 * t + 2) := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
    have hsub : 2 ^ (t + 2) - 2 ^ (t + 1) = 2 ^ (t + 1) := by
      have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
      omega
    rw [hsub, ← pow_add]
    congr 1
    omega
  have hper_s : ∀ s ∈ Finset.Ico 1 t,
      2 ^ (2 * t + 1) ≤
        (Anch.filter (fun ab => ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card := by
    intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨hs1, hst⟩
    set bad := Anch.filter (fun ab => ∃ q ∈ X, inBox t ab.1 ab.2 s (idxX m q) (idxY m q))
    set good := Anch.filter (fun ab => ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))
    have hbad_sub : bad ⊆ X.biUnion (fun q =>
        Anch.filter (fun ab => inBox t ab.1 ab.2 s (idxX m q) (idxY m q))) := by
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hA, q, hqX, hbox⟩
      exact Finset.mem_biUnion.mpr ⟨q, hqX, Finset.mem_filter.mpr ⟨hA, hbox⟩⟩
    have hbad_le : bad.card ≤ 2 ^ (2 * t + 1) := by
      calc
        bad.card ≤ (X.biUnion (fun q =>
            Anch.filter (fun ab => inBox t ab.1 ab.2 s (idxX m q) (idxY m q)))).card :=
          Finset.card_le_card hbad_sub
        _ ≤ ∑ q ∈ X, (Anch.filter (fun ab =>
            inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ X, 2 ^ (t + 2) :=
          Finset.sum_le_sum fun q _ => anchors_hit_card_le t s (idxX m q) (idxY m q) hst
        _ = X.card * 2 ^ (t + 2) := by simp
        _ ≤ 2 ^ (t - 1) * 2 ^ (t + 2) := Nat.mul_le_mul_right _ hX
        _ = 2 ^ (2 * t + 1) := by
          rw [← pow_add]
          congr 1
          omega
    have hcompl : good.card + bad.card = Anch.card := by
      have hdisj : Disjoint good bad := by
        refine Finset.disjoint_filter.mpr fun ab _ hg hb => ?_
        rcases hb with ⟨q, hqX, hbox⟩
        exact hg q hqX hbox
      have hunion : good ∪ bad = Anch := by
        ext ab
        simp only [good, bad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
        · intro hA
          by_cases h : ∃ q ∈ X, inBox t ab.1 ab.2 s (idxX m q) (idxY m q)
          · exact Or.inr ⟨hA, h⟩
          · push Not at h
            exact Or.inl ⟨hA, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h2 : 2 ^ (2 * t + 2) = 2 * 2 ^ (2 * t + 1) := by rw [pow_succ']
    omega
  have hsum_lb :
      (t - 1) * 2 ^ (2 * t + 1) ≤
        ∑ ab ∈ Anch, ((Finset.Ico 1 t).filter (fun s =>
          ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card := by
    have hswap :
        ∑ ab ∈ Anch, ((Finset.Ico 1 t).filter (fun s =>
          ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card =
        ∑ s ∈ Finset.Ico 1 t, (Anch.filter (fun ab =>
          ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc
      (t - 1) * 2 ^ (2 * t + 1) = ∑ _s ∈ Finset.Ico 1 t, 2 ^ (2 * t + 1) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ ∑ s ∈ Finset.Ico 1 t, (Anch.filter (fun ab =>
          ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card :=
        Finset.sum_le_sum hper_s
  dsimp only
  by_contra hnone
  push Not at hnone
  have hsum_ub :
      2 * (∑ ab ∈ Anch, ((Finset.Ico 1 t).filter (fun s =>
        ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card) <
      (t - 1) * Anch.card := by
    have hAnch_ne : Anch.Nonempty := by
      rw [← Finset.card_pos, hAnch_card]
      positivity
    rw [Finset.mul_sum]
    calc
      ∑ ab ∈ Anch, 2 * ((Finset.Ico 1 t).filter (fun s =>
          ∀ q ∈ X, ¬ inBox t ab.1 ab.2 s (idxX m q) (idxY m q))).card <
        ∑ _ab ∈ Anch, (t - 1) := by
        refine Finset.sum_lt_sum_of_nonempty hAnch_ne fun ab hab => ?_
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact hnone ab.1 ab.2 (Finset.mem_range.mp ha) (Finset.mem_Ico.mp hb).1
          (Finset.mem_Ico.mp hb).2
      _ = Anch.card * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (t - 1) * Anch.card := Nat.mul_comm _ _
  have h2 : 2 ^ (2 * t + 2) = 2 * 2 ^ (2 * t + 1) := by rw [pow_succ']
  rw [hAnch_card, h2] at hsum_ub
  have hmul : (t - 1) * (2 * 2 ^ (2 * t + 1)) = 2 * ((t - 1) * 2 ^ (2 * t + 1)) := by ring
  rw [hmul] at hsum_ub
  omega

private lemma weakNet_lower_at_t (t : ℕ) (ht : 2 ≤ t) :
    let m := 2 ^ (t + 2)
    let r : ℝ := (2 ^ (t + 5) : ℝ) / ((t - 1 : ℕ) : ℝ)
    ∀ X : Finset Plane, IsWeakNet (gridSet m) X r → 2 ^ (t - 1) < X.card := by
  classical
  intro m r X hnet
  by_contra hle
  push Not at hle
  obtain ⟨a, b, ha, hb1, hb2, hgood⟩ := exists_good_anchor t ht X hle
  set goodS := (Finset.Ico 1 t).filter (fun s =>
    ∀ q ∈ X, ¬ inBox t a b s (idxX m q) (idxY m q))
  set S : Finset (Fin m × Fin m) := goodS.biUnion (fun s => boxFinset t a b s)
  set K : Set Plane := convexHull ℝ ((S.image (gridPt m) : Finset Plane) : Set Plane)
  have hm_pos : 0 < m := by positivity
  have ha_lt : a < m := by
    have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
    omega
  have hS_bounds : ∀ p ∈ S, a ≤ p.1.val ∧ p.2.val ≤ b := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨s, _, hpbox⟩
    rw [boxFinset, Finset.mem_filter] at hpbox
    exact ⟨hpbox.2.1, hpbox.2.2.2.2⟩
  have hdisj_X : ∀ q ∈ X, q ∉ K := by
    intro q hqX hqK
    obtain ⟨ha_le, hb_ge, p, hpS, hi_le, hj_le⟩ :=
      convexHull_grid_stair_witness hm_pos S ha_lt hb2 hS_bounds hqK
    rcases Finset.mem_biUnion.mp hpS with ⟨s, hs, hpbox⟩
    have hs_good := (Finset.mem_filter.mp hs).2 q hqX
    rw [boxFinset, Finset.mem_filter] at hpbox
    exact hs_good ⟨ha_le, lt_of_le_of_lt hi_le hpbox.2.2.1, le_trans hpbox.2.2.2.1 hj_le, hb_ge⟩
  have hQ_sub : goodS.biUnion (fun s => quarterFinset t a b s) ⊆ S := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨s, hs, hpq⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, quarter_subset_box t a b s hpq⟩
  have hQ_disj : Set.PairwiseDisjoint (goodS : Set ℕ) (fun s => quarterFinset t a b s) := by
    intro s₁ hs₁ s₂ hs₂ hne
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hs₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hs₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact quarter_disjoint h2.2 hlt
    · exact (quarter_disjoint h1.2 hgt).symm
  have hS_card : goodS.card * 2 ^ t ≤ S.card := by
    calc
      goodS.card * 2 ^ t = ∑ _s ∈ goodS, 2 ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ s ∈ goodS, (quarterFinset t a b s).card := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
        exact (quarter_card h1.1 h1.2 ha hb1 hb2).symm
      _ = (goodS.biUnion (fun s => quarterFinset t a b s)).card :=
        (Finset.card_biUnion hQ_disj).symm
      _ ≤ S.card := Finset.card_le_card hQ_sub
  have hS_in_filter : S.image (gridPt m) ⊆ (gridSet m).filter (fun p => p ∈ K) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨?_, subset_convexHull ℝ _ hx⟩
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hfilter_card : S.card ≤ ((gridSet m).filter (fun p => p ∈ K)).card := by
    rw [← Finset.card_image_of_injective S (gridPt_injective m)]
    exact Finset.card_le_card hS_in_filter
  have hheavy : ((gridSet m).card : ℝ) ≤ r * (((gridSet m).filter (fun p => p ∈ K)).card : ℝ) := by
    have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
      have : 0 < t - 1 := by omega
      exact_mod_cast this
    have hnat : (gridSet m).card * (t - 1) ≤ 2 ^ (t + 5) * S.card := by
      rw [gridSet_card]
      have hm2 : m * m = 2 ^ (t + 4) * 2 ^ t := by
        dsimp only [m]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have h25 : 2 ^ (t + 5) = 2 * 2 ^ (t + 4) := by rw [pow_succ']
      calc
        m * m * (t - 1) = 2 ^ (t + 4) * (2 ^ t * (t - 1)) := by rw [hm2]; ring
        _ ≤ 2 ^ (t + 4) * (2 ^ t * (2 * goodS.card)) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgood)
        _ = 2 ^ (t + 5) * (goodS.card * 2 ^ t) := by rw [h25]; ring
        _ ≤ 2 ^ (t + 5) * S.card := Nat.mul_le_mul_left _ hS_card
    have hnat' : (gridSet m).card * (t - 1) ≤
        2 ^ (t + 5) * ((gridSet m).filter (fun p => p ∈ K)).card :=
      le_trans hnat (Nat.mul_le_mul_left _ hfilter_card)
    have hreal : ((gridSet m).card : ℝ) * ((t - 1 : ℕ) : ℝ) ≤
        (2 ^ (t + 5) : ℝ) * (((gridSet m).filter (fun p => p ∈ K)).card : ℝ) := by
      exact_mod_cast hnat'
    dsimp only [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ htm1_pos]
    exact hreal
  obtain ⟨q, hqX, hqK⟩ := hnet K (convex_convexHull ℝ _) hheavy
  exact hdisj_X q hqX hqK

private lemma linear_le_pow_two_shift (t : ℕ) : t * (t - 1) ≤ 2 ^ (t + 5) := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    rcases le_or_gt n 2 with hn | hn
    · interval_cases n <;> norm_num
    · have hstep : (n + 1) * n ≤ 2 * (n * (n - 1)) := by
        cases n with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          nlinarith
      calc
        (n + 1) * (n + 1 - 1) = (n + 1) * n := by simp
        _ ≤ 2 * (n * (n - 1)) := hstep
        _ ≤ 2 * 2 ^ (n + 5) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 + 5) := by
          have : n + 1 + 5 = (n + 5) + 1 := by omega
          rw [this, pow_succ]
          ring

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

end PlanarWeakEpsilonNetsLower

theorem BR.solution : Boundless.Problems.Curated.PlanarWeakEpsilonNets.Lower := by
  open PlanarWeakEpsilonNetsLower in
  refine ⟨1 / 256, by norm_num, ?_⟩
  intro r₀
  set t := max 8 (Nat.ceil r₀ + 1)
  have ht8 : 8 ≤ t := le_max_left _ _
  have ht2 : 2 ≤ t := by omega
  have hr₀_le_t : r₀ ≤ (t : ℝ) := by
    have h1 : r₀ ≤ (Nat.ceil r₀ : ℝ) := Nat.le_ceil r₀
    have h2 : (Nat.ceil r₀ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 8 (Nat.ceil r₀ + 1))
    linarith
  set m := 2 ^ (t + 2)
  set r : ℝ := (2 ^ (t + 5) : ℝ) / ((t - 1 : ℕ) : ℝ)
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    have : 0 < t - 1 := by omega
    exact_mod_cast this
  have ht_le_r : (t : ℝ) ≤ r := by
    dsimp only [r]
    rw [le_div_iff₀ htm1_pos]
    exact_mod_cast linear_le_pow_two_shift t
  have hr_ge_one : 1 ≤ r := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    linarith
  refine ⟨r, le_trans hr₀_le_t ht_le_r, hr_ge_one, gridSet m, ?_, ?_⟩
  · rw [← Finset.card_pos, gridSet_card]
    dsimp only [m]
    positivity
  · intro X hnet
    have hX_gt : 2 ^ (t - 1) < X.card := weakNet_lower_at_t t ht2 X hnet
    have hX_real : ((2 ^ (t - 1) : ℕ) : ℝ) < (X.card : ℝ) := by exact_mod_cast hX_gt
    have hr_pos : 0 < r := by linarith
    have htm1_ge1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ t - 1)
    have hr_le_pow : r ≤ (2 : ℝ) ^ (t + 5) := by
      dsimp only [r]
      exact div_le_self (by positivity) htm1_ge1
    have hlog_le : Real.log r ≤ (t + 5 : ℝ) := by
      calc
        Real.log r ≤ Real.log ((2 : ℝ) ^ (t + 5)) := Real.log_le_log hr_pos hr_le_pow
        _ = ((t + 5 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (t + 5)
        _ ≤ ((t + 5 : ℕ) : ℝ) * 1 := by
          exact mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one) (by positivity)
        _ = (t + 5 : ℝ) := by push_cast; ring
    have hlin : (t + 5 : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) := by
      have : t + 5 ≤ 2 * (t - 1) := by omega
      exact_mod_cast this
    have hprod : r * Real.log r ≤ 128 * ((2 ^ (t - 1) : ℕ) : ℝ) := by
      have hpow_eq : (2 : ℝ) ^ (t + 5) = 64 * ((2 ^ (t - 1) : ℕ) : ℝ) := by
        have hnat : 2 ^ (t + 5) = 64 * 2 ^ (t - 1) := by
          have : t + 5 = 6 + (t - 1) := by omega
          rw [this, pow_add]
          norm_num
        exact_mod_cast hnat
      calc
        r * Real.log r ≤ r * (2 * ((t - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hlog_le hlin) (le_of_lt hr_pos)
        _ = 2 * (2 ^ (t + 5) : ℝ) := by
          dsimp only [r]
          field_simp
        _ = 128 * ((2 ^ (t - 1) : ℕ) : ℝ) := by rw [hpow_eq]; ring
    have hpow_pos : (0 : ℝ) < ((2 ^ (t - 1) : ℕ) : ℝ) := by positivity
    linarith
