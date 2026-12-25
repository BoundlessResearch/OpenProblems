import Boundless.Problems.Curated.SquarePackingWaste
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace SquarePackingWasteUpper

noncomputable section

open Real Finset
open Boundless.Problems.Curated.SquarePackingWaste

private structure Packing (R : Set (ℝ × ℝ)) where
  n : ℕ
  c : Fin n → ℝ × ℝ
  θ : Fin n → ℝ
  inR : ∀ i p, InSquare (c i) (θ i) p → p ∈ R
  disj : ∀ i j, i ≠ j → ∀ p, ¬ (InInterior (c i) (θ i) p ∧ InInterior (c j) (θ j) p)

private def Packing.empty (R : Set (ℝ × ℝ)) : Packing R where
  n := 0
  c := Fin.elim0
  θ := Fin.elim0
  inR := fun i => Fin.elim0 i
  disj := fun i => Fin.elim0 i

private def Packing.mono {R₁ R₂ : Set (ℝ × ℝ)} (h : R₁ ⊆ R₂) (P : Packing R₁) : Packing R₂ where
  n := P.n
  c := P.c
  θ := P.θ
  inR := fun i p hp => h (P.inR i p hp)
  disj := P.disj

private lemma linear_place (a b : ℝ) (c : ℝ × ℝ) (θ u v : ℝ) :
    a * (place c θ u v).1 + b * (place c θ u v).2 =
    (a * c.1 + b * c.2) + u * (a * cos θ + b * sin θ) + v * (-a * sin θ + b * cos θ) := by
  unfold place
  ring

private lemma inInterior_lt_of_inSquare_le {a b t : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {c : ℝ × ℝ} {θ : ℝ} (h : ∀ p, InSquare c θ p → a * p.1 + b * p.2 ≤ t) :
    ∀ p, InInterior c θ p → a * p.1 + b * p.2 < t := by
  set A := a * cos θ + b * sin θ
  set B := -a * sin θ + b * cos θ
  have hAB_pos : 0 < |A| + |B| := by
    have hsq : A ^ 2 + B ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp only [A, B]
      have hsc := sin_sq_add_cos_sq θ
      have hid : (a * cos θ + b * sin θ) ^ 2 + (-a * sin θ + b * cos θ) ^ 2 =
          (sin θ ^ 2 + cos θ ^ 2) * (a ^ 2 + b ^ 2) := by ring
      rw [hid, hsc, one_mul]
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases hab with ha | hb
      · have := sq_pos_of_ne_zero ha; nlinarith [sq_nonneg b]
      · have := sq_pos_of_ne_zero hb; nlinarith [sq_nonneg a]
    by_contra hle
    push Not at hle
    have hA0 : A = 0 := abs_eq_zero.mp (by linarith [abs_nonneg A, abs_nonneg B])
    have hB0 : B = 0 := abs_eq_zero.mp (by linarith [abs_nonneg A, abs_nonneg B])
    rw [hA0, hB0] at hsq
    linarith
  let su : ℝ := if 0 ≤ A then 1 / 2 else -1 / 2
  let sv : ℝ := if 0 ≤ B then 1 / 2 else -1 / 2
  have hsu_abs : |su| ≤ 1 / 2 := by dsimp only [su]; split_ifs <;> norm_num
  have hsv_abs : |sv| ≤ 1 / 2 := by dsimp only [sv]; split_ifs <;> norm_num
  have hsuA : su * A = (1 / 2) * |A| := by
    dsimp only [su]
    split_ifs with hA
    · rw [abs_of_nonneg hA]
    · push Not at hA; rw [abs_of_neg hA]; ring
  have hsvB : sv * B = (1 / 2) * |B| := by
    dsimp only [sv]
    split_ifs with hB
    · rw [abs_of_nonneg hB]
    · push Not at hB; rw [abs_of_neg hB]; ring
  have hmax : (a * c.1 + b * c.2) + (1 / 2) * |A| + (1 / 2) * |B| ≤ t := by
    have hmem : InSquare c θ (place c θ su sv) := ⟨su, sv, hsu_abs, hsv_abs, rfl⟩
    have hle := h _ hmem
    rw [linear_place] at hle
    dsimp only [A, B] at hsuA hsvB
    linarith
  rintro p ⟨u, v, hu, hv, rfl⟩
  rw [linear_place]
  have huA : u * A ≤ |u| * |A| := by rw [← abs_mul]; exact le_abs_self _
  have hvB : v * B ≤ |v| * |B| := by rw [← abs_mul]; exact le_abs_self _
  have hstrict : |u| * |A| + |v| * |B| < (1 / 2) * |A| + (1 / 2) * |B| := by
    rcases lt_or_eq_of_le (abs_nonneg A) with hA | hA
    · have h1 : |u| * |A| < (1 / 2) * |A| := mul_lt_mul_of_pos_right hu hA
      have h2 : |v| * |B| ≤ (1 / 2) * |B| :=
        mul_le_mul_of_nonneg_right (le_of_lt hv) (abs_nonneg B)
      linarith
    · have hB : 0 < |B| := by linarith
      have h1 : |u| * |A| ≤ (1 / 2) * |A| :=
        mul_le_mul_of_nonneg_right (le_of_lt hu) (abs_nonneg A)
      have h2 : |v| * |B| < (1 / 2) * |B| := mul_lt_mul_of_pos_right hv hB
      linarith
  dsimp only [A, B] at huA hvB hstrict
  linarith

private lemma inInterior_gt_of_inSquare_ge {a b t : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {c : ℝ × ℝ} {θ : ℝ} (h : ∀ p, InSquare c θ p → t ≤ a * p.1 + b * p.2) :
    ∀ p, InInterior c θ p → t < a * p.1 + b * p.2 := by
  have hneg := inInterior_lt_of_inSquare_le (a := -a) (b := -b) (t := -t)
    (by
      rcases hab with ha | hb
      · exact Or.inl (neg_ne_zero.mpr ha)
      · exact Or.inr (neg_ne_zero.mpr hb))
    (fun p hp => by linarith [h p hp])
  intro p hp
  linarith [hneg p hp]

private def Packing.unionDisj {R₁ R₂ : Set (ℝ × ℝ)} (P₁ : Packing R₁) (P₂ : Packing R₂)
    (hsep : ∀ i j p, ¬ (InInterior (P₁.c i) (P₁.θ i) p ∧ InInterior (P₂.c j) (P₂.θ j) p)) :
    Packing (R₁ ∪ R₂) where
  n := P₁.n + P₂.n
  c := Fin.addCases P₁.c P₂.c
  θ := Fin.addCases P₁.θ P₂.θ
  inR := by
    intro i p hp
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i hp
    · intro hp'
      exact Or.inl (P₁.inR i₁ p (by simpa using hp'))
    · intro hp'
      exact Or.inr (P₂.inR i₂ p (by simpa using hp'))
  disj := by
    intro i j hij p hp
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i hij hp
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · intro hij' hp'
        have hne : i₁ ≠ j₁ := fun h => hij' (by rw [h])
        exact P₁.disj i₁ j₁ hne p (by simpa using hp')
      · intro _ hp'
        exact hsep i₁ j₂ p (by simpa using hp')
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · intro _ hp'
        have h' : InInterior (P₂.c i₂) (P₂.θ i₂) p ∧ InInterior (P₁.c j₁) (P₁.θ j₁) p := by
          simpa using hp'
        exact hsep j₁ i₂ p ⟨h'.2, h'.1⟩
      · intro hij' hp'
        have hne : i₂ ≠ j₂ := fun h => hij' (by rw [h])
        exact P₂.disj i₂ j₂ hne p (by simpa using hp')

private def Packing.unionSep {R₁ R₂ : Set (ℝ × ℝ)} (P₁ : Packing R₁) (P₂ : Packing R₂)
    (a b t : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h₁ : ∀ p ∈ R₁, a * p.1 + b * p.2 ≤ t)
    (h₂ : ∀ p ∈ R₂, t ≤ a * p.1 + b * p.2) :
    Packing (R₁ ∪ R₂) :=
  P₁.unionDisj P₂ fun i j p ⟨hp₁, hp₂⟩ => by
    have hlt := inInterior_lt_of_inSquare_le hab (fun q hq => h₁ q (P₁.inR i q hq)) p hp₁
    have hgt := inInterior_gt_of_inSquare_ge hab (fun q hq => h₂ q (P₂.inR j q hq)) p hp₂
    linarith

private def Packing.translate {R : Set (ℝ × ℝ)} (dx dy : ℝ) (P : Packing R) :
    Packing {p | (p.1 - dx, p.2 - dy) ∈ R} where
  n := P.n
  c := fun i => ((P.c i).1 + dx, (P.c i).2 + dy)
  θ := P.θ
  inR := by
    rintro i p ⟨u, v, hu, hv, rfl⟩
    have hq : place (P.c i) (P.θ i) u v ∈ R := P.inR i _ ⟨u, v, hu, hv, rfl⟩
    have heq : ((place ((P.c i).1 + dx, (P.c i).2 + dy) (P.θ i) u v).1 - dx,
        (place ((P.c i).1 + dx, (P.c i).2 + dy) (P.θ i) u v).2 - dy) =
        place (P.c i) (P.θ i) u v := by
      unfold place
      ext <;> ring
    simpa [heq] using hq
  disj := by
    rintro i j hij p ⟨⟨u₁, v₁, hu₁, hv₁, hp₁⟩, ⟨u₂, v₂, hu₂, hv₂, hp₂⟩⟩
    apply P.disj i j hij (p.1 - dx, p.2 - dy)
    refine ⟨⟨u₁, v₁, hu₁, hv₁, ?_⟩, ⟨u₂, v₂, hu₂, hv₂, ?_⟩⟩
    · rw [hp₁]; unfold place; ext <;> ring
    · rw [hp₂]; unfold place; ext <;> ring

private def Packing.swapXY {R : Set (ℝ × ℝ)} (P : Packing R) :
    Packing {p | (p.2, p.1) ∈ R} where
  n := P.n
  c := fun i => ((P.c i).2, (P.c i).1)
  θ := fun i => -P.θ i
  inR := by
    rintro i p ⟨u, v, hu, hv, rfl⟩
    have hq : place (P.c i) (P.θ i) v u ∈ R := P.inR i _ ⟨v, u, hv, hu, rfl⟩
    have heq : ((place ((P.c i).2, (P.c i).1) (-P.θ i) u v).2,
        (place ((P.c i).2, (P.c i).1) (-P.θ i) u v).1) = place (P.c i) (P.θ i) v u := by
      unfold place
      rw [cos_neg, sin_neg]
      ext <;> ring
    simpa [heq] using hq
  disj := by
    rintro i j hij p ⟨⟨u₁, v₁, hu₁, hv₁, hp₁⟩, ⟨u₂, v₂, hu₂, hv₂, hp₂⟩⟩
    apply P.disj i j hij (p.2, p.1)
    refine ⟨⟨v₁, u₁, hv₁, hu₁, ?_⟩, ⟨v₂, u₂, hv₂, hu₂, ?_⟩⟩
    · rw [hp₁]; unfold place; rw [cos_neg, sin_neg]; ext <;> ring
    · rw [hp₂]; unfold place; rw [cos_neg, sin_neg]; ext <;> ring

private def Packing.rot180 {R : Set (ℝ × ℝ)} (mx my : ℝ) (P : Packing R) :
    Packing {p | (mx - p.1, my - p.2) ∈ R} where
  n := P.n
  c := fun i => (mx - (P.c i).1, my - (P.c i).2)
  θ := fun i => P.θ i + π
  inR := by
    rintro i p ⟨u, v, hu, hv, rfl⟩
    have hq : place (P.c i) (P.θ i) u v ∈ R := P.inR i _ ⟨u, v, hu, hv, rfl⟩
    have heq : (mx - (place (mx - (P.c i).1, my - (P.c i).2) (P.θ i + π) u v).1,
        my - (place (mx - (P.c i).1, my - (P.c i).2) (P.θ i + π) u v).2) =
        place (P.c i) (P.θ i) u v := by
      unfold place
      rw [cos_add_pi, sin_add_pi]
      ext <;> ring
    simpa [heq] using hq
  disj := by
    rintro i j hij p ⟨⟨u₁, v₁, hu₁, hv₁, hp₁⟩, ⟨u₂, v₂, hu₂, hv₂, hp₂⟩⟩
    apply P.disj i j hij (mx - p.1, my - p.2)
    refine ⟨⟨u₁, v₁, hu₁, hv₁, ?_⟩, ⟨u₂, v₂, hu₂, hv₂, ?_⟩⟩
    · rw [hp₁]; unfold place; rw [cos_add_pi, sin_add_pi]; ext <;> ring
    · rw [hp₂]; unfold place; rw [cos_add_pi, sin_add_pi]; ext <;> ring

private def packUnit (x₀ y₀ : ℝ) :
    Packing {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1 ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1} where
  n := 1
  c := fun _ => (x₀ + 1 / 2, y₀ + 1 / 2)
  θ := fun _ => 0
  inR := by
    rintro _ p ⟨u, v, hu, hv, rfl⟩
    rw [abs_le] at hu hv
    unfold place
    simp only [cos_zero, sin_zero, mul_one, mul_zero, sub_zero, add_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  disj := fun i j hij => (hij (Subsingleton.elim i j)).elim

private def packCol (x₀ y₀ : ℝ) : (h : ℕ) →
    {P : Packing {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1 ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + (h : ℝ)} // P.n = h}
  | 0 => ⟨Packing.empty _, rfl⟩
  | h + 1 =>
    let ⟨P, hP⟩ := packCol x₀ y₀ h
    let Q := packUnit x₀ (y₀ + (h : ℝ))
    let U := P.unionSep Q 0 1 (y₀ + (h : ℝ)) (Or.inr one_ne_zero)
      (fun p hp => by linarith [hp.2.2.2]) (fun p hp => by linarith [hp.2.2.1])
    ⟨U.mono (by
      rintro p (hp | hp)
      · refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
        push_cast; linarith [hp.2.2.2]
      · refine ⟨hp.1, hp.2.1, ?_, ?_⟩
        · have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          linarith [hp.2.2.1]
        · push_cast; linarith [hp.2.2.2]),
      by simp only [U, Q, Packing.mono, Packing.unionSep, Packing.unionDisj, hP, packUnit]⟩

private def packStaircase (x₀ : ℝ) (y₀ : ℕ → ℝ) (h : ℕ → ℕ) : (n : ℕ) →
    {P : Packing {p | ∃ j < n, x₀ + (j : ℝ) ≤ p.1 ∧ p.1 ≤ x₀ + (j : ℝ) + 1 ∧
        y₀ j ≤ p.2 ∧ p.2 ≤ y₀ j + (h j : ℝ)} //
      P.n = ∑ j ∈ Finset.range n, h j ∧
      ∀ i, ∃ j < n, ∀ p, InSquare (P.c i) (P.θ i) p →
        x₀ + (j : ℝ) ≤ p.1 ∧ p.1 ≤ x₀ + (j : ℝ) + 1 ∧
        y₀ j ≤ p.2 ∧ p.2 ≤ y₀ j + (h j : ℝ)}
  | 0 => ⟨Packing.empty _, by simp [Packing.empty], fun i => Fin.elim0 i⟩
  | n + 1 =>
    let ⟨P, hP, hPcol⟩ := packStaircase x₀ y₀ h n
    let ⟨Q, hQ⟩ := packCol (x₀ + (n : ℝ)) (y₀ n) (h n)
    let U := P.unionSep Q 1 0 (x₀ + (n : ℝ)) (Or.inl one_ne_zero)
      (fun p ⟨j, hj, _, hpx, _, _⟩ => by
        have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ n)
        linarith)
      (fun p hp => by linarith [hp.1])
    ⟨U.mono (by
      rintro p (⟨j, hj, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2, h3, h4⟩
      · exact ⟨n, Nat.lt_succ_self n, h1, h2, h3, h4⟩),
      by
        simp only [U, Packing.mono, Packing.unionSep, Packing.unionDisj, hP, hQ,
          Finset.sum_range_succ],
      by
        intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · rcases hPcol i₁ with ⟨j, hj, hcol⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, fun p hp =>
            hcol p (by simpa [U, Packing.unionSep, Packing.unionDisj, Packing.mono] using hp)⟩
        · exact ⟨n, Nat.lt_succ_self n, fun p hp =>
            Q.inR i₂ p (by simpa [U, Packing.unionSep, Packing.unionDisj, Packing.mono] using hp)⟩⟩

private def packRect (x₀ y₀ : ℝ) (a b : ℕ) :
    {P : Packing {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + (a : ℝ) ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₀ + (b : ℝ)} //
      P.n = a * b} :=
  let ⟨P, hP, _⟩ := packStaircase x₀ (fun _ => y₀) (fun _ => b) a
  ⟨P.mono (by
    rintro p ⟨j, hj, h1, h2, h3, h4⟩
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hja : (j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ a)
    exact ⟨by linarith, by linarith, h3, h4⟩),
    by simp only [Packing.mono, hP, Finset.sum_const, Finset.card_range, smul_eq_mul]⟩

private lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ cos t := by
  have h1 : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have h2 := cos_two_mul (t / 2)
    have hsc := sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have hsin : |sin (t / 2)| ≤ |t / 2| := abs_sin_le_abs
  have hsq : sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := sq_le_sq.mpr hsin
  nlinarith

private lemma sin_ge_of_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    95 / 100 * t ≤ sin t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  have hgt := sin_gt_sub_cube hpos
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ t / 4 := by nlinarith
  linarith

private lemma one_sub_cos_ge_of_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    45 / 100 * t ^ 2 ≤ 1 - cos t := by
  have h1 : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    have h2 := cos_two_mul (t / 2)
    have hsc := sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have hsin := sin_ge_of_small (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ 1 / 2)
  have hnn : 0 ≤ 95 / 100 * (t / 2) := by linarith
  have hsq : (95 / 100 * (t / 2)) ^ 2 ≤ sin (t / 2) ^ 2 := by nlinarith
  nlinarith

private lemma cos_pos_of_small (t : ℝ) (ht1 : |t| ≤ 1 / 2) : 7 / 8 ≤ cos t := by
  have h1 := cos_ge_one_sub_sq_div_two t
  have hsq : t ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq.mpr (by simpa using ht1 : |t| ≤ |1 / 2|)
    norm_num at this
    exact this
  linarith

private lemma tan_ge_self_of_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    t ≤ tan t := by
  rw [tan_eq_sin_div_cos]
  have hc_pos : 0 < cos t := by
    have := cos_pos_of_small t (by rw [abs_of_nonneg ht0]; exact ht1)
    linarith
  rw [le_div_iff₀ hc_pos]
  have hcos : cos t ≤ 1 - 45 / 100 * t ^ 2 := by
    linarith [one_sub_cos_ge_of_small ht0 ht1]
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  have hsin := sin_gt_sub_cube hpos
  nlinarith [sq_nonneg t]

private lemma tan_le_of_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    tan t ≤ 8 / 7 * t := by
  rw [tan_eq_sin_div_cos]
  have hc : 7 / 8 ≤ cos t := cos_pos_of_small t (by rw [abs_of_nonneg ht0]; exact ht1)
  have hsin : sin t ≤ t := sin_le ht0
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma angle_le_of_tan_le {θ u : ℝ} (hθ0 : 0 < θ) (hθlt : θ < π / 2)
    (ht : tan θ ≤ u) (hu : u ≤ 1 / 4) : θ ≤ u := by
  have hθ14 : θ ≤ 1 / 4 := by
    by_contra hgt
    push Not at hgt
    have hpi : 2 ≤ π := Real.two_le_pi
    have htan14 : tan (1 / 4) < tan θ :=
      strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, hθlt⟩ hgt
    have hge : (1 / 4 : ℝ) ≤ tan (1 / 4) :=
      tan_ge_self_of_small (by norm_num) (by norm_num)
    linarith
  exact le_trans (tan_ge_self_of_small (le_of_lt hθ0) (by linarith)) ht

private lemma one_sub_cos_mul_sec_sub_one_le {t : ℝ} (hc_pos : 0 < cos t) :
    (1 - cos t) * (1 / cos t - 1) ≤ tan t ^ 4 / 4 := by
  set c := cos t
  have hc1 : c ≤ 1 := cos_le_one t
  have hsin2 : sin t ^ 2 = (1 - c) * (1 + c) := by
    have := sin_sq_add_cos_sq t
    linarith
  have htan4 : tan t ^ 4 = ((1 - c) * (1 + c)) ^ 2 / c ^ 4 := by
    rw [tan_eq_sin_div_cos, div_pow, show sin t ^ 4 = (sin t ^ 2) ^ 2 by ring, hsin2]
  rw [htan4, div_div]
  have hlhs : (1 - c) * (1 / c - 1) = (1 - c) ^ 2 / c := by field_simp
  rw [hlhs, div_le_div_iff₀ hc_pos (by positivity)]
  have hpoly : 4 * c ^ 3 ≤ (1 + c) ^ 2 := by
    have hid : (1 + c) ^ 2 - 4 * c ^ 3 = (1 - c) * (1 + 3 * c + 4 * c ^ 2) := by ring
    have hnn1 : 0 ≤ 1 - c := by linarith
    have hnn2 : 0 ≤ 1 + 3 * c + 4 * c ^ 2 := by nlinarith [sq_nonneg c]
    nlinarith
  have h1c2 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
  have hid1 : (1 - c) ^ 2 * (c ^ 4 * 4) = (1 - c) ^ 2 * (4 * c ^ 3) * c := by ring
  have hid2 : ((1 - c) * (1 + c)) ^ 2 * c = (1 - c) ^ 2 * (1 + c) ^ 2 * c := by ring
  rw [hid1, hid2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly h1c2) (le_of_lt hc_pos)

private lemma one_sub_cos_ge_tan_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    3 / 8 * tan t ^ 2 ≤ 1 - cos t := by
  have hc : 7 / 8 ≤ cos t := cos_pos_of_small t (by rw [abs_of_nonneg ht0]; exact ht1)
  have hc1 : cos t ≤ 1 := cos_le_one t
  have hsin2 : sin t ^ 2 = (1 - cos t) * (1 + cos t) := by
    have := sin_sq_add_cos_sq t
    linarith
  have htan2 : tan t ^ 2 = (1 - cos t) * (1 + cos t) / cos t ^ 2 := by
    rw [tan_eq_sin_div_cos, div_pow, hsin2]
  rw [htan2]
  have h38 : 3 / 8 * ((1 - cos t) * (1 + cos t) / cos t ^ 2) =
      (1 - cos t) * (3 * (1 + cos t) / (8 * cos t ^ 2)) := by ring
  rw [h38]
  have hrat : 3 * (1 + cos t) / (8 * cos t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hnn : 0 ≤ 1 - cos t := by linarith
  nlinarith

private lemma exists_strip_angle {m : ℝ} (hm : 100 ≤ m) :
    ∃ (M : ℕ) (s : ℝ), M = ⌊m⌋₊ + 2 ∧ 0 < s ∧ s ≤ 1 / 4 ∧
      (M : ℝ) * cos s + sin s = m ∧
      1 / (2 * Real.sqrt m) ≤ sin s ∧ tan s ≤ 3 / Real.sqrt m := by
  set M : ℕ := ⌊m⌋₊ + 2
  have hM_lo : m + 1 < (M : ℝ) := by
    have := Nat.lt_floor_add_one m
    dsimp only [M]; push_cast; linarith
  have hM_hi : (M : ℝ) ≤ m + 2 := by
    have := Nat.floor_le (by linarith : 0 ≤ m)
    dsimp only [M]; push_cast; linarith
  let f : ℝ → ℝ := fun t => (M : ℝ) * cos t + sin t
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 4)) := by fun_prop
  have hf0 : m < f 0 := by dsimp only [f]; simp; linarith
  have hf14 : f (1 / 4) < m := by
    dsimp only [f]
    have hcos : cos (1 / 4) ≤ 1 - 45 / 100 * (1 / 4) ^ 2 := by
      linarith [one_sub_cos_ge_of_small (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
    have hsin : sin (1 / 4) ≤ 1 / 4 := sin_le (by norm_num)
    nlinarith
  have hmem : m ∈ Set.Icc (f (1 / 4)) (f 0) := ⟨le_of_lt hf14, le_of_lt hf0⟩
  obtain ⟨s, ⟨hs0, hs14⟩, hfs⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4) hf_cont hmem
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with rfl | hpos
    · linarith
    · exact hpos
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by linarith)
  have hsm_ge10 : 10 ≤ Real.sqrt m := by nlinarith
  have hdiff : (M : ℝ) * (1 - cos s) - sin s = (M : ℝ) - m := by
    dsimp only [f] at hfs; linarith
  have hs_lo : 1 / (2 * Real.sqrt m) ≤ sin s := by
    have h1 : (M : ℝ) * (s ^ 2 / 2) ≥ 1 + sin s := by
      have hc := cos_ge_one_sub_sq_div_two s
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := by linarith
      nlinarith
    have hs_ge_s2 : 1 / (18 / 10 * Real.sqrt m) ≤ s := by
      have hM_le : (M : ℝ) ≤ 102 / 100 * m := by linarith
      have hsin_nn : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.two_le_pi])
      have hs2_ge : 1 ≤ (102 / 100 * m) * (s ^ 2 / 2) := by nlinarith [sq_nonneg s]
      have hmul : 1 ≤ (18 / 10 * Real.sqrt m * s) ^ 2 := by
        have hid : (18 / 10 * Real.sqrt m * s) ^ 2 = 324 / 100 * (Real.sqrt m ^ 2 * s ^ 2) := by
          ring
        rw [hid, hsm_sq]
        nlinarith
      have hnn_prod : 0 ≤ 18 / 10 * Real.sqrt m * s :=
        mul_nonneg (by positivity) hs0
      have hprod : 1 ≤ 18 / 10 * Real.sqrt m * s := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsin_ge := sin_ge_of_small hs0 (by linarith)
    have h19 : 1 / (2 * Real.sqrt m) ≤ 95 / 100 * (1 / (18 / 10 * Real.sqrt m)) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      norm_num
    linarith
  have hs_hi : tan s ≤ 3 / Real.sqrt m := by
    have h1 : (M : ℝ) * (45 / 100 * s ^ 2) - s ≤ 2 := by
      have hc := one_sub_cos_ge_of_small hs0 (by linarith)
      have hsin : sin s ≤ s := sin_le hs0
      nlinarith
    have hs_ub : s ≤ 25 / 10 / Real.sqrt m := by
      have hM_ge : m ≤ (M : ℝ) := by linarith
      have hquad : 45 / 100 * m * s ^ 2 - s ≤ 2 := by nlinarith [sq_nonneg s]
      have hsm_s : Real.sqrt m * s ≤ 25 / 10 := by
        by_contra hgt
        push Not at hgt
        have h1' : (25 / 10 : ℝ) ^ 2 < (Real.sqrt m * s) ^ 2 := by nlinarith
        have hid : (Real.sqrt m * s) ^ 2 = m * s ^ 2 := by rw [mul_pow, hsm_sq]
        rw [hid] at h1'
        nlinarith
      rw [le_div_iff₀ hsm_pos]
      linarith
    have htan := tan_le_of_small hs0 (by linarith)
    have hcoef : 8 / 7 * (25 / 10 / Real.sqrt m) ≤ 3 / Real.sqrt m := by
      rw [le_div_iff₀ hsm_pos]
      field_simp
      norm_num
    linarith
  exact ⟨M, s, rfl, hs_pos, hs14, hfs, hs_lo, hs_hi⟩

private lemma sum_range_cast (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private def packTiltedRow (x₀ y₀ θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) : (m : ℕ) →
    {P : Packing {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + (m : ℝ) * cos θ + sin θ ∧
        y₀ + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ y₀ + p.1 * tan θ + 1 / cos θ ∧
        p.1 * cos θ + p.2 * sin θ ≤ x₀ / cos θ + y₀ * sin θ + sin θ / cos θ + (m : ℝ)} //
      P.n = m}
  | 0 => ⟨Packing.empty _, rfl⟩
  | m + 1 =>
    let ⟨P, hP⟩ := packTiltedRow x₀ y₀ θ hθ0 hθ1 m
    let baseDot := x₀ / cos θ + y₀ * sin θ + sin θ / cos θ
    let cx := x₀ + (cos θ + sin θ) / 2 + (m : ℝ) * cos θ
    let cy := y₀ + cx * tan θ + 1 / (2 * cos θ)
    have hc_pos : 0 < cos θ := by
      have := cos_pos_of_small θ (by rw [abs_of_nonneg hθ0]; linarith)
      linarith
    have hs_nn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.two_le_pi])
    let Q : Packing {p | x₀ ≤ p.1 ∧ p.1 ≤ x₀ + ((m : ℝ) + 1) * cos θ + sin θ ∧
        y₀ + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ y₀ + p.1 * tan θ + 1 / cos θ ∧
        baseDot + (m : ℝ) ≤ p.1 * cos θ + p.2 * sin θ ∧
        p.1 * cos θ + p.2 * sin θ ≤ baseDot + ((m : ℝ) + 1)} :=
      { n := 1
        c := fun _ => (cx, cy)
        θ := fun _ => θ
        inR := by
          rintro _ p ⟨u, v, hu, hv, rfl⟩
          rw [abs_le] at hu hv
          unfold place
          have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h1 : x₀ ≤ cx + u * cos θ - v * sin θ := by
            dsimp only [cx]; nlinarith
          have h2 : cx + u * cos θ - v * sin θ ≤ x₀ + ((m : ℝ) + 1) * cos θ + sin θ := by
            dsimp only [cx]; nlinarith
          have hsc := sin_sq_add_cos_sq θ
          have hne : cos θ ≠ 0 := ne_of_gt hc_pos
          have hline : (cy + u * sin θ + v * cos θ) - (cx + u * cos θ - v * sin θ) * tan θ =
              y₀ + (v + 1 / 2) / cos θ := by
            dsimp only [cy]
            rw [tan_eq_sin_div_cos]
            have hv1 : v * cos θ + v * sin θ * (sin θ / cos θ) = v / cos θ := by
              rw [eq_div_iff hne]
              calc
                (v * cos θ + v * sin θ * (sin θ / cos θ)) * cos θ
                    = v * cos θ ^ 2 + v * sin θ * (sin θ / cos θ * cos θ) := by ring
                _ = v * (sin θ ^ 2 + cos θ ^ 2) := by rw [div_mul_cancel₀ _ hne]; ring
                _ = v := by rw [hsc, mul_one]
            have hhalf : 1 / (2 * cos θ) + v / cos θ = (v + 1 / 2) / cos θ := by
              field_simp [hne]; ring
            have hcancel : u * sin θ - u * cos θ * (sin θ / cos θ) = 0 := by
              field_simp [hne]; ring
            linarith
          have h3 : y₀ + (cx + u * cos θ - v * sin θ) * tan θ ≤ cy + u * sin θ + v * cos θ := by
            have : 0 ≤ (v + 1 / 2) / cos θ := div_nonneg (by linarith) (le_of_lt hc_pos)
            linarith
          have h4 : cy + u * sin θ + v * cos θ ≤
              y₀ + (cx + u * cos θ - v * sin θ) * tan θ + 1 / cos θ := by
            have : (v + 1 / 2) / cos θ ≤ 1 / cos θ :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hc_pos)
            linarith
          have hdot : (cx + u * cos θ - v * sin θ) * cos θ +
              (cy + u * sin θ + v * cos θ) * sin θ = baseDot + (m : ℝ) + (u + 1 / 2) := by
            have hcx : cx * cos θ + cx * tan θ * sin θ = cx / cos θ := by
              rw [tan_eq_sin_div_cos, eq_div_iff hne]
              calc
                (cx * cos θ + cx * (sin θ / cos θ) * sin θ) * cos θ
                    = cx * cos θ ^ 2 + cx * sin θ * (sin θ / cos θ * cos θ) := by ring
                _ = cx * (sin θ ^ 2 + cos θ ^ 2) := by rw [div_mul_cancel₀ _ hne]; ring
                _ = cx := by rw [hsc, mul_one]
            have hcx2 : cx / cos θ = x₀ / cos θ + 1 / 2 + sin θ / (2 * cos θ) + (m : ℝ) := by
              dsimp only [cx]; field_simp [hne]; ring
            have hu_sc : u * cos θ * cos θ + u * sin θ * sin θ = u := by
              calc
                u * cos θ * cos θ + u * sin θ * sin θ = u * (sin θ ^ 2 + cos θ ^ 2) := by ring
                _ = u := by rw [hsc, mul_one]
            have hhalf : 1 / (2 * cos θ) * sin θ + sin θ / (2 * cos θ) = sin θ / cos θ := by
              field_simp [hne]; ring
            dsimp only [baseDot, cy]
            linarith
          exact ⟨h1, h2, h3, h4, by linarith, by linarith⟩
        disj := fun i j hij => (hij (Subsingleton.elim i j)).elim }
    let U := P.unionSep Q (cos θ) (sin θ) (baseDot + (m : ℝ)) (Or.inl (ne_of_gt hc_pos))
      (fun p hp => by
        dsimp only [baseDot]
        have := hp.2.2.2.2
        linarith)
      (fun p hp => by linarith [hp.2.2.2.2.1])
    ⟨U.mono (by
      rintro p (hp | hp)
      · refine ⟨hp.1, ?_, hp.2.2.1, hp.2.2.2.1, ?_⟩
        · push_cast; linarith [hp.2.1]
        · push_cast; linarith [hp.2.2.2.2]
      · refine ⟨hp.1, ?_, hp.2.2.1, hp.2.2.2.1, ?_⟩
        · push_cast; linarith [hp.2.1]
        · push_cast; dsimp only [baseDot] at hp; linarith [hp.2.2.2.2.2]),
      by simp only [U, Q, Packing.mono, Packing.unionSep, Packing.unionDisj, hP]⟩

private def packParallelogram (M : ℕ) (s W₀ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) : (P : ℕ) →
    {Q : Packing {p | 0 ≤ p.1 ∧ p.1 ≤ (M : ℝ) * cos s + sin s ∧
        W₀ + p.1 * tan s ≤ p.2 ∧ p.2 ≤ W₀ + (P : ℝ) / cos s + p.1 * tan s} // Q.n = P * M}
  | 0 => ⟨Packing.empty _, by simp [Packing.empty]⟩
  | P + 1 =>
    let ⟨Q₁, hQ₁⟩ := packParallelogram M s W₀ hs0 hs1 P
    let ⟨Q₂, hQ₂⟩ := packTiltedRow 0 (W₀ + (P : ℝ) / cos s) s hs0 hs1 M
    have hc_pos : 0 < cos s := by
      have := cos_pos_of_small s (by rw [abs_of_nonneg hs0]; linarith)
      linarith
    let U := Q₁.unionSep Q₂ (-tan s) 1 (W₀ + (P : ℝ) / cos s) (Or.inr one_ne_zero)
      (fun p hp => by linarith [hp.2.2.2])
      (fun p hp => by linarith [hp.2.2.1])
    ⟨U.mono (by
      rintro p (hp | hp)
      · refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
        have hpos : 0 < 1 / cos s := one_div_pos.mpr hc_pos
        have hstep : ((P + 1 : ℕ) : ℝ) / cos s = (P : ℝ) / cos s + 1 / cos s := by
          push_cast; ring
        rw [hstep]; linarith [hp.2.2.2]
      · refine ⟨hp.1, by linarith [hp.2.1], ?_, ?_⟩
        · have hnn : 0 ≤ (P : ℝ) / cos s := div_nonneg (Nat.cast_nonneg P) (le_of_lt hc_pos)
          linarith [hp.2.2.1]
        · have hstep : ((P + 1 : ℕ) : ℝ) / cos s = (P : ℝ) / cos s + 1 / cos s := by
            push_cast; ring
          rw [hstep]; linarith [hp.2.2.2.1]),
      by
        simp only [U, Packing.mono, Packing.unionSep, Packing.unionDisj, hQ₁, hQ₂]
        ring⟩

private def quadD2 (θ s : ℝ) : ℝ := sin s / cos (θ + s)

private def quadIVal (θ s : ℝ) (j : ℕ) : ℕ :=
  ⌈(j : ℝ) * (1 - cos θ) / quadD2 θ s⌉₊

private def quadR (θ s : ℝ) (m : ℕ) : ℕ :=
  quadIVal θ s (m - 1) + 1

private def quadTanNext (θ s : ℝ) : ℝ :=
  tan θ + ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1)

private def quadYNext (Y x_off θ s : ℝ) (m : ℕ) : ℝ :=
  Y + (quadR θ s m : ℝ) + (x_off + 1) * tan θ +
    (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1)

private lemma quadIVal_mono {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 < s) (hθs : θ + s ≤ 1 / 4) :
    Monotone (quadIVal θ s) := by
  intro a b hab
  unfold quadIVal quadD2
  have hc_pos : 0 < cos (θ + s) := by
    have := cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have hd2_pos : 0 < sin s / cos (θ + s) := div_pos hs_pos hc_pos
  have h1c : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  apply Nat.ceil_mono
  have habr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habr h1c) (le_of_lt hd2_pos)

private def quadCStart (θ s : ℝ) (m r : ℕ) : ℕ :=
  ((Finset.range (m - 1)).filter (fun c => quadIVal θ s (c + 1) ≤ r)).card

private lemma quadCStart_le (θ s : ℝ) (m r : ℕ) : quadCStart θ s m r ≤ m - 1 := by
  unfold quadCStart
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma quadCStart_iff {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 < s) (hθs : θ + s ≤ 1 / 4)
    (m r c : ℕ) (hc : c < m - 1) :
    c < quadCStart θ s m r ↔ quadIVal θ s (c + 1) ≤ r := by
  have hmono := quadIVal_mono hθ0 hs0 hθs
  set S := (Finset.range (m - 1)).filter (fun j => quadIVal θ s (j + 1) ≤ r)
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rcases Finset.mem_filter.mp hb with ⟨hbr, hbi⟩
    rw [Finset.mem_range] at hbr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      le_trans (hmono (by omega)) hbi⟩
  have hS_eq : S = Finset.range S.card := by
    have hsub : ∀ x ∈ S, x < S.card := by
      intro x hx
      have hsub1 : Finset.range (x + 1) ⊆ S := by
        intro y hy
        exact hdown y x (by rw [Finset.mem_range] at hy; omega) hx
      have hcard := Finset.card_le_card hsub1
      rw [Finset.card_range] at hcard
      omega
    exact Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_range.mpr (hsub x hx)) (by simp)
  change c < S.card ↔ quadIVal θ s (c + 1) ≤ r
  rw [← Finset.mem_range, ← hS_eq, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

private def packQuadSRows (Y x_off θ s : ℝ) (m : ℕ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) : (k : ℕ) →
    {P : Packing {p | ∃ r < k,
        x_off + (quadCStart θ s m r : ℝ) * cos θ + (r : ℝ) * quadD2 θ s ≤ p.1 ∧
        p.1 ≤ x_off + (m : ℝ) * cos θ + sin θ + (r : ℝ) * quadD2 θ s ∧
        Y + p.1 * tan θ + (r : ℝ) / cos θ ≤ p.2 ∧
        p.2 ≤ Y + p.1 * tan θ + ((r : ℝ) + 1) / cos θ} //
      P.n = ∑ r ∈ Finset.range k, (m - quadCStart θ s m r) ∧
      ∀ i, ∃ r < k, ∀ p, InSquare (P.c i) (P.θ i) p →
        x_off + (quadCStart θ s m r : ℝ) * cos θ + (r : ℝ) * quadD2 θ s ≤ p.1 ∧
        p.1 ≤ x_off + (m : ℝ) * cos θ + sin θ + (r : ℝ) * quadD2 θ s ∧
        Y + p.1 * tan θ + (r : ℝ) / cos θ ≤ p.2 ∧
        p.2 ≤ Y + p.1 * tan θ + ((r : ℝ) + 1) / cos θ}
  | 0 => ⟨Packing.empty _, by simp [Packing.empty], fun i => Fin.elim0 i⟩
  | k + 1 =>
    let ⟨P, hP, hProw⟩ := packQuadSRows Y x_off θ s m hθ0 hθ1 k
    let cs := quadCStart θ s m k
    let xStart := x_off + (cs : ℝ) * cos θ + (k : ℝ) * quadD2 θ s
    let yStart := Y + (k : ℝ) / cos θ
    let ⟨Q, hQ⟩ := packTiltedRow xStart yStart θ hθ0 hθ1 (m - cs)
    let U := P.unionSep Q (-tan θ) 1 (Y + (k : ℝ) / cos θ) (Or.inr one_ne_zero)
      (fun p ⟨r, hr, _, _, _, hpy⟩ => by
        have hc_pos : 0 < cos θ := by
          have := cos_pos_of_small θ (by rw [abs_of_nonneg hθ0]; linarith)
          linarith
        have hrk : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ k)
        have hdiv : ((r : ℝ) + 1) / cos θ ≤ (k : ℝ) / cos θ :=
          div_le_div_of_nonneg_right hrk (le_of_lt hc_pos)
        linarith)
      (fun p hp => by dsimp only [yStart] at hp; linarith [hp.2.2.1])
    have hQspec : ∀ i₂ p, InSquare (Q.c i₂) (Q.θ i₂) p →
        x_off + (cs : ℝ) * cos θ + (k : ℝ) * quadD2 θ s ≤ p.1 ∧
        p.1 ≤ x_off + (m : ℝ) * cos θ + sin θ + (k : ℝ) * quadD2 θ s ∧
        Y + p.1 * tan θ + (k : ℝ) / cos θ ≤ p.2 ∧
        p.2 ≤ Y + p.1 * tan θ + ((k : ℝ) + 1) / cos θ := by
      intro i₂ p hp'
      have hp := Q.inR i₂ p hp'
      have hcs_le : cs ≤ m := le_trans (quadCStart_le θ s m k) (Nat.sub_le m 1)
      have hcast : ((m - cs : ℕ) : ℝ) = (m : ℝ) - (cs : ℝ) := Nat.cast_sub hcs_le
      refine ⟨hp.1, ?_, ?_, ?_⟩
      · dsimp only [xStart] at hp; rw [hcast] at hp; linarith [hp.2.1]
      · dsimp only [yStart] at hp; linarith [hp.2.2.1]
      · dsimp only [yStart] at hp
        have : (k : ℝ) / cos θ + 1 / cos θ = ((k : ℝ) + 1) / cos θ := by ring
        linarith [hp.2.2.2.1]
    ⟨U.mono (by
      rintro p (⟨r, hr, h1, h2, h3, h4⟩ | hp)
      · exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2, h3, h4⟩
      · have hcs_le : cs ≤ m := le_trans (quadCStart_le θ s m k) (Nat.sub_le m 1)
        have hcast : ((m - cs : ℕ) : ℝ) = (m : ℝ) - (cs : ℝ) := Nat.cast_sub hcs_le
        refine ⟨k, Nat.lt_succ_self k, hp.1, ?_, ?_, ?_⟩
        · dsimp only [xStart] at hp; rw [hcast] at hp; linarith [hp.2.1]
        · dsimp only [yStart] at hp; linarith [hp.2.2.1]
        · dsimp only [yStart] at hp
          have : (k : ℝ) / cos θ + 1 / cos θ = ((k : ℝ) + 1) / cos θ := by ring
          linarith [hp.2.2.2.1]),
      by
        simp only [U, Packing.mono, Packing.unionSep, Packing.unionDisj, hP, hQ,
          Finset.sum_range_succ, cs],
      by
        intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · rcases hProw i₁ with ⟨r, hr, hrow⟩
          exact ⟨r, Nat.lt_succ_of_lt hr, fun p hp =>
            hrow p (by simpa [U, Packing.unionSep, Packing.unionDisj, Packing.mono] using hp)⟩
        · exact ⟨k, Nat.lt_succ_self k, fun p hp =>
            hQspec i₂ p (by simpa [U, Packing.unionSep, Packing.unionDisj, Packing.mono] using hp)⟩⟩

private def TrapSlice (W₀ s Y θ YEnd tanNext : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ YEnd + p.1 * tanNext}

private lemma sum_quad_counts {θ s : ℝ} (hθ0 : 0 ≤ θ) (hs0 : 0 < s) (hθs : θ + s ≤ 1 / 4)
    {m : ℕ} (hm : 2 ≤ m) (g : ℕ) :
    (∑ r ∈ Finset.range (quadR θ s m - 1), (m - quadCStart θ s m r)) +
    (∑ c ∈ Finset.range (m - 1), (quadR θ s m - quadIVal θ s (c + 1) + g)) =
    m * quadR θ s m - 1 + g * (m - 1) := by
  have hmono := quadIVal_mono hθ0 hs0 hθs
  set R := quadR θ s m with hR_def
  have hS_sum : ∑ r ∈ Finset.range (R - 1), (m - quadCStart θ s m r) =
      (R - 1) + ∑ c ∈ Finset.range (m - 1), quadIVal θ s (c + 1) := by
    have hsplit : ∀ r ∈ Finset.range (R - 1),
        m - quadCStart θ s m r = 1 + ((m - 1) - quadCStart θ s m r) := by
      intro r _
      have hle := quadCStart_le θ s m r
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    congr 1
    have hcard_comp : ∀ r ∈ Finset.range (R - 1),
        (m - 1) - quadCStart θ s m r =
        ((Finset.range (m - 1)).filter (fun c => r < quadIVal θ s (c + 1))).card := by
      intro r _
      unfold quadCStart
      have htot : ((Finset.range (m - 1)).filter (fun c => quadIVal θ s (c + 1) ≤ r)).card +
          ((Finset.range (m - 1)).filter (fun c => r < quadIVal θ s (c + 1))).card = m - 1 := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : (Finset.range (m - 1)).filter (fun c => quadIVal θ s (c + 1) ≤ r) ∪
              (Finset.range (m - 1)).filter (fun c => r < quadIVal θ s (c + 1)) =
              Finset.range (m - 1) := by
            ext c
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
            omega
          rw [hun, Finset.card_range]
        · rw [Finset.disjoint_filter]
          intro c _ h1 h2; omega
      omega
    rw [Finset.sum_congr rfl hcard_comp]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    have hle : quadIVal θ s (c + 1) ≤ R - 1 := by
      have : quadIVal θ s (c + 1) ≤ quadIVal θ s (m - 1) := hmono (by omega)
      rw [hR_def, quadR]; omega
    rw [← Finset.card_filter]
    have heq : (Finset.range (R - 1)).filter (fun r => r < quadIVal θ s (c + 1)) =
        Finset.range (quadIVal θ s (c + 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [heq, Finset.card_range]
  rw [hS_sum]
  have hcombine : (∑ c ∈ Finset.range (m - 1), quadIVal θ s (c + 1)) +
      (∑ c ∈ Finset.range (m - 1), (R - quadIVal θ s (c + 1) + g)) =
      (m - 1) * (R + g) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ c ∈ Finset.range (m - 1),
        quadIVal θ s (c + 1) + (R - quadIVal θ s (c + 1) + g) = R + g := by
      intro c hc
      rw [Finset.mem_range] at hc
      have hle : quadIVal θ s (c + 1) ≤ R := by
        have : quadIVal θ s (c + 1) ≤ quadIVal θ s (m - 1) := hmono (by omega)
        rw [hR_def, quadR]; omega
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hR_pos : 1 ≤ R := by rw [hR_def, quadR]; omega
  have hm1 : 1 ≤ m := by omega
  have halg : (R - 1) + (m - 1) * (R + g) = m * R - 1 + g * (m - 1) := by
    zify [hm1, hR_pos, (by nlinarith : 1 ≤ m * R)]
    ring
  omega

private lemma quad_S_mem_slice {W₀ s Y θ x_off : ℝ} {m g : ℕ}
    (hs0 : 0 < s) (hθ0 : 0 < θ) (hθs : θ + s ≤ 1 / 4)
    (hx0 : 0 ≤ x_off)
    (hfit' : (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) - Y * tan s ≤ W₀)
    {p : ℝ × ℝ} {r : ℕ} (hr : r < quadR θ s m - 1)
    (h1 : x_off + (quadCStart θ s m r : ℝ) * cos θ + (r : ℝ) * quadD2 θ s ≤ p.1)
    (h2 : p.1 ≤ x_off + (m : ℝ) * cos θ + sin θ + (r : ℝ) * quadD2 θ s)
    (h3 : Y + p.1 * tan θ + (r : ℝ) / cos θ ≤ p.2)
    (h4 : p.2 ≤ Y + p.1 * tan θ + ((r : ℝ) + 1) / cos θ) :
    p ∈ TrapSlice W₀ s Y θ (quadYNext Y x_off θ s m + (g : ℝ)) (quadTanNext θ s) := by
  have hθ_nn : 0 ≤ θ := le_of_lt hθ0
  have hcθ_pos : 0 < cos θ := by
    have := cos_pos_of_small θ (by rw [abs_of_nonneg hθ_nn]; linarith); linarith
  have hcs_pos : 0 < cos s := by
    have := cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith); linarith
  have hcθs_pos : 0 < cos (θ + s) := by
    have := cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith); linarith
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have htanθ_pos : 0 < tan θ := by rw [tan_eq_sin_div_cos]; exact div_pos hsinθ_pos hcθ_pos
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
    have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith
  have h1sub_eq : 1 - tan θ * tan s = cos (θ + s) / (cos θ * cos s) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_add]
    field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
  have h1sub_pos : 0 < 1 - tan θ * tan s := by
    rw [h1sub_eq]; exact div_pos hcθs_pos (mul_pos hcθ_pos hcs_pos)
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hp1_nn : 0 ≤ p.1 := by
    have : 0 ≤ (quadCStart θ s m r : ℝ) * cos θ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hcθ_pos)
    have : 0 ≤ (r : ℝ) * quadD2 θ s := mul_nonneg hr_nn (le_of_lt hd2_pos)
    linarith
  have hp_right : p.1 ≤ W₀ + p.2 * tan s := by
    have h2m : p.1 * (1 - tan θ * tan s) ≤
        (x_off + (m : ℝ) * cos θ + sin θ + (r : ℝ) * quadD2 θ s) * (1 - tan θ * tan s) :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt h1sub_pos)
    have h3m : (Y + p.1 * tan θ + (r : ℝ) / cos θ) * tan s ≤ p.2 * tan s :=
      mul_le_mul_of_nonneg_right h3 (le_of_lt htans_pos)
    have hcancel : quadD2 θ s * (1 - tan θ * tan s) = tan s / cos θ := by
      unfold quadD2
      rw [h1sub_eq, tan_eq_sin_div_cos]
      field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos, ne_of_gt hcθs_pos]
    have hrm : (r : ℝ) * quadD2 θ s * (1 - tan θ * tan s) = (r : ℝ) / cos θ * tan s := by
      rw [mul_assoc, hcancel]; ring
    linarith
  have hp_top : Y + p.1 * tan θ ≤ p.2 := by
    have : 0 ≤ (r : ℝ) / cos θ := div_nonneg hr_nn (le_of_lt hcθ_pos)
    linarith
  have hp_bot : p.2 ≤ (quadYNext Y x_off θ s m + (g : ℝ)) + p.1 * quadTanNext θ s := by
    have hmono := quadIVal_mono hθ_nn hs0 hθs
    let kr : ℕ := min (quadCStart θ s m r + 1) (m - 1)
    have hkr_le : kr ≤ m - 1 := min_le_right _ _
    have hr_lt_kr : r < quadIVal θ s kr := by
      by_cases hcm : quadCStart θ s m r < m - 1
      · have hkeq : kr = quadCStart θ s m r + 1 := min_eq_left (by omega)
        rw [hkeq]
        by_contra hle
        push Not at hle
        have := (quadCStart_iff hθ_nn hs0 hθs m r (quadCStart θ s m r) hcm).mpr hle
        omega
      · have hcs_eq : quadCStart θ s m r = m - 1 :=
          le_antisymm (quadCStart_le θ s m r) (by omega)
        have hkeq : kr = m - 1 := by dsimp only [kr]; omega
        rw [hkeq]
        unfold quadR at hr; omega
    have hcs_ge_kr : (kr : ℝ) - 1 ≤ (quadCStart θ s m r : ℝ) := by
      have : kr ≤ quadCStart θ s m r + 1 := min_le_left _ _
      have : (kr : ℝ) ≤ (quadCStart θ s m r : ℝ) + 1 := by exact_mod_cast this
      linarith
    set δ : ℝ := (quadIVal θ s kr : ℝ) - 1 - (r : ℝ)
    have hδ_nn : 0 ≤ δ := by
      have : (r : ℝ) + 1 ≤ (quadIVal θ s kr : ℝ) := by
        exact_mod_cast (by omega : r + 1 ≤ quadIVal θ s kr)
      dsimp only [δ]; linarith
    have hi_lb : (kr : ℝ) * (1 - cos θ) ≤ (quadIVal θ s kr : ℝ) * quadD2 θ s := by
      have : (kr : ℝ) * (1 - cos θ) / quadD2 θ s ≤ (quadIVal θ s kr : ℝ) := by
        unfold quadIVal; exact Nat.le_ceil _
      exact (div_le_iff₀ hd2_pos).mp this
    have hi_ub : (quadIVal θ s kr : ℝ) ≤ (kr : ℝ) * (1 - cos θ) / quadD2 θ s + 1 := by
      unfold quadIVal
      have hnn : 0 ≤ (kr : ℝ) * (1 - cos θ) / quadD2 θ s :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg kr) h1c_nn) (le_of_lt hd2_pos)
      exact le_of_lt (Nat.ceil_lt_add_one hnn)
    have hp1_lb : (kr : ℝ) - 1 - (1 + δ) * quadD2 θ s ≤ p.1 := by
      have h1' : ((kr : ℝ) - 1) * cos θ ≤ (quadCStart θ s m r : ℝ) * cos θ :=
        mul_le_mul_of_nonneg_right hcs_ge_kr (le_of_lt hcθ_pos)
      have h2' : (r : ℝ) = (quadIVal θ s kr : ℝ) - 1 - δ := by dsimp only [δ]; ring
      have hc1 : cos θ ≤ 1 := cos_le_one θ
      have h3' : (kr : ℝ) - 1 ≤ ((kr : ℝ) - 1) * cos θ + (quadIVal θ s kr : ℝ) * quadD2 θ s := by
        linarith
      rw [h2'] at h1
      linarith
    have hcoef_lb : -(1 - cos θ) ≤
        1 + (1 - cos θ) / quadD2 θ s + p.1 * ((1 - cos θ) / quadD2 θ s) - ((r : ℝ) + 1) := by
      have hmul : ((kr : ℝ) - 1 - (1 + δ) * quadD2 θ s) * ((1 - cos θ) / quadD2 θ s) ≤
          p.1 * ((1 - cos θ) / quadD2 θ s) :=
        mul_le_mul_of_nonneg_right hp1_lb (div_nonneg h1c_nn (le_of_lt hd2_pos))
      have hd2_ne : quadD2 θ s ≠ 0 := ne_of_gt hd2_pos
      have hid : ((kr : ℝ) - 1 - (1 + δ) * quadD2 θ s) * ((1 - cos θ) / quadD2 θ s) =
          (kr : ℝ) * (1 - cos θ) / quadD2 θ s - (1 - cos θ) / quadD2 θ s -
          (1 + δ) * (1 - cos θ) := by
        field_simp [hd2_ne]
      have hr_eq : (r : ℝ) + 1 = (quadIVal θ s kr : ℝ) - δ := by dsimp only [δ]; ring
      have hδ_cos : 0 ≤ δ * cos θ := mul_nonneg hδ_nn (le_of_lt hcθ_pos)
      linarith
    have hprod_ge : -(1 - cos θ) * (1 / cos θ - 1) ≤
        (1 + (1 - cos θ) / quadD2 θ s + p.1 * ((1 - cos θ) / quadD2 θ s) - ((r : ℝ) + 1)) *
        (1 / cos θ - 1) :=
      mul_le_mul_of_nonneg_right hcoef_lb hsec_nn
    have hsmall : (1 - cos θ) * (1 / cos θ - 1) ≤ 1 := by
      have h1' := one_sub_cos_mul_sec_sub_one_le hcθ_pos
      have htan1 : tan θ ≤ 1 := by
        have := tan_le_of_small hθ_nn (by linarith); linarith
      have htan4 : tan θ ^ 4 ≤ 1 := by
        have h2' : tan θ ^ 2 ≤ 1 := by nlinarith only [htanθ_pos, htan1]
        nlinarith only [h2', sq_nonneg (tan θ)]
      linarith
    have hR_gap : 1 ≤ (quadR θ s m : ℝ) - ((r : ℝ) + 1) := by
      have : (r : ℝ) + 2 ≤ (quadR θ s m : ℝ) := by
        exact_mod_cast (by omega : r + 2 ≤ quadR θ s m)
      linarith
    have hgnn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    have hx1tan : 0 ≤ (x_off + 1) * tan θ := mul_nonneg (by linarith) (le_of_lt htanθ_pos)
    have hdiv_split : ((r : ℝ) + 1) / cos θ = ((r : ℝ) + 1) + ((r : ℝ) + 1) * (1 / cos θ - 1) := by
      ring
    unfold quadYNext quadTanNext
    linarith
  exact ⟨hp1_nn, hp_right, hp_top, hp_bot⟩

private lemma quad_T_mem_slice {W₀ s Y θ x_off : ℝ} {m g : ℕ}
    (hs0 : 0 < s) (hθ0 : 0 < θ) (hθs : θ + s ≤ 1 / 4)
    (hx0 : 0 ≤ x_off)
    (hfit' : (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) - Y * tan s ≤ W₀)
    {p : ℝ × ℝ} {c : ℕ} (hc : c < m - 1)
    (h1 : x_off + (c : ℝ) ≤ p.1) (h2 : p.1 ≤ x_off + (c : ℝ) + 1)
    (h3 : Y + (x_off + (c : ℝ) + 1) * tan θ + (quadIVal θ s (c + 1) : ℝ) / cos θ ≤ p.2)
    (h4 : p.2 ≤ Y + (x_off + (c : ℝ) + 1) * tan θ + (quadIVal θ s (c + 1) : ℝ) / cos θ +
      ((quadR θ s m - quadIVal θ s (c + 1) + g : ℕ) : ℝ)) :
    p ∈ TrapSlice W₀ s Y θ (quadYNext Y x_off θ s m + (g : ℝ)) (quadTanNext θ s) := by
  have hθ_nn : 0 ≤ θ := le_of_lt hθ0
  have hcθ_pos : 0 < cos θ := by
    have := cos_pos_of_small θ (by rw [abs_of_nonneg hθ_nn]; linarith); linarith
  have hcs_pos : 0 < cos s := by
    have := cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith); linarith
  have hcθs_pos : 0 < cos (θ + s) := by
    have := cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith); linarith
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have htanθ_pos : 0 < tan θ := by rw [tan_eq_sin_div_cos]; exact div_pos hsinθ_pos hcθ_pos
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
    have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith
  have h1sub_eq : 1 - tan θ * tan s = cos (θ + s) / (cos θ * cos s) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_add]
    field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
  have h1sub_pos : 0 < 1 - tan θ * tan s := by
    rw [h1sub_eq]; exact div_pos hcθs_pos (mul_pos hcθ_pos hcs_pos)
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hp1_nn : 0 ≤ p.1 := by linarith
  have hp_right : p.1 ≤ W₀ + p.2 * tan s := by
    have hiceil : ((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s ≤ (quadIVal θ s (c + 1) : ℝ) := by
      unfold quadIVal; push_cast; exact Nat.le_ceil _
    have hcancel : tan s / (cos θ * quadD2 θ s) = 1 - tan θ * tan s := by
      unfold quadD2
      rw [h1sub_eq, tan_eq_sin_div_cos]
      field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos, ne_of_gt hcθs_pos, ne_of_gt hs_pos]
    have hi_ts : ((c : ℝ) + 1) * (1 - cos θ) * (1 - tan θ * tan s) ≤
        (quadIVal θ s (c + 1) : ℝ) / cos θ * tan s := by
      have hmul := mul_le_mul_of_nonneg_right hiceil
        (div_nonneg (le_of_lt htans_pos) (le_of_lt hcθ_pos))
      have hid1 : ((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s * (tan s / cos θ) =
          ((c : ℝ) + 1) * (1 - cos θ) * (tan s / (cos θ * quadD2 θ s)) := by ring
      have hid2 : (quadIVal θ s (c + 1) : ℝ) * (tan s / cos θ) =
          (quadIVal θ s (c + 1) : ℝ) / cos θ * tan s := by ring
      rw [hid1, hid2, hcancel] at hmul
      exact hmul
    have hcm : (c : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ m)
    have hcm_cos : ((c : ℝ) + 1) * cos θ ≤ (m : ℝ) * cos θ + sin θ := by
      have := mul_le_mul_of_nonneg_right hcm (le_of_lt hcθ_pos)
      linarith
    have h3m : (Y + (x_off + (c : ℝ) + 1) * tan θ +
        (quadIVal θ s (c + 1) : ℝ) / cos θ) * tan s ≤ p.2 * tan s :=
      mul_le_mul_of_nonneg_right h3 (le_of_lt htans_pos)
    have hcm_prod : (x_off + ((c : ℝ) + 1) * cos θ) * (1 - tan θ * tan s) ≤
        (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h1sub_pos)
    linarith
  have hp_top : Y + p.1 * tan θ ≤ p.2 := by
    have h2m : p.1 * tan θ ≤ (x_off + (c : ℝ) + 1) * tan θ :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt htanθ_pos)
    have hi_nn : 0 ≤ (quadIVal θ s (c + 1) : ℝ) / cos θ :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hcθ_pos)
    linarith
  have hp_bot : p.2 ≤ (quadYNext Y x_off θ s m + (g : ℝ)) + p.1 * quadTanNext θ s := by
    have hmono := quadIVal_mono hθ_nn hs0 hθs
    have hi_le_R : quadIVal θ s (c + 1) ≤ quadR θ s m := by
      have := hmono (by omega : c + 1 ≤ m - 1)
      unfold quadR; omega
    have hhT_cast : ((quadR θ s m - quadIVal θ s (c + 1) + g : ℕ) : ℝ) =
        (quadR θ s m : ℝ) - (quadIVal θ s (c + 1) : ℝ) + (g : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hi_le_R]
    have hi_ub : (quadIVal θ s (c + 1) : ℝ) ≤ ((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s + 1 := by
      unfold quadIVal
      have hnn : 0 ≤ ((c + 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1c_nn) (le_of_lt hd2_pos)
      calc
        (⌈((c + 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s⌉₊ : ℝ) ≤
            ((c + 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s + 1 := le_of_lt (Nat.ceil_lt_add_one hnn)
        _ = ((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s + 1 := by push_cast; ring
    have hc_le_p1 : (c : ℝ) ≤ p.1 := by linarith
    have htan_nn : 0 ≤ quadTanNext θ s := by
      unfold quadTanNext
      have : 0 ≤ ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) :=
        mul_nonneg (div_nonneg h1c_nn (le_of_lt hd2_pos)) hsec_nn
      linarith
    have hcp_tan : (c : ℝ) * quadTanNext θ s ≤ p.1 * quadTanNext θ s :=
      mul_le_mul_of_nonneg_right hc_le_p1 htan_nn
    have hmul := mul_le_mul_of_nonneg_right hi_ub hsec_nn
    rw [hhT_cast] at h4
    unfold quadYNext quadTanNext at hcp_tan ⊢
    have hdiv : (quadIVal θ s (c + 1) : ℝ) / cos θ - (quadIVal θ s (c + 1) : ℝ) =
        (quadIVal θ s (c + 1) : ℝ) * (1 / cos θ - 1) := by ring
    have hid : (((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s + 1) * (1 / cos θ - 1) =
        (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) +
        (c : ℝ) * (((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1)) := by ring
    linarith
  exact ⟨hp1_nn, hp_right, hp_top, hp_bot⟩

private def packQuadWithGap (W₀ s Y θ x_off : ℝ) (m g : ℕ)
    (hs0 : 0 < s) (hθ0 : 0 < θ) (hθs : θ + s ≤ 1 / 4)
    (hm : 2 ≤ m) (hx0 : 0 ≤ x_off)
    (hfit : x_off / cos θ + (m : ℝ) + tan θ ≤ (W₀ + Y * tan s) * cos s / cos (θ + s)) :
    {P : Packing (TrapSlice W₀ s Y θ (quadYNext Y x_off θ s m + (g : ℝ)) (quadTanNext θ s)) //
      P.n = m * quadR θ s m - 1 + g * (m - 1)} := by
  have hθ_nn : 0 ≤ θ := le_of_lt hθ0
  have hθ1 : θ ≤ 1 / 4 := by linarith
  have hcθ_pos : 0 < cos θ := by
    have := cos_pos_of_small θ (by rw [abs_of_nonneg hθ_nn]; linarith); linarith
  have hcs_pos : 0 < cos s := by
    have := cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith); linarith
  have hcθs_pos : 0 < cos (θ + s) := by
    have := cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith); linarith
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have htanθ_pos : 0 < tan θ := by rw [tan_eq_sin_div_cos]; exact div_pos hsinθ_pos hcθ_pos
  have h1sub_eq : 1 - tan θ * tan s = cos (θ + s) / (cos θ * cos s) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_add]
    field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
  have hfit' : (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) - Y * tan s ≤ W₀ := by
    rw [h1sub_eq]
    have h1 : (x_off / cos θ + (m : ℝ) + tan θ) * (cos (θ + s) / cos s) ≤ W₀ + Y * tan s := by
      have := (le_div_iff₀ hcθs_pos).mp hfit
      have hdiv : (x_off / cos θ + (m : ℝ) + tan θ) * (cos (θ + s) / cos s) =
          (x_off / cos θ + (m : ℝ) + tan θ) * cos (θ + s) / cos s := by ring
      rw [hdiv, div_le_iff₀ hcs_pos]
      linarith
    have hid : (x_off + (m : ℝ) * cos θ + sin θ) * (cos (θ + s) / (cos θ * cos s)) =
        (x_off / cos θ + (m : ℝ) + tan θ) * (cos (θ + s) / cos s) := by
      rw [tan_eq_sin_div_cos]; field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
    linarith
  obtain ⟨PS, hPS, hPSrow⟩ := packQuadSRows Y x_off θ s m hθ_nn hθ1 (quadR θ s m - 1)
  let yTop : ℕ → ℝ := fun c =>
    Y + (x_off + (c : ℝ) + 1) * tan θ + (quadIVal θ s (c + 1) : ℝ) / cos θ
  let hT : ℕ → ℕ := fun c => quadR θ s m - quadIVal θ s (c + 1) + g
  obtain ⟨PT, hPT, hPTcol⟩ := packStaircase x_off yTop hT (m - 1)
  have hST : ∀ i j p, ¬ (InInterior (PS.c i) (PS.θ i) p ∧ InInterior (PT.c j) (PT.θ j) p) := by
    intro i j p ⟨hpS, hpT⟩
    obtain ⟨r, hr, hrow⟩ := hPSrow i
    obtain ⟨c, hc, hcol⟩ := hPTcol j
    by_cases hlt : r < quadIVal θ s (c + 1)
    · have hS_le : ∀ q, InSquare (PS.c i) (PS.θ i) q →
          (-tan θ) * q.1 + 1 * q.2 ≤ Y + (quadIVal θ s (c + 1) : ℝ) / cos θ := by
        intro q hq
        have hq4 := (hrow q hq).2.2.2
        have hrc : ((r : ℝ) + 1) / cos θ ≤ (quadIVal θ s (c + 1) : ℝ) / cos θ :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : r + 1 ≤ quadIVal θ s (c + 1))) (le_of_lt hcθ_pos)
        linarith
      have hT_ge : ∀ q, InSquare (PT.c j) (PT.θ j) q →
          Y + (quadIVal θ s (c + 1) : ℝ) / cos θ ≤ (-tan θ) * q.1 + 1 * q.2 := by
        intro q hq
        have ⟨_, hqx, hqy, _⟩ := hcol q hq
        dsimp only [yTop] at hqy
        have hmul : q.1 * tan θ ≤ (x_off + (c : ℝ) + 1) * tan θ :=
          mul_le_mul_of_nonneg_right hqx (le_of_lt htanθ_pos)
        linarith
      have h1 := inInterior_lt_of_inSquare_le (Or.inr one_ne_zero) hS_le p hpS
      have h2 := inInterior_gt_of_inSquare_ge (Or.inr one_ne_zero) hT_ge p hpT
      linarith
    · push Not at hlt
      have hc_lt : c < quadCStart θ s m r := (quadCStart_iff hθ_nn hs0 hθs m r c hc).mpr hlt
      have hS_ge : ∀ q, InSquare (PS.c i) (PS.θ i) q →
          x_off + (c : ℝ) + 1 ≤ 1 * q.1 + 0 * q.2 := by
        intro q hq
        have hq1 := (hrow q hq).1
        have hcs_ge : ((c : ℝ) + 1) ≤ (quadCStart θ s m r : ℝ) := by
          exact_mod_cast (by omega : c + 1 ≤ quadCStart θ s m r)
        have hr_ge : (quadIVal θ s (c + 1) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hlt
        have hiceil : ((c : ℝ) + 1) * (1 - cos θ) / quadD2 θ s ≤ (quadIVal θ s (c + 1) : ℝ) := by
          unfold quadIVal; push_cast; exact Nat.le_ceil _
        have hmul_d2 : ((c : ℝ) + 1) * (1 - cos θ) ≤ (quadIVal θ s (c + 1) : ℝ) * quadD2 θ s :=
          (div_le_iff₀ hd2_pos).mp hiceil
        have hr_d2 : ((c : ℝ) + 1) * (1 - cos θ) ≤ (r : ℝ) * quadD2 θ s :=
          le_trans hmul_d2 (mul_le_mul_of_nonneg_right hr_ge (le_of_lt hd2_pos))
        have hcs_c : ((c : ℝ) + 1) * cos θ ≤ (quadCStart θ s m r : ℝ) * cos θ :=
          mul_le_mul_of_nonneg_right hcs_ge (le_of_lt hcθ_pos)
        linarith
      have hT_le : ∀ q, InSquare (PT.c j) (PT.θ j) q →
          1 * q.1 + 0 * q.2 ≤ x_off + (c : ℝ) + 1 := by
        intro q hq
        linarith [(hcol q hq).2.1]
      have h1 := inInterior_gt_of_inSquare_ge (Or.inl one_ne_zero) hS_ge p hpS
      have h2 := inInterior_lt_of_inSquare_le (Or.inl one_ne_zero) hT_le p hpT
      linarith
  let U := PS.unionDisj PT hST
  refine ⟨U.mono ?_, ?_⟩
  · rintro p (⟨r, hr, h1, h2, h3, h4⟩ | ⟨c, hc, h1, h2, h3, h4⟩)
    · exact quad_S_mem_slice hs0 hθ0 hθs hx0 hfit' hr h1 h2 h3 h4
    · exact quad_T_mem_slice hs0 hθ0 hθs hx0 hfit' hc h1 h2 h3 h4
  · simp only [U, Packing.mono, Packing.unionDisj, hPS, hPT]
    exact sum_quad_counts hθ_nn hs0 hθs hm g

private def areaBelow (W₀ s Y θ : ℝ) : ℝ :=
  W₀ * Y + Y ^ 2 * tan s / 2 +
    (W₀ + Y * tan s) ^ 2 * tan θ / (2 * (1 - tan θ * tan s))

private lemma areaBelow_mono_eq (W₀ s Y θ : ℝ)
    (h1sub : 1 - tan θ * tan s ≠ 0) :
    let xG := (W₀ + Y * tan s) / (1 - tan θ * tan s)
    let yG := Y + xG * tan θ
    areaBelow W₀ s Y θ = W₀ * yG + yG ^ 2 * tan s / 2 - xG * (yG - Y) / 2 := by
  intro xG yG
  unfold areaBelow
  dsimp only [yG, xG]
  have h1sub' : 1 - tan s * tan θ ≠ 0 := by rw [mul_comm]; exact h1sub
  field_simp [h1sub, h1sub']
  ring

private lemma q_pows {q : ℝ} (hq : 128 ≤ q) :
    128 ^ 2 ≤ q ^ 2 ∧ 128 ^ 3 ≤ q ^ 3 ∧ q ^ 3 ≤ q ^ 6 := by
  have h2 : (128 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith only [hq]
  have h3 : (128 : ℝ) ^ 3 ≤ q ^ 3 := by nlinarith only [hq, h2]
  have h6 : q ^ 3 * q ^ 3 = q ^ 6 := by ring
  exact ⟨h2, h3, by nlinarith only [h3, h6]⟩

private lemma inv_one_sub_ub {q a : ℝ} (hq : 128 ≤ q) (ha : 1 - 1 / (10 * q ^ 3) ≤ a) :
    1 / a ≤ 1 + 1 / (5 * q ^ 3) := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨_, hq3, hq6⟩ := q_pows hq
  have hap : 0 < a := by
    have : 1 / (10 * q ^ 3) < 1 := by rw [div_lt_one (by positivity)]; linarith only [hq3]
    linarith only [ha, this]
  rw [div_le_iff₀ hap]
  have h1 : (1 + 1 / (5 * q ^ 3)) * (1 - 1 / (10 * q ^ 3)) =
      1 + 1 / (10 * q ^ 3) - 1 / (50 * q ^ 6) := by field_simp; ring
  have h2 : 1 / (50 * q ^ 6) ≤ 1 / (10 * q ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hq3, hq6]
  have h3 : (1 + 1 / (5 * q ^ 3)) * (1 - 1 / (10 * q ^ 3)) ≤ (1 + 1 / (5 * q ^ 3)) * a :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  linarith only [h1, h2, h3]

private lemma quad_waste_pieceA {q W Δ mR mG ΔYrem θ s d₂ m : ℝ}
    (hq : 128 ≤ q) (hm_nn : 0 ≤ m) (hm_hi : m ≤ 3 * q ^ 3)
    (hR_nn : 0 ≤ mR) (hG_nn : 0 ≤ mG) (hG_hi : mG ≤ 3 * q ^ 2)
    (hrem_nn : 0 ≤ ΔYrem) (hrem_ub : ΔYrem ≤ 1 / (20 * q))
    (hΔ_eq : Δ = mR + mG + ΔYrem) (hΔ_nn : 0 ≤ Δ)
    (h1c_nn : 0 ≤ 1 - cos θ) (htans_nn : 0 ≤ tan s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (hdt_ub : d₂ + tan θ ≤ 1 / (20 * q))
    (hW_ub1 : W ≤ m - m * (1 - cos θ) + (d₂ + tan θ) - m * cos θ * tan θ * tan s)
    (hR_tans : mR * tan s ≤ m * (1 - cos θ) + 2 * tan s) :
    W * Δ + Δ ^ 2 * tan s / 2 ≤
      m * (mR + mG) - (1 / 2) * m * mR * (1 - cos θ) -
      m * cos θ * Δ * tan θ * tan s + 2 * Δ / q + 30 * q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  have hWΔ : W * Δ ≤ (m - m * (1 - cos θ) + (d₂ + tan θ) - m * cos θ * tan θ * tan s) * Δ :=
    mul_le_mul_of_nonneg_right hW_ub1 hΔ_nn
  have hΔ2_exp : Δ ^ 2 * tan s / 2 =
      mR ^ 2 * tan s / 2 + mR * mG * tan s + mR * ΔYrem * tan s +
      (mG + ΔYrem) ^ 2 * tan s / 2 := by
    rw [hΔ_eq]; ring
  have hR2 : mR ^ 2 * tan s / 2 ≤ (1 / 2) * m * mR * (1 - cos θ) + mR * tan s := by
    have := mul_le_mul_of_nonneg_left hR_tans hR_nn; linarith
  have hRg : mR * mG * tan s ≤ m * mG * (1 - cos θ) + 2 * mG * tan s := by
    have := mul_le_mul_of_nonneg_right hR_tans hG_nn; linarith
  have hR_rem : mR * ΔYrem * tan s ≤ Δ / (2 * q) := by
    have h1 : ΔYrem * tan s ≤ 1 / (20 * q) * (3 / q ^ 2) :=
      mul_le_mul hrem_ub htans_hi htans_nn (by positivity)
    have h2 : 1 / (20 * q) * (3 / q ^ 2) ≤ 1 / (2 * q) := by
      rw [show 1 / (20 * q) * (3 / q ^ 2) = 3 / (20 * q ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hq, hq2, hq3]
    have h3 : mR * (ΔYrem * tan s) ≤ Δ * (1 / (2 * q)) :=
      mul_le_mul (by linarith : mR ≤ Δ) (le_trans h1 h2) (mul_nonneg hrem_nn htans_nn) hΔ_nn
    have h4 : mR * (ΔYrem * tan s) = mR * ΔYrem * tan s := by ring
    have h5 : Δ * (1 / (2 * q)) = Δ / (2 * q) := by ring
    linarith only [h3, h4, h5]
  have hg_rem2 : (mG + ΔYrem) ^ 2 * tan s / 2 ≤ 24 * q ^ 2 := by
    have h1 : mG + ΔYrem ≤ 4 * q ^ 2 := by
      have : 1 / (20 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
      linarith only [hG_hi, hrem_ub, this, hq2]
    have hsq : (mG + ΔYrem) ^ 2 ≤ (4 * q ^ 2) ^ 2 := by
      nlinarith only [h1, hG_nn, hrem_nn, hq2]
    have hmul := mul_le_mul hsq htans_hi htans_nn (by positivity)
    have hid : (4 * q ^ 2) ^ 2 * (3 / q ^ 2) / 2 = 24 * q ^ 2 := by field_simp; ring
    linarith only [hmul, hid]
  have hRt_ub : mR * tan s ≤ Δ / (2 * q) := by
    have h1 : tan s ≤ 1 / (2 * q) := by
      have : 3 / q ^ 2 ≤ 1 / (2 * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hq, hq2]
      linarith only [htans_hi, this]
    have h2 : mR * tan s ≤ Δ * (1 / (2 * q)) :=
      mul_le_mul (by linarith : mR ≤ Δ) h1 htans_nn hΔ_nn
    have h3 : Δ * (1 / (2 * q)) = Δ / (2 * q) := by ring
    linarith only [h2, h3]
  have h2gt : 2 * mG * tan s ≤ q ^ 2 := by
    have h1 := mul_le_mul hG_hi htans_hi htans_nn (by positivity)
    have hid : 2 * (3 * q ^ 2) * (3 / q ^ 2) = 18 := by field_simp; ring
    linarith only [h1, hid, hq2]
  have hm_rem : m * ΔYrem ≤ q ^ 2 := by
    have h1 : m * ΔYrem ≤ 3 * q ^ 3 * (1 / (20 * q)) :=
      mul_le_mul hm_hi hrem_ub hrem_nn (by positivity)
    have hid : 3 * q ^ 3 * (1 / (20 * q)) = 3 / 20 * q ^ 2 := by field_simp
    linarith only [h1, hid, hq2]
  have hdt_Δ : (d₂ + tan θ) * Δ ≤ Δ / q := by
    have h1 : d₂ + tan θ ≤ 1 / q := by
      have : 1 / (20 * q) ≤ 1 / q := by
        rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith only [hq]
      linarith only [hdt_ub, this]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ_nn
    have h3 : 1 / q * Δ = Δ / q := by ring
    linarith only [h2, h3]
  have hrem_neg : 0 ≤ m * ΔYrem * (1 - cos θ) := mul_nonneg (mul_nonneg hm_nn hrem_nn) h1c_nn
  have hWΔ_exp : (m - m * (1 - cos θ) + (d₂ + tan θ) - m * cos θ * tan θ * tan s) * Δ =
      m * (mR + mG) + m * ΔYrem - m * mR * (1 - cos θ) - m * mG * (1 - cos θ) -
      m * ΔYrem * (1 - cos θ) + (d₂ + tan θ) * Δ - m * cos θ * Δ * tan θ * tan s := by
    rw [hΔ_eq]; ring
  have h2Δ : Δ / (2 * q) + Δ / (2 * q) + Δ / q = 2 * Δ / q := by ring
  linarith only [hWΔ, hWΔ_exp, hΔ2_exp, hR2, hRg, hR_rem, hg_rem2, hRt_ub, h2gt, hm_rem,
    hdt_Δ, hrem_neg, h2Δ, hq2]

private lemma quad_waste_pieceB1 {q W Δ m θ s tanNext : ℝ}
    (hq : 128 ≤ q) (hW_nn : 0 ≤ W) (hΔ_nn : 0 ≤ Δ) (hΔ_ub : Δ ≤ 2 * q ^ 3)
    (hm_nn : 0 ≤ m) (hm_hi : m ≤ 3 * q ^ 3)
    (hcθ_nn : 0 ≤ cos θ) (htanθ_nn : 0 ≤ tan θ) (htanθ_hi : tan θ ≤ 1 / (100 * q))
    (htans_nn : 0 ≤ tan s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (htanNext_nn : 0 ≤ tanNext) (htanNext_ub : tanNext ≤ 2 / (100 * q))
    (hdtan_ub : tanNext - tan θ ≤ 1 / (100000000 * q ^ 2))
    (hW_diff_m : W ≤ m * cos θ + 1 / (20 * q))
    (h1sub2_ge : 1 - 1 / (10 * q ^ 3) ≤ 1 - tanNext * tan s) :
    ((W + Δ * tan s) ^ 2 - W ^ 2) * tanNext / (2 * (1 - tanNext * tan s)) ≤
      m * cos θ * Δ * tan θ * tan s + 10 * Δ / q + 5 * q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  set WEnd := W + Δ * tan s
  have hinv2 := inv_one_sub_ub hq h1sub2_ge
  have hWdiff : WEnd ^ 2 - W ^ 2 = (2 * W + Δ * tan s) * (Δ * tan s) := by
    dsimp only [WEnd]; ring
  have hnum_nn : 0 ≤ (WEnd ^ 2 - W ^ 2) * tanNext / 2 := by
    rw [hWdiff]
    have : 0 ≤ Δ * tan s := mul_nonneg hΔ_nn htans_nn
    positivity
  have hstep1 : (WEnd ^ 2 - W ^ 2) * tanNext / (2 * (1 - tanNext * tan s)) ≤
      ((WEnd ^ 2 - W ^ 2) * tanNext / 2) * (1 + 1 / (5 * q ^ 3)) := by
    rw [← div_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv2 hnum_nn
  have hmain : (WEnd ^ 2 - W ^ 2) * tanNext / 2 =
      W * Δ * tanNext * tan s + (1 / 2) * Δ ^ 2 * tan s ^ 2 * tanNext := by
    rw [hWdiff]; ring
  have hterm1 : W * Δ * tanNext * tan s ≤ m * cos θ * Δ * tan θ * tan s + 5 * Δ / q := by
    have h1 : W * tanNext ≤ (m * cos θ + 1 / (20 * q)) * (tan θ + 1 / (100000000 * q ^ 2)) :=
      mul_le_mul hW_diff_m (by linarith) htanNext_nn (by positivity)
    have h2 : (m * cos θ + 1 / (20 * q)) * (tan θ + 1 / (100000000 * q ^ 2)) -
        m * cos θ * tan θ ≤ q := by
      have hmcos : m * cos θ ≤ 3 * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left (cos_le_one θ) hm_nn; linarith only [this, hm_hi]
      have ha : m * cos θ * (1 / (100000000 * q ^ 2)) ≤ q / 2 := by
        have h1' := mul_le_mul_of_nonneg_right hmcos (by positivity : 0 ≤ 1 / (100000000 * q ^ 2))
        have hid : 3 * q ^ 3 * (1 / (100000000 * q ^ 2)) = 3 / 100000000 * q := by field_simp
        linarith only [h1', hid, hq]
      have hb : 1 / (20 * q) * tan θ ≤ 1 := by
        have h1' := mul_le_mul_of_nonneg_left htanθ_hi (by positivity : 0 ≤ 1 / (20 * q))
        have hid : 1 / (20 * q) * (1 / (100 * q)) = 1 / (2000 * q ^ 2) := by ring
        have hlt : 1 / (2000 * q ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq2]
        linarith only [h1', hid, hlt]
      have hc' : 1 / (20 * q) * (1 / (100000000 * q ^ 2)) ≤ 1 := by
        rw [show 1 / (20 * q) * (1 / (100000000 * q ^ 2)) = 1 / (2000000000 * q ^ 3) by ring]
        rw [div_le_one (by positivity)]; linarith only [hq3]
      have hexp : (m * cos θ + 1 / (20 * q)) * (tan θ + 1 / (100000000 * q ^ 2)) -
          m * cos θ * tan θ = m * cos θ * (1 / (100000000 * q ^ 2)) +
          1 / (20 * q) * tan θ + 1 / (20 * q) * (1 / (100000000 * q ^ 2)) := by ring
      linarith only [hexp, ha, hb, hc', hq]
    have h3 : (W * tanNext - m * cos θ * tan θ) * (Δ * tan s) ≤ q * (Δ * (3 / q ^ 2)) := by
      have hdt : Δ * tan s ≤ Δ * (3 / q ^ 2) := mul_le_mul_of_nonneg_left htans_hi hΔ_nn
      have hle : W * tanNext - m * cos θ * tan θ ≤ q := by linarith only [h1, h2]
      by_cases hpos : 0 ≤ W * tanNext - m * cos θ * tan θ
      · exact mul_le_mul hle hdt (mul_nonneg hΔ_nn htans_nn) (by positivity)
      · push Not at hpos
        have ha : (W * tanNext - m * cos θ * tan θ) * (Δ * tan s) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hpos) (mul_nonneg hΔ_nn htans_nn)
        have hb : 0 ≤ q * (Δ * (3 / q ^ 2)) := by positivity
        linarith only [ha, hb]
    have hid : q * (Δ * (3 / q ^ 2)) = 3 * Δ / q := by field_simp
    have h35 : 3 * Δ / q ≤ 5 * Δ / q :=
      div_le_div_of_nonneg_right (by linarith only [hΔ_nn]) (le_of_lt hq_pos)
    have hexp : (W * tanNext - m * cos θ * tan θ) * (Δ * tan s) =
        W * Δ * tanNext * tan s - m * cos θ * Δ * tan θ * tan s := by ring
    linarith only [h3, hid, h35, hexp]
  have hterm2 : (1 / 2) * Δ ^ 2 * tan s ^ 2 * tanNext ≤ q ^ 2 := by
    have hΔ2 : Δ ^ 2 ≤ (2 * q ^ 3) ^ 2 := by nlinarith only [hΔ_nn, hΔ_ub]
    have hts2 : tan s ^ 2 ≤ (3 / q ^ 2) ^ 2 := by nlinarith only [htans_nn, htans_hi]
    have hmul1 := mul_le_mul hΔ2 hts2 (sq_nonneg _) (by positivity)
    have hmul2 := mul_le_mul hmul1 htanNext_ub htanNext_nn (by positivity)
    have hid : (1 / 2) * ((2 * q ^ 3) ^ 2 * (3 / q ^ 2) ^ 2 * (2 / (100 * q))) = 18 / 50 * q := by
      field_simp; ring
    have hq12 : q ≤ q ^ 2 := by nlinarith only [hq]
    linarith only [hmul2, hid, hq12, hq]
  have hbig : ((WEnd ^ 2 - W ^ 2) * tanNext / 2) * (1 / (5 * q ^ 3)) ≤ Δ / q + q ^ 2 := by
    have h2 : (WEnd ^ 2 - W ^ 2) * tanNext / 2 ≤ 9 * Δ + 11 * q ^ 2 := by
      have hid : 3 * q ^ 3 * Δ * (1 / q) * (3 / q ^ 2) = 9 * Δ := by field_simp; ring
      have hmc : m * cos θ * Δ * tan θ * tan s ≤ 9 * Δ := by
        have hmcos : m * cos θ ≤ 3 * q ^ 3 := by
          have := mul_le_mul_of_nonneg_left (cos_le_one θ) hm_nn; linarith only [this, hm_hi]
        have htan1 : tan θ ≤ 1 / q := by
          have : 1 / (100 * q) ≤ 1 / q := by
            rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith only [hq]
          linarith only [htanθ_hi, this]
        have ha := mul_le_mul_of_nonneg_right hmcos hΔ_nn
        have hb := mul_le_mul ha htan1 htanθ_nn (by positivity)
        have hc := mul_le_mul hb htans_hi htans_nn (by positivity)
        linarith only [hc, hid]
      have h5 : 5 * Δ / q ≤ 10 * q ^ 2 := by
        have hid2 : 10 * q ^ 3 / q = 10 * q ^ 2 := by field_simp
        have h1' := div_le_div_of_nonneg_right (by linarith only [hΔ_ub] : 5 * Δ ≤ 10 * q ^ 3)
          (le_of_lt hq_pos)
        linarith only [h1', hid2]
      linarith only [hmain, hterm1, hterm2, hmc, h5]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 / (5 * q ^ 3))
    have h4 : 9 * Δ * (1 / (5 * q ^ 3)) ≤ Δ / q := by
      rw [show 9 * Δ * (1 / (5 * q ^ 3)) = 9 * Δ / (5 * q ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) hq_pos]
      have hq12 : 9 * q ≤ 5 * q ^ 3 := by
        have hq3_eq : q ^ 3 = q * q ^ 2 := by ring
        nlinarith only [hq, hq2, hq3_eq]
      nlinarith only [hΔ_nn, hq12]
    have h5 : 11 * q ^ 2 * (1 / (5 * q ^ 3)) ≤ q ^ 2 := by
      rw [show 11 * q ^ 2 * (1 / (5 * q ^ 3)) = 11 / (5 * q) by field_simp]
      have : 11 / (5 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
      linarith only [this, hq2]
    have hdist : (9 * Δ + 11 * q ^ 2) * (1 / (5 * q ^ 3)) =
        9 * Δ * (1 / (5 * q ^ 3)) + 11 * q ^ 2 * (1 / (5 * q ^ 3)) := by ring
    linarith only [h3, h4, h5, hdist]
  have h510 : 5 * Δ / q + Δ / q ≤ 10 * Δ / q := by
    have hsum : 5 * Δ / q + Δ / q = 6 * Δ / q := by ring
    have h610 : 6 * Δ / q ≤ 10 * Δ / q :=
      div_le_div_of_nonneg_right (by linarith only [hΔ_nn]) (le_of_lt hq_pos)
    linarith only [hsum, h610]
  have hstep_exp : ((WEnd ^ 2 - W ^ 2) * tanNext / 2) * (1 + 1 / (5 * q ^ 3)) =
      (WEnd ^ 2 - W ^ 2) * tanNext / 2 +
      ((WEnd ^ 2 - W ^ 2) * tanNext / 2) * (1 / (5 * q ^ 3)) := by ring
  linarith only [hstep1, hstep_exp, hmain, hterm1, hterm2, hbig, h510, hq2]

private lemma quad_waste_pieceB2 {q W m mR θ s d₂ tanNext : ℝ}
    (hq : 128 ≤ q) (hW_nn : 0 ≤ W) (hW_hi : W ≤ 2 * q ^ 3)
    (hm_nn : 0 ≤ m) (hm_hi : m ≤ 3 * q ^ 3)
    (hcθ_pos : 0 < cos θ) (hd2_pos : 0 < d₂)
    (h1c_nn : 0 ≤ 1 - cos θ) (hR_lb : m * (1 - cos θ) / d₂ ≤ mR)
    (hdt_eq : tanNext - tan θ = ((1 - cos θ) / d₂) * (1 / cos θ - 1))
    (hdt_nn : 0 ≤ tanNext - tan θ) (hdt_ub : tanNext - tan θ ≤ 1 / (100000000 * q ^ 2))
    (hW_diff_m : W ≤ m * cos θ + 1 / (20 * q))
    (h1sub1_ge : 1 - 1 / (10 * q ^ 3) ≤ 1 - tan θ * tan s)
    (h1sub2_ge : 1 - 1 / (10 * q ^ 3) ≤ 1 - tanNext * tan s) :
    W ^ 2 * tanNext / (2 * (1 - tanNext * tan s)) -
    W ^ 2 * tan θ / (2 * (1 - tan θ * tan s)) ≤
      (1 / 2) * m * mR * (1 - cos θ) + 5 * q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, hq6⟩ := q_pows hq
  have h1sub1_pos : 0 < 1 - tan θ * tan s := by
    have : 1 / (10 * q ^ 3) < 1 := by rw [div_lt_one (by positivity)]; linarith only [hq3]
    linarith only [h1sub1_ge, this]
  have h1sub2_pos : 0 < 1 - tanNext * tan s := by
    have : 1 / (10 * q ^ 3) < 1 := by rw [div_lt_one (by positivity)]; linarith only [hq3]
    linarith only [h1sub2_ge, this]
  have hdiff_eq :
      W ^ 2 * tanNext / (2 * (1 - tanNext * tan s)) -
      W ^ 2 * tan θ / (2 * (1 - tan θ * tan s)) =
      (W ^ 2 * (tanNext - tan θ) / 2) *
        (1 / (1 - tanNext * tan s)) * (1 / (1 - tan θ * tan s)) := by
    have h1a : 1 - tan θ * tan s ≠ 0 := ne_of_gt h1sub1_pos
    have h1b : 1 - tan s * tan θ ≠ 0 := by rw [mul_comm]; exact h1a
    have h2a : 1 - tanNext * tan s ≠ 0 := ne_of_gt h1sub2_pos
    have h2b : 1 - tan s * tanNext ≠ 0 := by rw [mul_comm]; exact h2a
    field_simp [h1a, h1b, h2a, h2b]
    ring
  rw [hdiff_eq]
  have hW2_ub : W ^ 2 ≤ (m * cos θ) ^ 2 + q ^ 2 := by
    have hsq : W ^ 2 ≤ (m * cos θ + 1 / (20 * q)) ^ 2 := by nlinarith only [hW_nn, hW_diff_m]
    have hmcos : m * cos θ ≤ 3 * q ^ 3 := by
      have := mul_le_mul_of_nonneg_left (cos_le_one θ) hm_nn; linarith only [this, hm_hi]
    have ha : 2 * (m * cos θ) * (1 / (20 * q)) ≤ 6 / 20 * q ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hmcos (by positivity : 0 ≤ 2 / (20 * q))
      have hid : 3 * q ^ 3 * (2 / (20 * q)) = 6 / 20 * q ^ 2 := by field_simp; ring
      have hl : 2 * (m * cos θ) * (1 / (20 * q)) = m * cos θ * (2 / (20 * q)) := by ring
      linarith only [h1', hid, hl]
    have hb : (1 / (20 * q)) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, div_le_one (by positivity)]
      have : (20 * q) ^ 2 = 400 * q ^ 2 := by ring
      linarith only [this, hq2]
    have hexp : (m * cos θ + 1 / (20 * q)) ^ 2 =
        (m * cos θ) ^ 2 + 2 * (m * cos θ) * (1 / (20 * q)) + (1 / (20 * q)) ^ 2 := by ring
    linarith only [hsq, hexp, ha, hb, hq2]
  have hbase : W ^ 2 * (tanNext - tan θ) / 2 ≤ (1 / 2) * m * mR * (1 - cos θ) + q ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hW2_ub hdt_nn
    have hmain : (m * cos θ) ^ 2 * (tanNext - tan θ) / 2 ≤ (1 / 2) * m * mR * (1 - cos θ) := by
      rw [hdt_eq]
      have hid : (m * cos θ) ^ 2 * (((1 - cos θ) / d₂) * (1 / cos θ - 1)) / 2 =
          (1 / 2) * m * (m * (1 - cos θ) / d₂) * (1 - cos θ) * cos θ := by
        field_simp [ne_of_gt hcθ_pos, ne_of_gt hd2_pos]
      rw [hid]
      have hstep1 : (1 / 2) * m * (m * (1 - cos θ) / d₂) * (1 - cos θ) * cos θ ≤
          (1 / 2) * m * mR * (1 - cos θ) * cos θ := by
        have hnn : 0 ≤ (1 / 2) * m * (1 - cos θ) * cos θ := by positivity
        have := mul_le_mul_of_nonneg_right hR_lb hnn
        linarith
      have hR_nn : 0 ≤ mR :=
        le_trans (div_nonneg (mul_nonneg hm_nn h1c_nn) (le_of_lt hd2_pos)) hR_lb
      have hstep2 : (1 / 2) * m * mR * (1 - cos θ) * cos θ ≤ (1 / 2) * m * mR * (1 - cos θ) := by
        have hnn : 0 ≤ (1 / 2) * m * mR * (1 - cos θ) := by positivity
        have := mul_le_mul_of_nonneg_left (cos_le_one θ) hnn
        linarith
      linarith only [hstep1, hstep2]
    have hrem : q ^ 2 * (tanNext - tan θ) / 2 ≤ q ^ 2 := by
      have hle1 : tanNext - tan θ ≤ 1 := by
        have : 1 / (100000000 * q ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hq2]
        linarith only [hdt_ub, this]
      nlinarith only [hle1, hq2]
    linarith only [h1, hmain, hrem]
  have hinv1 := inv_one_sub_ub hq h1sub1_ge
  have hinv2 := inv_one_sub_ub hq h1sub2_ge
  have hprod_inv : (1 / (1 - tanNext * tan s)) * (1 / (1 - tan θ * tan s)) ≤ 1 + 1 / q ^ 3 := by
    have hm := mul_le_mul hinv2 hinv1 (by positivity) (by positivity)
    have hid : (1 + 1 / (5 * q ^ 3)) * (1 + 1 / (5 * q ^ 3)) =
        1 + 2 / (5 * q ^ 3) + 1 / (25 * q ^ 6) := by ring
    have hsmall : 1 / (25 * q ^ 6) ≤ 1 / (5 * q ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hq3, hq6]
    have h23 : 2 / (5 * q ^ 3) + 1 / (5 * q ^ 3) = 3 / (5 * q ^ 3) := by ring
    have h35 : 3 / (5 * q ^ 3) ≤ 1 / q ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq3]
    linarith only [hm, hid, hsmall, h23, h35]
  have hbase_nn : 0 ≤ W ^ 2 * (tanNext - tan θ) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg W) hdt_nn) (by norm_num)
  have hstep := mul_le_mul_of_nonneg_left hprod_inv hbase_nn
  have hbase_ub : W ^ 2 * (tanNext - tan θ) / 2 ≤ q ^ 5 := by
    have hW2 : W ^ 2 ≤ (2 * q ^ 3) ^ 2 := by nlinarith only [hW_nn, hW_hi]
    have hmul := mul_le_mul hW2 hdt_ub hdt_nn (by positivity)
    have hid : (2 * q ^ 3) ^ 2 * (1 / (100000000 * q ^ 2)) / 2 = 2 / 100000000 * q ^ 4 := by
      field_simp
    have hq45 : q ^ 4 ≤ q ^ 5 := by
      have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      have hq5 : q ^ 5 = q ^ 4 * q := by ring
      have hq4nn : 0 ≤ q ^ 4 := by nlinarith only [hq2, hq4]
      nlinarith only [hq, hq4nn, hq5]
    have hq4nn : 0 ≤ q ^ 4 := by positivity
    linarith only [hmul, hid, hq45, hq4nn]
  have hextra : (W ^ 2 * (tanNext - tan θ) / 2) * (1 / q ^ 3) ≤ q ^ 2 := by
    have h1' := mul_le_mul_of_nonneg_right hbase_ub (by positivity : 0 ≤ 1 / q ^ 3)
    have hid : q ^ 5 * (1 / q ^ 3) = q ^ 2 := by field_simp
    linarith only [h1', hid]
  have hmul_assoc : (W ^ 2 * (tanNext - tan θ) / 2) * (1 / (1 - tanNext * tan s)) *
      (1 / (1 - tan θ * tan s)) = (W ^ 2 * (tanNext - tan θ) / 2) *
      ((1 / (1 - tanNext * tan s)) * (1 / (1 - tan θ * tan s))) := by ring
  have hdist : (W ^ 2 * (tanNext - tan θ) / 2) * (1 + 1 / q ^ 3) =
      W ^ 2 * (tanNext - tan θ) / 2 + (W ^ 2 * (tanNext - tan θ) / 2) * (1 / q ^ 3) := by ring
  linarith only [hmul_assoc, hstep, hdist, hbase, hextra, hq2]

private lemma quad_waste_bound {q W₀ s Y θ x_off : ℝ} {m g : ℕ}
    (hq : 128 ≤ q) (hW0_lo : q ^ 3 ≤ W₀) (hW0_hi : W₀ ≤ q ^ 3 + 3)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hsin_lo : 1 / (2 * q ^ 2) ≤ sin s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (hθ0 : 0 < θ) (hθ_lt : θ < π / 2) (htanθ_hi : tan θ ≤ 1 / (100 * q))
    (hY0 : 0 ≤ Y) (hY_hi : Y ≤ q ^ 4)
    (hm_lo : 100 ≤ m) (hx0 : 0 ≤ x_off) (hx_hi : x_off ≤ quadD2 θ s)
    (hg_hi : (g : ℝ) ≤ 3 * q ^ 2)
    (hfit_eq : x_off / cos θ + (m : ℝ) + tan θ = (W₀ + Y * tan s) * cos s / cos (θ + s)) :
    areaBelow W₀ s (quadYNext Y x_off θ s m + (g : ℝ)) (arctan (quadTanNext θ s)) -
      areaBelow W₀ s Y θ - ((m * quadR θ s m - 1 + g * (m - 1) : ℕ) : ℝ) ≤
      20 * (quadYNext Y x_off θ s m + (g : ℝ) - Y) / q + 50 * q ^ 2 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  have hθ_nn : 0 ≤ θ := le_of_lt hθ0
  have hθ_ub : θ ≤ 1 / (100 * q) :=
    angle_le_of_tan_le hθ0 hθ_lt htanθ_hi
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq])
  have hs_ub : s ≤ 3 / q ^ 2 :=
    le_trans (tan_ge_self_of_small (le_of_lt hs0) (by linarith)) htans_hi
  have hθs : θ + s ≤ 1 / 4 := by
    have h1 : 1 / (100 * q) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq]
    have h2 : 3 / q ^ 2 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2]
    linarith only [hθ_ub, hs_ub, h1, h2]
  have hcθ_ge : 7 / 8 ≤ cos θ := cos_pos_of_small θ (by rw [abs_of_nonneg hθ_nn]; linarith)
  have hcs_ge : 7 / 8 ≤ cos s := cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hcθs_ge : 7 / 8 ≤ cos (θ + s) :=
    cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hcθ_pos : 0 < cos θ := by linarith
  have hcs_pos : 0 < cos s := by linarith
  have hcθs_pos : 0 < cos (θ + s) := by linarith
  have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
  have hsinθ_nn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.two_le_pi])
  have htanθ_nn : 0 ≤ tan θ := by
    rw [tan_eq_sin_div_cos]; exact div_nonneg hsinθ_nn (le_of_lt hcθ_pos)
  have htans_nn : 0 ≤ tan s := by
    rw [tan_eq_sin_div_cos]; exact div_nonneg (le_of_lt hs_pos) (le_of_lt hcs_pos)
  have hd2_lo : 1 / (2 * q ^ 2) ≤ quadD2 θ s := by
    unfold quadD2
    calc
      1 / (2 * q ^ 2) ≤ sin s := hsin_lo
      _ ≤ sin s / cos (θ + s) :=
        (le_div_iff₀ hcθs_pos).mpr (by nlinarith only [hs_pos, cos_le_one (θ + s)])
  have hd2_hi35 : quadD2 θ s ≤ 7 / 2 / q ^ 2 := by
    unfold quadD2
    have hs_le : sin s ≤ tan s := by
      rw [tan_eq_sin_div_cos]
      exact (le_div_iff₀ hcs_pos).mpr (by nlinarith only [hs_pos, cos_le_one s])
    rw [div_le_iff₀ hcθs_pos]
    have h1 : 3 / q ^ 2 ≤ 7 / 2 / q ^ 2 * (7 / 8) := by
      have : (0 : ℝ) < 1 / q ^ 2 := by positivity
      have ha : 3 / q ^ 2 = 3 * (1 / q ^ 2) := by ring
      have hb : 7 / 2 / q ^ 2 * (7 / 8) = (49 / 16) * (1 / q ^ 2) := by ring
      linarith only [this, ha, hb]
    have h2 : 7 / 2 / q ^ 2 * (7 / 8) ≤ 7 / 2 / q ^ 2 * cos (θ + s) :=
      mul_le_mul_of_nonneg_left hcθs_ge (by positivity)
    linarith only [hs_le, htans_hi, h1, h2]
  have hd2_hi : quadD2 θ s ≤ 4 / q ^ 2 := by
    have h1 : 7 / 2 / q ^ 2 ≤ 4 / q ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hd2_hi35, h1]
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have h1c_ub : 1 - cos θ ≤ 1 / (20000 * q ^ 2) := by
    have h1 := cos_ge_one_sub_sq_div_two θ
    have h2 : θ ^ 2 ≤ (1 / (100 * q)) ^ 2 := by nlinarith only [hθ_nn, hθ_ub]
    have hid : (1 / (100 * q)) ^ 2 / 2 = 1 / (20000 * q ^ 2) := by ring
    linarith only [h1, h2, hid]
  have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
    have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith
  have hsec_ub : 1 / cos θ - 1 ≤ 1 / (15000 * q ^ 2) := by
    have h1 : 1 / cos θ - 1 = (1 - cos θ) / cos θ := by field_simp [ne_of_gt hcθ_pos]
    rw [h1, div_le_iff₀ hcθ_pos]
    have h2 : 1 / (20000 * q ^ 2) ≤ 1 / (15000 * q ^ 2) * (7 / 8) := by
      have : (0 : ℝ) < 1 / q ^ 2 := by positivity
      have ha : 1 / (20000 * q ^ 2) = (1 / 20000) * (1 / q ^ 2) := by ring
      have hb : 1 / (15000 * q ^ 2) * (7 / 8) = (7 / 120000) * (1 / q ^ 2) := by ring
      linarith only [this, ha, hb]
    have h3 : 1 / (15000 * q ^ 2) * (7 / 8) ≤ 1 / (15000 * q ^ 2) * cos θ :=
      mul_le_mul_of_nonneg_left hcθ_ge (by positivity)
    linarith only [h1c_ub, h2, h3]
  have hdtan_nn : 0 ≤ ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) :=
    mul_nonneg (div_nonneg h1c_nn (le_of_lt hd2_pos)) hsec_nn
  have hdtan_ub : ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) ≤ 1 / (100000000 * q ^ 2) := by
    have h1 := one_sub_cos_mul_sec_sub_one_le hcθ_pos
    have h2 : tan θ ^ 4 ≤ (1 / (100 * q)) ^ 4 := by
      have ha : tan θ ^ 2 ≤ (1 / (100 * q)) ^ 2 := by nlinarith only [htanθ_nn, htanθ_hi]
      nlinarith only [ha, sq_nonneg (tan θ), sq_nonneg (1 / (100 * q))]
    have h3 : (1 - cos θ) * (1 / cos θ - 1) ≤ 1 / (400000000 * q ^ 4) := by
      have hid : (1 / (100 * q)) ^ 4 / 4 = 1 / (400000000 * q ^ 4) := by ring
      linarith only [h1, h2, hid]
    have h4 : ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) =
        (1 - cos θ) * (1 / cos θ - 1) / quadD2 θ s := by ring
    rw [h4, div_le_iff₀ hd2_pos]
    have h5 : 1 / (400000000 * q ^ 4) ≤ 1 / (100000000 * q ^ 2) * (1 / (2 * q ^ 2)) := by
      have : (0 : ℝ) < 1 / q ^ 4 := by positivity
      have ha : 1 / (400000000 * q ^ 4) = (1 / 400000000) * (1 / q ^ 4) := by ring
      have hb : 1 / (100000000 * q ^ 2) * (1 / (2 * q ^ 2)) =
          (1 / 200000000) * (1 / q ^ 4) := by ring
      linarith only [this, ha, hb]
    have h6 : 1 / (100000000 * q ^ 2) * (1 / (2 * q ^ 2)) ≤
        1 / (100000000 * q ^ 2) * quadD2 θ s :=
      mul_le_mul_of_nonneg_left hd2_lo (by positivity)
    linarith only [h3, h5, h6]
  have htanNext_ub : quadTanNext θ s ≤ 2 / (100 * q) := by
    unfold quadTanNext
    have h1 : 1 / (100000000 * q ^ 2) ≤ 1 / (100 * q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hq, hq2]
    have h2 : 1 / (100 * q) + 1 / (100 * q) = 2 / (100 * q) := by ring
    linarith only [htanθ_hi, hdtan_ub, h1, h2]
  have htanNext_nn : 0 ≤ quadTanNext θ s := by
    unfold quadTanNext; linarith only [htanθ_nn, hdtan_nn]
  set W := W₀ + Y * tan s
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have : 0 ≤ Y * tan s := mul_nonneg hY0 htans_nn
    linarith only [hW0_lo, hq3, this]
  have hW_hi : W ≤ 2 * q ^ 3 := by
    dsimp only [W]
    have hYt : Y * tan s ≤ 3 * q ^ 2 := by
      have h1 : Y * tan s ≤ q ^ 4 * (3 / q ^ 2) :=
        mul_le_mul hY_hi htans_hi htans_nn (by positivity)
      have hid : q ^ 4 * (3 / q ^ 2) = 3 * q ^ 2 := by field_simp
      linarith only [h1, hid]
    have hq23 : 3 * q ^ 2 + 3 ≤ q ^ 3 := by nlinarith only [hq, hq2, hq3]
    linarith only [hW0_hi, hYt, hq23]
  have h1sub_eq : 1 - tan θ * tan s = cos (θ + s) / (cos θ * cos s) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, cos_add]
    field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
  have hW_exact : W = (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) := by
    rw [h1sub_eq]
    have h1 : (x_off / cos θ + (m : ℝ) + tan θ) * cos (θ + s) = W * cos s :=
      (eq_div_iff (ne_of_gt hcθs_pos)).mp hfit_eq
    have h2 : (x_off + (m : ℝ) * cos θ + sin θ) * (cos (θ + s) / (cos θ * cos s)) =
        (x_off / cos θ + (m : ℝ) + tan θ) * cos (θ + s) / cos s := by
      rw [tan_eq_sin_div_cos]; field_simp [ne_of_gt hcθ_pos, ne_of_gt hcs_pos]
    rw [h2, h1, mul_div_cancel_right₀ _ (ne_of_gt hcs_pos)]
  have h1sub1_ge : 1 - 1 / (10 * q ^ 3) ≤ 1 - tan θ * tan s := by
    have h1 : tan θ * tan s ≤ 1 / (100 * q) * (3 / q ^ 2) :=
      mul_le_mul htanθ_hi htans_hi htans_nn (by positivity)
    have hid : 1 / (100 * q) * (3 / q ^ 2) = 3 / (100 * q ^ 3) := by ring
    have h2 : 3 / (100 * q ^ 3) ≤ 1 / (10 * q ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq3]
    linarith only [h1, hid, h2]
  have h1sub2_ge : 1 - 1 / (10 * q ^ 3) ≤ 1 - quadTanNext θ s * tan s := by
    have h1 : quadTanNext θ s * tan s ≤ 2 / (100 * q) * (3 / q ^ 2) :=
      mul_le_mul htanNext_ub htans_hi htans_nn (by positivity)
    have hid : 2 / (100 * q) * (3 / q ^ 2) = 6 / (100 * q ^ 3) := by ring
    have h2 : 6 / (100 * q ^ 3) ≤ 1 / (10 * q ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq3]
    linarith only [h1, hid, h2]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_hi : (m : ℝ) ≤ 3 * q ^ 3 := by
    have h1sub_ge : 7 / 8 ≤ 1 - tan θ * tan s := by
      have : 1 / (10 * q ^ 3) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq3]
      linarith only [h1sub1_ge, this]
    have hmcos : (m : ℝ) * cos θ * (1 - tan θ * tan s) ≤ W := by
      rw [hW_exact]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx0, hsinθ_nn])
        (by linarith only [h1sub_ge])
    have hmc : (m : ℝ) * (7 / 8) ≤ (m : ℝ) * cos θ := mul_le_mul_of_nonneg_left hcθ_ge hm_nn
    have hprod : (m : ℝ) * (7 / 8) * (7 / 8) ≤ (m : ℝ) * cos θ * (1 - tan θ * tan s) :=
      mul_le_mul hmc h1sub_ge (by norm_num) (by linarith only [hm_nn, hmc])
    linarith only [hprod, hmcos, hW_hi]
  have h1c_d2_ub : (1 - cos θ) / quadD2 θ s ≤ 1 / 10000 := by
    rw [div_le_iff₀ hd2_pos]
    have h1 : 1 / (20000 * q ^ 2) = 1 / 10000 * (1 / (2 * q ^ 2)) := by ring
    have h2 : 1 / 10000 * (1 / (2 * q ^ 2)) ≤ 1 / 10000 * quadD2 θ s :=
      mul_le_mul_of_nonneg_left hd2_lo (by norm_num)
    linarith only [h1c_ub, h1, h2]
  have hR_ub : (quadR θ s m : ℝ) ≤ (m : ℝ) * (1 - cos θ) / quadD2 θ s + 2 := by
    unfold quadR quadIVal
    push_cast
    have hnn : 0 ≤ ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1c_nn) (le_of_lt hd2_pos)
    have hceil := le_of_lt (Nat.ceil_lt_add_one hnn)
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
    have hle : ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s ≤
        (m : ℝ) * (1 - cos θ) / quadD2 θ s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 h1c_nn) (le_of_lt hd2_pos)
    linarith only [hceil, hle]
  have hR_lb : (m : ℝ) * (1 - cos θ) / quadD2 θ s ≤ (quadR θ s m : ℝ) := by
    unfold quadR quadIVal
    push_cast
    have h1 : ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s ≤
        (⌈((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s⌉₊ : ℝ) := Nat.le_ceil _
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ m)
    rw [hm1] at h1 ⊢
    have hdiff : (m : ℝ) * (1 - cos θ) / quadD2 θ s =
        ((m : ℝ) - 1) * (1 - cos θ) / quadD2 θ s + (1 - cos θ) / quadD2 θ s := by ring
    linarith only [h1, hdiff, h1c_d2_ub]
  have hR_q3 : (quadR θ s m : ℝ) ≤ q ^ 3 := by
    have h1 : (m : ℝ) * (1 - cos θ) / quadD2 θ s ≤ 3 * q ^ 3 * (1 / 10000) := by
      have hid : (m : ℝ) * (1 - cos θ) / quadD2 θ s = (m : ℝ) * ((1 - cos θ) / quadD2 θ s) := by
        ring
      rw [hid]
      exact mul_le_mul hm_hi h1c_d2_ub (div_nonneg h1c_nn (le_of_lt hd2_pos)) (by positivity)
    linarith only [hR_ub, h1, hq3]
  set ΔYrem := (x_off + 1) * tan θ + (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1)
  have hΔYrem_nn : 0 ≤ ΔYrem := by
    dsimp only [ΔYrem]
    have ha : 0 ≤ (x_off + 1) * tan θ := mul_nonneg (by linarith only [hx0]) htanθ_nn
    have hb : 0 ≤ (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) :=
      mul_nonneg (by linarith only [div_nonneg h1c_nn (le_of_lt hd2_pos)]) hsec_nn
    linarith only [ha, hb]
  have hΔYrem_ub : ΔYrem ≤ 1 / (20 * q) := by
    dsimp only [ΔYrem]
    have hx1 : x_off ≤ 1 := by
      have : 4 / q ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq2]
      linarith only [hx_hi, hd2_hi, this]
    have ht1 : (x_off + 1) * tan θ ≤ 2 / (100 * q) := by
      have h1 := mul_le_mul (by linarith only [hx1] : x_off + 1 ≤ 2) htanθ_hi htanθ_nn
        (by norm_num)
      have hid : 2 * (1 / (100 * q)) = 2 / (100 * q) := by ring
      linarith only [h1, hid]
    have ht2 : (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) ≤ 2 / (15000 * q ^ 2) := by
      have h1 := mul_le_mul (by linarith only [h1c_d2_ub] : 1 + (1 - cos θ) / quadD2 θ s ≤ 2)
        hsec_ub hsec_nn (by norm_num)
      have hid : 2 * (1 / (15000 * q ^ 2)) = 2 / (15000 * q ^ 2) := by ring
      linarith only [h1, hid]
    have hq2' : 2 / (15000 * q ^ 2) ≤ 1 / (100 * q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hq, hq2]
    have hsum : 2 / (100 * q) + 1 / (100 * q) ≤ 1 / (20 * q) := by
      rw [show 2 / (100 * q) + 1 / (100 * q) = 3 / (100 * q) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
    linarith only [ht1, ht2, hq2', hsum]
  set Δ := quadYNext Y x_off θ s m + (g : ℝ) - Y
  have hΔ_eq : Δ = (quadR θ s m : ℝ) + (g : ℝ) + ΔYrem := by
    dsimp only [Δ, ΔYrem]; unfold quadYNext; ring
  have hΔ_nn : 0 ≤ Δ := by
    have ha : (0 : ℝ) ≤ (quadR θ s m : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith only [hΔ_eq, ha, hb, hΔYrem_nn]
  have hΔ_ub : Δ ≤ 2 * q ^ 3 := by
    have h1 : 1 / (20 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
    have hq23 : 3 * q ^ 2 + 1 ≤ q ^ 3 := by nlinarith only [hq, hq2, hq3]
    linarith only [hΔ_eq, hR_q3, hg_hi, hΔYrem_ub, h1, hq23]
  have hdt_ub : quadD2 θ s + tan θ ≤ 1 / (20 * q) := by
    have h1 : 4 / q ^ 2 ≤ 1 / (32 * q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hq]
    have h2 : 1 / (32 * q) + 1 / (100 * q) ≤ 1 / (20 * q) := by
      rw [show 1 / (32 * q) + 1 / (100 * q) = 132 / (3200 * q) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
    linarith only [hd2_hi, htanθ_hi, h1, h2]
  have hW_ub1 : W ≤ (m : ℝ) - (m : ℝ) * (1 - cos θ) + (quadD2 θ s + tan θ) -
      (m : ℝ) * cos θ * tan θ * tan s := by
    rw [hW_exact]
    have hsin_le_tan : sin θ ≤ tan θ := by
      rw [tan_eq_sin_div_cos]
      exact (le_div_iff₀ hcθ_pos).mpr (by nlinarith only [hsinθ_nn, cos_le_one θ])
    have hts_nn : 0 ≤ tan θ * tan s := mul_nonneg htanθ_nn htans_nn
    have hnonneg : 0 ≤ (x_off + sin θ) * (tan θ * tan s) :=
      mul_nonneg (by linarith only [hx0, hsinθ_nn]) hts_nn
    have hid : (x_off + (m : ℝ) * cos θ + sin θ) * (1 - tan θ * tan s) =
        (m : ℝ) - (m : ℝ) * (1 - cos θ) + (x_off + sin θ) -
        (m : ℝ) * cos θ * tan θ * tan s - (x_off + sin θ) * (tan θ * tan s) := by ring
    linarith only [hid, hx_hi, hsin_le_tan, hnonneg]
  have hW_diff_m : W ≤ (m : ℝ) * cos θ + 1 / (20 * q) := by
    have h1 : (m : ℝ) * cos θ = (m : ℝ) - (m : ℝ) * (1 - cos θ) := by ring
    have h2 : 0 ≤ (m : ℝ) * cos θ * tan θ * tan s :=
      mul_nonneg (mul_nonneg (mul_nonneg hm_nn (le_of_lt hcθ_pos)) htanθ_nn) htans_nn
    linarith only [hW_ub1, hdt_ub, h1, h2]
  have htans_d2 : tan s / quadD2 θ s ≤ 1 := by
    unfold quadD2
    rw [tan_eq_sin_div_cos, div_le_one (div_pos hs_pos hcθs_pos), div_le_div_iff₀ hcs_pos hcθs_pos]
    have hcos_mono : cos (θ + s) ≤ cos s :=
      Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hs0, by linarith [Real.two_le_pi]⟩
        ⟨by linarith, by linarith [Real.two_le_pi]⟩ (by linarith)
    exact mul_le_mul_of_nonneg_left hcos_mono (le_of_lt hs_pos)
  have hR_tans : (quadR θ s m : ℝ) * tan s ≤ (m : ℝ) * (1 - cos θ) + 2 * tan s := by
    have h1 := mul_le_mul_of_nonneg_right hR_ub htans_nn
    have hid : ((m : ℝ) * (1 - cos θ) / quadD2 θ s + 2) * tan s =
        (m : ℝ) * (1 - cos θ) * (tan s / quadD2 θ s) + 2 * tan s := by ring
    rw [hid] at h1
    have h2 : (m : ℝ) * (1 - cos θ) * (tan s / quadD2 θ s) ≤ (m : ℝ) * (1 - cos θ) := by
      have := mul_le_mul_of_nonneg_left htans_d2 (mul_nonneg hm_nn h1c_nn)
      linarith only [this]
    linarith only [h1, h2]
  have hA := quad_waste_pieceA hq hm_nn hm_hi (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg_hi
    hΔYrem_nn hΔYrem_ub hΔ_eq hΔ_nn h1c_nn htans_nn htans_hi hdt_ub hW_ub1 hR_tans
  have hdt_eq : quadTanNext θ s - tan θ = ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) := by
    unfold quadTanNext; ring
  have hB1 := quad_waste_pieceB1 hq hW_nn hΔ_nn hΔ_ub hm_nn hm_hi (le_of_lt hcθ_pos) htanθ_nn
    htanθ_hi htans_nn htans_hi htanNext_nn htanNext_ub (by rw [hdt_eq]; exact hdtan_ub)
    hW_diff_m h1sub2_ge
  have hB2 := quad_waste_pieceB2 hq hW_nn hW_hi hm_nn hm_hi hcθ_pos hd2_pos h1c_nn hR_lb
    hdt_eq (by rw [hdt_eq]; exact hdtan_nn) (by rw [hdt_eq]; exact hdtan_ub) hW_diff_m
    h1sub1_ge h1sub2_ge
  have harea_split :
      areaBelow W₀ s (quadYNext Y x_off θ s m + (g : ℝ)) (arctan (quadTanNext θ s)) -
        areaBelow W₀ s Y θ =
      (W * Δ + Δ ^ 2 * tan s / 2) +
      ((W + Δ * tan s) ^ 2 - W ^ 2) * quadTanNext θ s / (2 * (1 - quadTanNext θ s * tan s)) +
      (W ^ 2 * quadTanNext θ s / (2 * (1 - quadTanNext θ s * tan s)) -
        W ^ 2 * tan θ / (2 * (1 - tan θ * tan s))) := by
    unfold areaBelow
    rw [tan_arctan]
    have hYEnd : quadYNext Y x_off θ s m + (g : ℝ) = Y + Δ := by dsimp only [Δ]; ring
    rw [hYEnd]
    dsimp only [W]
    ring
  have hcount : ((m * quadR θ s m - 1 + g * (m - 1) : ℕ) : ℝ) =
      (m : ℝ) * ((quadR θ s m : ℝ) + (g : ℝ)) - 1 - (g : ℝ) := by
    have h1 : 1 ≤ m * quadR θ s m := by
      have hR1 : 1 ≤ quadR θ s m := by unfold quadR; omega
      nlinarith only [hm_lo, hR1]
    have h2 : 1 ≤ m := by omega
    rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2]
    push_cast
    ring
  rw [harea_split, hcount]
  have hΔq : 12 * Δ / q ≤ 20 * Δ / q :=
    div_le_div_of_nonneg_right (by linarith only [hΔ_nn]) (le_of_lt hq_pos)
  have hΔsum : 2 * Δ / q + 10 * Δ / q = 12 * Δ / q := by ring
  linarith only [hA, hB1, hB2, hg_hi, hq2, hΔq, hΔsum]

private def packBotRegion {q W₀ s Y θ : ℝ}
    (hq : 128 ≤ q) (hW0_lo : q ^ 3 ≤ W₀) (hW0_hi : W₀ ≤ q ^ 3 + 3)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (htans_hi : tan s ≤ 3 / q ^ 2)
    (hθ0 : 0 < θ) (hθ_lt : θ < π / 2) (htanθ_hi : tan θ ≤ 2 / (100 * q))
    (hY0 : 0 ≤ Y) (hY_gap : q ^ 4 - Y ≤ 3 * q ^ 3)
    (hyG_le : Y + ((W₀ + Y * tan s) / (1 - tan θ * tan s)) * tan θ ≤ q ^ 4) :
    {P : Packing {p | 0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ q ^ 4} //
      (q ^ 4 * W₀ + (q ^ 4) ^ 2 * tan s / 2 - areaBelow W₀ s Y θ) - (P.n : ℝ) ≤ 50 * q ^ 3} := by
  have hq_pos : 0 < q := by linarith
  have hcs_ge : 7 / 8 ≤ cos s := cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos (by linarith)
  have hθ_ub : θ ≤ 1 / 4 := by
    have h1 : 2 / (100 * q) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_trans (angle_le_of_tan_le hθ0 hθ_lt htanθ_hi h1) h1
  have hcθ_pos : 0 < cos θ := by
    have := cos_pos_of_small θ (by rw [abs_of_nonneg (le_of_lt hθ0)]; linarith); linarith
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have htanθ_pos : 0 < tan θ := by rw [tan_eq_sin_div_cos]; exact div_pos hsinθ_pos hcθ_pos
  have h1sub_pos : 0 < 1 - tan θ * tan s := by
    have hts : tan θ * tan s ≤ 2 / (100 * q) * (3 / q ^ 2) :=
      mul_le_mul htanθ_hi htans_hi (le_of_lt htans_pos) (by positivity)
    have hlt : 2 / (100 * q) * (3 / q ^ 2) < 1 := by
      rw [show 2 / (100 * q) * (3 / q ^ 2) = 6 / (100 * q ^ 3) by ring]
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  set xG := (W₀ + Y * tan s) / (1 - tan θ * tan s)
  set yG := Y + xG * tan θ
  set WH := W₀ + q ^ 4 * tan s
  have hxG_pos : 0 < xG := div_pos (by nlinarith [mul_nonneg hY0 (le_of_lt htans_pos)]) h1sub_pos
  have hxG_eq : xG = W₀ + yG * tan s := by
    dsimp only [yG, xG]
    have h1a : 1 - tan θ * tan s ≠ 0 := ne_of_gt h1sub_pos
    have h1b : 1 - tan s * tan θ ≠ 0 := by rw [mul_comm]; exact h1a
    field_simp [h1a, h1b]
    ring
  have hWH_ge : xG ≤ WH := by
    rw [hxG_eq]; dsimp only [WH]
    linarith [mul_le_mul_of_nonneg_right hyG_le (le_of_lt htans_pos)]
  have hWH_ub : WH ≤ 2 * q ^ 3 := by
    dsimp only [WH]
    have h1 : q ^ 4 * tan s ≤ q ^ 4 * (3 / q ^ 2) :=
      mul_le_mul_of_nonneg_left htans_hi (by positivity)
    have hid : q ^ 4 * (3 / q ^ 2) = 3 * q ^ 2 := by field_simp
    nlinarith [sq_nonneg q]
  set NL : ℕ := ⌊xG⌋₊
  set yL : ℕ → ℝ := fun j => Y + ((j : ℝ) + 1) * tan θ
  set hL : ℕ → ℕ := fun j => ⌊q ^ 4 - yL j⌋₊
  obtain ⟨PL, hPL, _⟩ := packStaircase 0 yL hL NL
  set NR0 : ℕ := ⌈xG⌉₊
  set NR1 : ℕ := ⌊WH⌋₊
  set yR : ℕ → ℝ := fun j => ((NR0 : ℝ) + (j : ℝ) + 1 - W₀) / tan s
  set hR : ℕ → ℕ := fun j => ⌊q ^ 4 - yR j⌋₊
  obtain ⟨PR, hPR, _⟩ := packStaircase (NR0 : ℝ) yR hR (NR1 - NR0)
  have hNL_le_NR0 : (NL : ℝ) ≤ (NR0 : ℝ) := by
    have h1 : (NL : ℝ) ≤ xG := Nat.floor_le (le_of_lt hxG_pos)
    have h2 : xG ≤ (NR0 : ℝ) := Nat.le_ceil xG
    linarith
  let U := PL.unionSep PR 1 0 (NR0 : ℝ) (Or.inl one_ne_zero)
    (fun p ⟨j, hj, _, hpx, _, _⟩ => by
      have : (j : ℝ) + 1 ≤ (NL : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ NL)
      linarith)
    (fun p ⟨j, _, hpx, _, _, _⟩ => by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)
  have hU_sub : ∀ p : ℝ × ℝ,
      (∃ j < NL, 0 + (j : ℝ) ≤ p.1 ∧ p.1 ≤ 0 + (j : ℝ) + 1 ∧
        yL j ≤ p.2 ∧ p.2 ≤ yL j + (hL j : ℝ)) ∨
      (∃ j < NR1 - NR0, (NR0 : ℝ) + (j : ℝ) ≤ p.1 ∧ p.1 ≤ (NR0 : ℝ) + (j : ℝ) + 1 ∧
        yR j ≤ p.2 ∧ p.2 ≤ yR j + (hR j : ℝ)) →
      0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ q ^ 4 := by
    rintro p (⟨j, hj, h1, h2, h3, h4⟩ | ⟨j, hj, h1, h2, h3, h4⟩)
    · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1_le : (j : ℝ) + 1 ≤ xG :=
        le_trans (by exact_mod_cast (by omega : j + 1 ≤ NL)) (Nat.floor_le (le_of_lt hxG_pos))
      have hyL_le : yL j ≤ q ^ 4 := by
        dsimp only [yL]
        have : ((j : ℝ) + 1) * tan θ ≤ xG * tan θ :=
          mul_le_mul_of_nonneg_right hj1_le (le_of_lt htanθ_pos)
        linarith
      have hhL_le : (hL j : ℝ) ≤ q ^ 4 - yL j := Nat.floor_le (by linarith)
      have hp_right : p.1 ≤ W₀ + p.2 * tan s := by
        have h1' : ((j : ℝ) + 1) * (1 - tan θ * tan s) ≤ W₀ + Y * tan s := by
          have := mul_le_mul_of_nonneg_right hj1_le (le_of_lt h1sub_pos)
          have hmul : xG * (1 - tan θ * tan s) = W₀ + Y * tan s :=
            div_mul_cancel₀ _ (ne_of_gt h1sub_pos)
          linarith
        have h2' : yL j * tan s ≤ p.2 * tan s :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt htans_pos)
        dsimp only [yL] at h2'
        linarith
      have hp_top : Y + p.1 * tan θ ≤ p.2 := by
        have : p.1 * tan θ ≤ ((j : ℝ) + 1) * tan θ :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt htanθ_pos)
        dsimp only [yL] at h3
        linarith
      exact ⟨by linarith, hp_right, hp_top, by linarith⟩
    · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hNR0_nn : (0 : ℝ) ≤ (NR0 : ℝ) := Nat.cast_nonneg NR0
      have hle_WH : (NR0 : ℝ) + (j : ℝ) + 1 ≤ WH := by
        have hnat : NR0 + j + 1 ≤ NR1 := by omega
        have hcast : (NR0 : ℝ) + (j : ℝ) + 1 ≤ (NR1 : ℝ) := by exact_mod_cast hnat
        exact le_trans hcast (Nat.floor_le (by linarith))
      have hyR_le : yR j ≤ q ^ 4 := by
        dsimp only [yR]
        rw [div_le_iff₀ htans_pos]
        dsimp only [WH] at hle_WH
        linarith
      have hhR_le : (hR j : ℝ) ≤ q ^ 4 - yR j := Nat.floor_le (by linarith)
      have hp_right : p.1 ≤ W₀ + p.2 * tan s := by
        have h1' : yR j * tan s ≤ p.2 * tan s :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt htans_pos)
        have h2' : yR j * tan s = (NR0 : ℝ) + (j : ℝ) + 1 - W₀ := by
          dsimp only [yR]; exact div_mul_cancel₀ _ (ne_of_gt htans_pos)
        linarith
      have hp_top : Y + p.1 * tan θ ≤ p.2 := by
        have hge_xG : xG ≤ (NR0 : ℝ) + (j : ℝ) + 1 := by
          have := Nat.le_ceil xG; linarith
        have h1' : W₀ + Y * tan s ≤ ((NR0 : ℝ) + (j : ℝ) + 1) * (1 - tan θ * tan s) := by
          have := mul_le_mul_of_nonneg_right hge_xG (le_of_lt h1sub_pos)
          have hmul : xG * (1 - tan θ * tan s) = W₀ + Y * tan s :=
            div_mul_cancel₀ _ (ne_of_gt h1sub_pos)
          linarith
        have h2' : Y + ((NR0 : ℝ) + (j : ℝ) + 1) * tan θ ≤ yR j := by
          dsimp only [yR]
          rw [le_div_iff₀ htans_pos]
          linarith
        have h3' : p.1 * tan θ ≤ ((NR0 : ℝ) + (j : ℝ) + 1) * tan θ :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt htanθ_pos)
        linarith
      exact ⟨by linarith, hp_right, hp_top, by linarith⟩
  refine ⟨U.mono (fun p hp => hU_sub p hp), ?_⟩
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  have hUn : (U.n : ℝ) = (∑ j ∈ Finset.range NL, (hL j : ℝ)) +
      (∑ j ∈ Finset.range (NR1 - NR0), (hR j : ℝ)) := by
    simp only [U, Packing.unionSep, Packing.unionDisj, hPL, hPR, Nat.cast_add, Nat.cast_sum]
  have harea_id :
      q ^ 4 * W₀ + (q ^ 4) ^ 2 * tan s / 2 - areaBelow W₀ s Y θ =
      (xG * (q ^ 4 - Y) - xG ^ 2 * tan θ / 2) + (WH - xG) * (q ^ 4 - yG) / 2 := by
    rw [areaBelow_mono_eq W₀ s Y θ (ne_of_gt h1sub_pos)]
    change q ^ 4 * W₀ + (q ^ 4) ^ 2 * tan s / 2 -
        (W₀ * yG + yG ^ 2 * tan s / 2 - xG * (yG - Y) / 2) = _
    have hWH_sub : WH - xG = (q ^ 4 - yG) * tan s := by
      rw [hxG_eq]; dsimp only [WH]; ring
    have hyG_sub : yG - Y = xG * tan θ := by dsimp only [yG]; ring
    have hY_eq : Y = yG - xG * tan θ := by linarith only [hyG_sub]
    rw [hWH_sub, hyG_sub, hY_eq]
    linear_combination -(q ^ 4 - yG) * hxG_eq
  have hsumL_lb :
      xG * (q ^ 4 - Y) - xG ^ 2 * tan θ / 2 - 10 * q ^ 3 ≤
      ∑ j ∈ Finset.range NL, (hL j : ℝ) := by
    have h1 : ∑ j ∈ Finset.range NL, (q ^ 4 - yL j - 1) ≤
        ∑ j ∈ Finset.range NL, (hL j : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [hL]
      have := Nat.sub_one_lt_floor (q ^ 4 - yL j)
      linarith
    have h2 : ∑ j ∈ Finset.range NL, (q ^ 4 - yL j - 1) =
        (NL : ℝ) * (q ^ 4 - Y - 1) - (NL : ℝ) * ((NL : ℝ) + 1) / 2 * tan θ := by
      dsimp only [yL]
      have hrewrite : ∀ j ∈ Finset.range NL,
          q ^ 4 - (Y + ((j : ℝ) + 1) * tan θ) - 1 =
          (q ^ 4 - Y - 1 - tan θ) - (j : ℝ) * tan θ := fun j _ => by ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, sum_range_cast]
      ring
    have hNL_ge : xG - 1 ≤ (NL : ℝ) := le_of_lt (Nat.sub_one_lt_floor xG)
    have hNL_le : (NL : ℝ) ≤ xG := Nat.floor_le (le_of_lt hxG_pos)
    have hxG_ub : xG ≤ 2 * q ^ 3 := le_trans hWH_ge hWH_ub
    have hq4Y_nn : 0 ≤ q ^ 4 - Y := by
      have : 0 ≤ xG * tan θ := mul_nonneg (le_of_lt hxG_pos) (le_of_lt htanθ_pos)
      linarith only [hyG_le, this]
    have hdiff1 : (xG - (NL : ℝ)) * (q ^ 4 - Y) ≤ 3 * q ^ 3 := by
      have h1' := mul_le_mul (by linarith only [hNL_ge] : xG - (NL : ℝ) ≤ 1) hY_gap hq4Y_nn
        (by norm_num)
      linarith only [h1']
    have hdiff2 : (NL : ℝ) * ((NL : ℝ) + 1) / 2 * tan θ - xG ^ 2 * tan θ / 2 ≤ q ^ 3 := by
      have hNL_nn : (0 : ℝ) ≤ (NL : ℝ) := Nat.cast_nonneg NL
      have hnl2 : (NL : ℝ) * ((NL : ℝ) + 1) ≤ xG ^ 2 + xG := by
        nlinarith only [hNL_nn, hNL_le, hxG_pos]
      have hmul := mul_le_mul_of_nonneg_right hnl2
        (div_nonneg (le_of_lt htanθ_pos) (by norm_num : (0 : ℝ) ≤ 2))
      have htan1 : tan θ ≤ 1 := by
        have : 2 / (100 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
        linarith only [htanθ_hi, this]
      have hx_t : xG / 2 * tan θ ≤ q ^ 3 := by nlinarith only [hxG_pos, hxG_ub, htanθ_pos, htan1]
      have hl : (NL : ℝ) * ((NL : ℝ) + 1) * (tan θ / 2) =
          (NL : ℝ) * ((NL : ℝ) + 1) / 2 * tan θ := by ring
      have hr : (xG ^ 2 + xG) * (tan θ / 2) = xG ^ 2 * tan θ / 2 + xG / 2 * tan θ := by ring
      linarith only [hmul, hl, hr, hx_t]
    have hNL_exp : (NL : ℝ) * (q ^ 4 - Y - 1) =
        xG * (q ^ 4 - Y) - (xG - (NL : ℝ)) * (q ^ 4 - Y) - (NL : ℝ) := by ring
    linarith only [h1, h2, hNL_exp, hdiff1, hdiff2, hNL_le, hxG_ub, hq3]
  have hsumR_lb :
      (WH - xG) * (q ^ 4 - yG) / 2 - 20 * q ^ 3 ≤
      ∑ j ∈ Finset.range (NR1 - NR0), (hR j : ℝ) := by
    by_cases hle : NR1 ≤ NR0
    · have hzero : ∑ j ∈ Finset.range (NR1 - NR0), (hR j : ℝ) = 0 := by
        have : NR1 - NR0 = 0 := by omega
        rw [this]; simp
      have hWH_diff : WH - xG ≤ 2 := by
        have h1 : WH - 1 < (NR1 : ℝ) := Nat.sub_one_lt_floor WH
        have h2 : (NR0 : ℝ) < xG + 1 := Nat.ceil_lt_add_one (le_of_lt hxG_pos)
        have h3 : (NR1 : ℝ) ≤ (NR0 : ℝ) := Nat.cast_le.mpr hle
        linarith only [h1, h2, h3]
      have hq4y_le : q ^ 4 - yG ≤ 3 * q ^ 3 := by
        have : 0 ≤ xG * tan θ := mul_nonneg (le_of_lt hxG_pos) (le_of_lt htanθ_pos)
        dsimp only [yG]; linarith only [hY_gap, this]
      have hq4y_nn : 0 ≤ q ^ 4 - yG := by linarith only [hyG_le]
      have hprod : (WH - xG) * (q ^ 4 - yG) / 2 ≤ 3 * q ^ 3 := by
        have h1 := mul_le_mul hWH_diff hq4y_le hq4y_nn (by norm_num)
        linarith only [h1]
      rw [hzero]
      linarith only [hprod, hq3]
    · push Not at hle
      set K := NR1 - NR0
      have hK_cast : (K : ℝ) = (NR1 : ℝ) - (NR0 : ℝ) := Nat.cast_sub (le_of_lt hle)
      have h1 : ∑ j ∈ Finset.range K, (q ^ 4 - yR j - 1) ≤
          ∑ j ∈ Finset.range K, (hR j : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [hR]
        have := Nat.sub_one_lt_floor (q ^ 4 - yR j)
        linarith
      have h2 : ∑ j ∈ Finset.range K, (q ^ 4 - yR j - 1) =
          (K : ℝ) * (q ^ 4 - 1 - ((NR0 : ℝ) + 1 - W₀) / tan s) -
          (K : ℝ) * ((K : ℝ) - 1) / (2 * tan s) := by
        dsimp only [yR]
        have hrewrite : ∀ j ∈ Finset.range K,
            q ^ 4 - ((NR0 : ℝ) + (j : ℝ) + 1 - W₀) / tan s - 1 =
            (q ^ 4 - 1 - ((NR0 : ℝ) + 1 - W₀) / tan s) - (j : ℝ) * (1 / tan s) :=
          fun j _ => by ring
        rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, sum_range_cast]
        ring
      have hq4_eq : q ^ 4 = (WH - W₀) / tan s := by
        dsimp only [WH]; field_simp [ne_of_gt htans_pos]; ring
      have hyG_eq : yG = (xG - W₀) / tan s := by
        rw [hxG_eq]; field_simp [ne_of_gt htans_pos]; ring
      have hRHS_eq : (WH - xG) * (q ^ 4 - yG) / 2 = (WH - xG) ^ 2 / (2 * tan s) := by
        rw [hq4_eq, hyG_eq]; field_simp [ne_of_gt htans_pos]; ring
      have hsum_simp :
          (K : ℝ) * (q ^ 4 - 1 - ((NR0 : ℝ) + 1 - W₀) / tan s) -
          (K : ℝ) * ((K : ℝ) - 1) / (2 * tan s) =
          (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1) / (2 * tan s) - (K : ℝ) := by
        rw [hq4_eq, hK_cast]; field_simp [ne_of_gt htans_pos]; ring
      have hNR1_ge : WH - 1 ≤ (NR1 : ℝ) := le_of_lt (Nat.sub_one_lt_floor WH)
      have hNR1_le : (NR1 : ℝ) ≤ WH := Nat.floor_le (by linarith only [hxG_pos, hWH_ge])
      have hNR0_ge : xG ≤ (NR0 : ℝ) := Nat.le_ceil xG
      have hNR0_le : (NR0 : ℝ) ≤ xG + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hxG_pos))
      have hK_ge : WH - xG - 2 ≤ (K : ℝ) := by linarith only [hK_cast, hNR1_ge, hNR0_le]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hK_le : (K : ℝ) ≤ 2 * q ^ 3 := by
        linarith only [hK_cast, hNR1_le, hNR0_ge, hxG_pos, hWH_ub]
      have hdiff_factor : (WH - xG) ^ 2 - (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1) ≤
          5 * (WH - xG) := by
        by_cases hwx : 2 ≤ WH - xG
        · have hb : WH - xG - 2 ≤ 2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1 := by
            linarith only [hNR0_le, hNR1_le]
          have hmid : (WH - xG - 2) * (WH - xG - 2) ≤
              (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1) :=
            mul_le_mul hK_ge hb (by linarith only [hwx]) hK_nn
          nlinarith only [hmid, hwx]
        · push Not at hwx
          have h1' : (WH - xG) ^ 2 ≤ 2 * (WH - xG) := by nlinarith only [hWH_ge, hwx]
          have h2' : 0 ≤ 2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1 := by
            have hle' : (NR0 : ℝ) + 1 ≤ (NR1 : ℝ) := by exact_mod_cast (by omega : NR0 + 1 ≤ NR1)
            linarith only [hle', hNR1_le]
          have h3' : 0 ≤ (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1) := mul_nonneg hK_nn h2'
          linarith only [h1', h3', hWH_ge]
      have hdiv_bound : ((WH - xG) ^ 2 - (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1)) /
          (2 * tan s) ≤ 8 * q ^ 3 := by
        have h1' := div_le_div_of_nonneg_right hdiff_factor (by positivity : 0 ≤ 2 * tan s)
        have hWH_sub : (WH - xG) / tan s = q ^ 4 - yG := by
          rw [hq4_eq, hyG_eq]; field_simp [ne_of_gt htans_pos]; ring
        have h2' : 5 * (WH - xG) / (2 * tan s) = 5 / 2 * (q ^ 4 - yG) := by
          rw [show 5 * (WH - xG) / (2 * tan s) = 5 / 2 * ((WH - xG) / tan s) by ring, hWH_sub]
        have hq4y_le : q ^ 4 - yG ≤ 3 * q ^ 3 := by
          have : 0 ≤ xG * tan θ := mul_nonneg (le_of_lt hxG_pos) (le_of_lt htanθ_pos)
          dsimp only [yG]; linarith only [hY_gap, this]
        linarith only [h1', h2', hq4y_le, hq3]
      rw [hRHS_eq]
      have hsub : (WH - xG) ^ 2 / (2 * tan s) -
          (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1) / (2 * tan s) =
          ((WH - xG) ^ 2 - (K : ℝ) * (2 * WH - (NR0 : ℝ) - (NR1 : ℝ) - 1)) / (2 * tan s) := by
        ring
      linarith only [h1, h2, hsum_simp, hsub, hdiv_bound, hK_le, hq3]
  dsimp only [Packing.mono]
  rw [harea_id, hUn]
  linarith only [hsumL_lb, hsumR_lb, hq3]

private lemma loop_step_bounds {q W₀ s Y θ x_off : ℝ} {m : ℕ}
    (hq : 128 ≤ q) (hW0_lo : q ^ 3 ≤ W₀)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hsin_lo : 1 / (2 * q ^ 2) ≤ sin s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (hY0 : 0 ≤ Y) (hθ_lo : 1 / (200 * q) ≤ tan θ) (htanθ_ub : tan θ ≤ 1 / (100 * q))
    (hθ_pos : 0 < θ) (hθ_lt : θ < π / 2)
    (hx0 : 0 ≤ x_off) (hx_hi : x_off ≤ quadD2 θ s)
    (hfit_eq : x_off / cos θ + (m : ℝ) + tan θ = (W₀ + Y * tan s) * cos s / cos (θ + s))
    (hyG_le : Y + ((W₀ + Y * tan s) / (1 - tan θ * tan s)) * tan θ ≤ q ^ 4) :
    θ + s ≤ 1 / 4 ∧ Y ≤ q ^ 4 ∧ 100 ≤ m ∧
    1 / (2 * q ^ 2) ≤ quadD2 θ s ∧ quadD2 θ s ≤ 4 / q ^ 2 ∧
    quadTanNext θ s - tan θ ≤ 1 / (200000000 * q ^ 2) ∧
    0 ≤ quadTanNext θ s - tan θ ∧
    1 / 500000 * q ^ 3 ≤ (quadR θ s m : ℝ) ∧
    Y ≤ quadYNext Y x_off θ s m := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  have hθ_ub : θ ≤ 1 / (100 * q) :=
    angle_le_of_tan_le hθ_pos hθ_lt htanθ_ub
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq])
  have hs_ub : s ≤ 3 / q ^ 2 :=
    le_trans (tan_ge_self_of_small (le_of_lt hs0) (by linarith)) htans_hi
  have hθs : θ + s ≤ 1 / 4 := by
    have h1 : 1 / (100 * q) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq]
    have h2 : 3 / q ^ 2 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2]
    linarith only [hθ_ub, hs_ub, h1, h2]
  have hcθ_ge : 7 / 8 ≤ cos θ :=
    cos_pos_of_small θ (by rw [abs_of_nonneg (le_of_lt hθ_pos)]; linarith)
  have hcs_ge : 7 / 8 ≤ cos s :=
    cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hcθs_ge : 7 / 8 ≤ cos (θ + s) :=
    cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hcθ_pos : 0 < cos θ := by linarith
  have hcs_pos : 0 < cos s := by linarith
  have hcθs_pos : 0 < cos (θ + s) := by linarith
  have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  have htanθ_pos : 0 < tan θ := lt_of_lt_of_le (by positivity) hθ_lo
  have h1sub_pos : 0 < 1 - tan θ * tan s := by
    have h1 : tan θ * tan s ≤ 1 / (100 * q) * (3 / q ^ 2) :=
      mul_le_mul htanθ_ub htans_hi (le_of_lt htans_pos) (by positivity)
    have h2 : 1 / (100 * q) * (3 / q ^ 2) < 1 := by
      rw [show 1 / (100 * q) * (3 / q ^ 2) = 3 / (100 * q ^ 3) by ring]
      rw [div_lt_one (by positivity)]; linarith only [hq3]
    linarith only [h1, h2]
  have hY_le : Y ≤ q ^ 4 := by
    have hxG_pos : 0 < (W₀ + Y * tan s) / (1 - tan θ * tan s) :=
      div_pos (by linarith only [hW0_lo, hq3, mul_nonneg hY0 (le_of_lt htans_pos)]) h1sub_pos
    have : 0 < ((W₀ + Y * tan s) / (1 - tan θ * tan s)) * tan θ := mul_pos hxG_pos htanθ_pos
    linarith only [hyG_le, this]
  have hd2_lo : 1 / (2 * q ^ 2) ≤ quadD2 θ s := by
    unfold quadD2
    calc
      1 / (2 * q ^ 2) ≤ sin s := hsin_lo
      _ ≤ sin s / cos (θ + s) :=
        (le_div_iff₀ hcθs_pos).mpr (by nlinarith only [hs_pos, cos_le_one (θ + s)])
  have hd2_hi35 : quadD2 θ s ≤ 7 / 2 / q ^ 2 := by
    unfold quadD2
    have hs_le : sin s ≤ tan s := by
      rw [tan_eq_sin_div_cos]
      exact (le_div_iff₀ hcs_pos).mpr (by nlinarith only [hs_pos, cos_le_one s])
    rw [div_le_iff₀ hcθs_pos]
    have h1 : 3 / q ^ 2 ≤ 7 / 2 / q ^ 2 * (7 / 8) := by
      have : (0 : ℝ) < 1 / q ^ 2 := by positivity
      have ha : 3 / q ^ 2 = 3 * (1 / q ^ 2) := by ring
      have hb : 7 / 2 / q ^ 2 * (7 / 8) = (49 / 16) * (1 / q ^ 2) := by ring
      linarith only [this, ha, hb]
    have h2 : 7 / 2 / q ^ 2 * (7 / 8) ≤ 7 / 2 / q ^ 2 * cos (θ + s) :=
      mul_le_mul_of_nonneg_left hcθs_ge (by positivity)
    linarith only [hs_le, htans_hi, h1, h2]
  have hd2_hi : quadD2 θ s ≤ 4 / q ^ 2 := by
    have h1 : 7 / 2 / q ^ 2 ≤ 4 / q ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hd2_hi35, h1]
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
    have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith
  have hdtan_eq : quadTanNext θ s - tan θ = ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) := by
    unfold quadTanNext; ring
  have hdtan_nn : 0 ≤ quadTanNext θ s - tan θ := by
    rw [hdtan_eq]; exact mul_nonneg (div_nonneg h1c_nn (le_of_lt hd2_pos)) hsec_nn
  have hdtan_ub : quadTanNext θ s - tan θ ≤ 1 / (200000000 * q ^ 2) := by
    rw [hdtan_eq]
    have h1 := one_sub_cos_mul_sec_sub_one_le hcθ_pos
    have h2 : tan θ ^ 4 ≤ (1 / (100 * q)) ^ 4 := by
      have ha : tan θ ^ 2 ≤ (1 / (100 * q)) ^ 2 := by nlinarith only [htanθ_pos, htanθ_ub]
      nlinarith only [ha, sq_nonneg (tan θ), sq_nonneg (1 / (100 * q))]
    have h3 : (1 - cos θ) * (1 / cos θ - 1) ≤ 1 / (400000000 * q ^ 4) := by
      have hid : (1 / (100 * q)) ^ 4 / 4 = 1 / (400000000 * q ^ 4) := by ring
      linarith only [h1, h2, hid]
    have h4 : ((1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) =
        (1 - cos θ) * (1 / cos θ - 1) / quadD2 θ s := by ring
    rw [h4, div_le_iff₀ hd2_pos]
    have h5 : 1 / (400000000 * q ^ 4) = 1 / (200000000 * q ^ 2) * (1 / (2 * q ^ 2)) := by ring
    have h6 : 1 / (200000000 * q ^ 2) * (1 / (2 * q ^ 2)) ≤
        1 / (200000000 * q ^ 2) * quadD2 θ s :=
      mul_le_mul_of_nonneg_left hd2_lo (by positivity)
    linarith only [h3, h5, h6]
  have hm_lb : 84 / 100 * q ^ 3 ≤ (m : ℝ) := by
    have hW_ge : q ^ 3 ≤ W₀ + Y * tan s := by
      have : 0 ≤ Y * tan s := mul_nonneg hY0 (le_of_lt htans_pos); linarith only [hW0_lo, this]
    have hseg_ge : 7 / 8 * q ^ 3 ≤ (W₀ + Y * tan s) * cos s / cos (θ + s) := by
      rw [le_div_iff₀ hcθs_pos]
      have h1 : 7 / 8 * q ^ 3 * cos (θ + s) ≤ 7 / 8 * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left (cos_le_one (θ + s)) (by positivity : 0 ≤ 7 / 8 * q ^ 3)
        linarith only [this]
      have h2 : q ^ 3 * (7 / 8) ≤ (W₀ + Y * tan s) * cos s :=
        mul_le_mul hW_ge hcs_ge (by norm_num) (by linarith only [hW_ge, hq3])
      linarith only [h1, h2]
    have hx_div : x_off / cos θ ≤ 1 := by
      rw [div_le_one hcθ_pos]
      have : 4 / q ^ 2 ≤ 7 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2]
      linarith only [hx_hi, hd2_hi, this, hcθ_ge]
    have htan1 : tan θ ≤ 1 := by
      have : 1 / (100 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
      linarith only [htanθ_ub, this]
    linarith only [hfit_eq, hseg_ge, hx_div, htan1, hq3]
  have hm_ge100 : 100 ≤ m := by
    have : (100 : ℝ) ≤ (m : ℝ) := by linarith only [hm_lb, hq3]
    exact_mod_cast this
  have hR_lb_q3 : 1 / 500000 * q ^ 3 ≤ (quadR θ s m : ℝ) := by
    have h1c_lb : 3 / 8 * (1 / (200 * q)) ^ 2 ≤ 1 - cos θ := by
      have h1 := one_sub_cos_ge_tan_sq (le_of_lt hθ_pos) (by linarith)
      have h2 : (1 / (200 * q)) ^ 2 ≤ tan θ ^ 2 := by
        nlinarith only [hθ_lo, (by positivity : (0 : ℝ) ≤ 1 / (200 * q))]
      linarith only [h1, h2]
    have hR_ge : ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s ≤ (quadR θ s m : ℝ) := by
      unfold quadR quadIVal; push_cast
      have := Nat.le_ceil (((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s)
      linarith only [this]
    have hm1_ge : 4 / 5 * q ^ 3 ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; linarith only [hm_lb, hq3]
    have hnum : (4 / 5 * q ^ 3) * (3 / 8 * (1 / (200 * q)) ^ 2) ≤
        ((m - 1 : ℕ) : ℝ) * (1 - cos θ) :=
      mul_le_mul hm1_ge h1c_lb (by positivity) (by positivity)
    have hdiv : (4 / 5 * q ^ 3) * (3 / 8 * (1 / (200 * q)) ^ 2) / (7 / 2 / q ^ 2) ≤
        ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s :=
      div_le_div₀ (by positivity) hnum hd2_pos hd2_hi35
    have hid : (4 / 5 * q ^ 3) * (3 / 8 * (1 / (200 * q)) ^ 2) / (7 / 2 / q ^ 2) =
        3 / 1400000 * q ^ 3 := by field_simp; ring
    linarith only [hR_ge, hdiv, hid, hq3]
  have hY_le_YN : Y ≤ quadYNext Y x_off θ s m := by
    unfold quadYNext
    have ha : 0 ≤ (quadR θ s m : ℝ) := Nat.cast_nonneg _
    have hb : 0 ≤ (x_off + 1) * tan θ := mul_nonneg (by linarith only [hx0]) (le_of_lt htanθ_pos)
    have hc : 0 ≤ (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) :=
      mul_nonneg (by linarith only [div_nonneg h1c_nn (le_of_lt hd2_pos)]) hsec_nn
    linarith only [ha, hb, hc]
  exact ⟨hθs, hY_le, hm_ge100, hd2_lo, hd2_hi, hdtan_ub, hdtan_nn, hR_lb_q3, hY_le_YN⟩

private lemma loop_stop_gap {q W₀ s Y θ x_off : ℝ} {m g : ℕ}
    (hq : 128 ≤ q) (hW0_hi : W₀ ≤ q ^ 3 + 3)
    (hs0 : 0 < s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < π / 2) (htanθ_ub : tan θ ≤ 1 / (100 * q))
    (hθs : θ + s ≤ 1 / 4) (hY_le : Y ≤ q ^ 4)
    (hx0 : 0 ≤ x_off) (hx_hi : x_off ≤ quadD2 θ s)
    (hd2_lo : 1 / (2 * q ^ 2) ≤ quadD2 θ s) (hd2_hi : quadD2 θ s ≤ 4 / q ^ 2)
    (hg_ub : (g : ℝ) ≤ 3 * q ^ 2)
    (htanNext_nn : 0 ≤ quadTanNext θ s) (htanNext_ub : quadTanNext θ s ≤ 2 / (100 * q))
    (hfit_eq : x_off / cos θ + (m : ℝ) + tan θ = (W₀ + Y * tan s) * cos s / cos (θ + s))
    (hstop : q ^ 4 < (quadYNext Y x_off θ s m + (g : ℝ)) +
      ((W₀ + (quadYNext Y x_off θ s m + (g : ℝ)) * tan s) /
        (1 - tan (arctan (quadTanNext θ s)) * tan s)) * tan (arctan (quadTanNext θ s))) :
    q ^ 4 - Y ≤ 3 * q ^ 3 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, _⟩ := q_pows hq
  have hq23 : 6 * q ^ 2 + 3 ≤ q ^ 3 := by nlinarith only [hq, hq2, hq3]
  have hθ_ub : θ ≤ 1 / (100 * q) :=
    angle_le_of_tan_le hθ_pos hθ_lt htanθ_ub
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq])
  have hcθ_ge : 7 / 8 ≤ cos θ :=
    cos_pos_of_small θ (by rw [abs_of_nonneg (le_of_lt hθ_pos)]; linarith)
  have hcs_ge : 7 / 8 ≤ cos s :=
    cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hcθs_ge : 7 / 8 ≤ cos (θ + s) :=
    cos_pos_of_small (θ + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hcθ_pos : 0 < cos θ := by linarith
  have hcs_pos : 0 < cos s := by linarith
  have hcθs_pos : 0 < cos (θ + s) := by linarith
  have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.two_le_pi])
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  have hd2_pos : 0 < quadD2 θ s := div_pos hs_pos hcθs_pos
  have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have hW_hi : W₀ + Y * tan s ≤ 2 * q ^ 3 := by
    have h1 : Y * tan s ≤ q ^ 4 * (3 / q ^ 2) :=
      mul_le_mul hY_le htans_hi (le_of_lt htans_pos) (by positivity)
    have hid : q ^ 4 * (3 / q ^ 2) = 3 * q ^ 2 := by field_simp
    linarith only [hW0_hi, h1, hid, hq23, hq2]
  have hm_hi : (m : ℝ) ≤ 3 * q ^ 3 := by
    have htanθ_nn : 0 ≤ tan θ := by
      rw [tan_eq_sin_div_cos]
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos)
        (by linarith [Real.two_le_pi])) (le_of_lt hcθ_pos)
    have h1 : (m : ℝ) ≤ (W₀ + Y * tan s) * cos s / cos (θ + s) := by
      have : 0 ≤ x_off / cos θ := div_nonneg hx0 (le_of_lt hcθ_pos)
      linarith only [hfit_eq, this, htanθ_nn]
    have h2 : (W₀ + Y * tan s) * cos s / cos (θ + s) ≤ 2 * q ^ 3 / (7 / 8) := by
      have hW_nn : 0 ≤ W₀ + Y * tan s := by
        have ha : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hb : 0 ≤ x_off / cos θ := div_nonneg hx0 (le_of_lt hcθ_pos)
        have hseg : 0 ≤ (W₀ + Y * tan s) * cos s / cos (θ + s) := by
          linarith only [hfit_eq, ha, hb, htanθ_nn]
        rcases div_nonneg_iff.mp hseg with ⟨hnum, _⟩ | ⟨_, hden⟩
        · exact nonneg_of_mul_nonneg_left hnum hcs_pos
        · linarith only [hden, hcθs_pos]
      have hnum : (W₀ + Y * tan s) * cos s ≤ 2 * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left (cos_le_one s) hW_nn; linarith only [this, hW_hi]
      exact div_le_div₀ (by positivity) hnum (by norm_num) hcθs_ge
    linarith only [h1, h2, hq3]
  have h1c_ub : 1 - cos θ ≤ 1 / (20000 * q ^ 2) := by
    have h1 := cos_ge_one_sub_sq_div_two θ
    have h2 : θ ^ 2 ≤ (1 / (100 * q)) ^ 2 := by nlinarith only [hθ_pos, hθ_ub]
    have hid : (1 / (100 * q)) ^ 2 / 2 = 1 / (20000 * q ^ 2) := by ring
    linarith only [h1, h2, hid]
  have h1c_d2 : (1 - cos θ) / quadD2 θ s ≤ 1 / 10000 := by
    rw [div_le_iff₀ hd2_pos]
    have h1 : 1 / (20000 * q ^ 2) = 1 / 10000 * (1 / (2 * q ^ 2)) := by ring
    have h2 := mul_le_mul_of_nonneg_left hd2_lo (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    linarith only [h1c_ub, h1, h2]
  have hR_ub : (quadR θ s m : ℝ) ≤ q ^ 3 := by
    unfold quadR quadIVal; push_cast
    have hnn : 0 ≤ ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1c_nn) (le_of_lt hd2_pos)
    have hceil := le_of_lt (Nat.ceil_lt_add_one hnn)
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
    have h1 : ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s ≤ 3 * q ^ 3 * (1 / 10000) := by
      have hid : ((m - 1 : ℕ) : ℝ) * (1 - cos θ) / quadD2 θ s =
          ((m - 1 : ℕ) : ℝ) * ((1 - cos θ) / quadD2 θ s) := by ring
      rw [hid]
      exact mul_le_mul (le_trans hm1 hm_hi) h1c_d2 (div_nonneg h1c_nn (le_of_lt hd2_pos))
        (by positivity)
    linarith only [hceil, h1, hq3]
  set YEnd := quadYNext Y x_off θ s m + (g : ℝ)
  have hΔY_ub : YEnd - Y ≤ 2 * q ^ 3 := by
    dsimp only [YEnd]; unfold quadYNext
    have hx1 : x_off ≤ 1 := by
      have : 4 / q ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq2]
      linarith only [hx_hi, hd2_hi, this]
    have htanθ_nn : 0 ≤ tan θ := by
      rw [tan_eq_sin_div_cos]
      exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos)
        (by linarith [Real.two_le_pi])) (le_of_lt hcθ_pos)
    have htan1 : tan θ ≤ 1 := by
      have : 1 / (100 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
      linarith only [htanθ_ub, this]
    have hsec1 : 1 / cos θ - 1 ≤ 1 := by
      have : 1 / cos θ ≤ 8 / 7 := by
        rw [div_le_div_iff₀ hcθ_pos (by norm_num)]; linarith only [hcθ_ge]
      linarith only [this]
    have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
      have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith only [this]
    have h1 : (x_off + 1) * tan θ ≤ 2 := by nlinarith only [hx0, hx1, htanθ_nn, htan1]
    have h2 : (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) ≤ 2 := by
      have ha : 0 ≤ (1 - cos θ) / quadD2 θ s := div_nonneg h1c_nn (le_of_lt hd2_pos)
      nlinarith only [ha, h1c_d2, hsec_nn, hsec1]
    linarith only [hR_ub, hg_ub, h1, h2, hq23, hq2]
  rw [tan_arctan] at hstop
  have hxG_end_ub :
      ((W₀ + YEnd * tan s) / (1 - quadTanNext θ s * tan s)) * quadTanNext θ s ≤ q ^ 3 := by
    have hq34 : 2 * q ^ 3 ≤ q ^ 4 := by
      have : q ^ 4 = q * q ^ 3 := by ring
      nlinarith only [hq, hq3, this]
    have hYEnd_ub : YEnd ≤ 2 * q ^ 4 := by linarith only [hY_le, hΔY_ub, hq34]
    have hWEnd_ub : W₀ + YEnd * tan s ≤ 2 * q ^ 3 := by
      have h1 : YEnd * tan s ≤ 2 * q ^ 4 * (3 / q ^ 2) :=
        mul_le_mul hYEnd_ub htans_hi (le_of_lt htans_pos) (by positivity)
      have hid : 2 * q ^ 4 * (3 / q ^ 2) = 6 * q ^ 2 := by field_simp; ring
      linarith only [hW0_hi, h1, hid, hq23]
    have h1sub_ge : 1 / 2 ≤ 1 - quadTanNext θ s * tan s := by
      have h1 : quadTanNext θ s * tan s ≤ 2 / (100 * q) * (3 / q ^ 2) :=
        mul_le_mul htanNext_ub htans_hi (le_of_lt htans_pos) (by positivity)
      have h2 : 2 / (100 * q) * (3 / q ^ 2) ≤ 1 / 2 := by
        rw [show 2 / (100 * q) * (3 / q ^ 2) = 6 / (100 * q ^ 3) by ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq3]
      linarith only [h1, h2]
    have hdiv : (W₀ + YEnd * tan s) / (1 - quadTanNext θ s * tan s) ≤ 4 * q ^ 3 := by
      rw [div_le_iff₀ (by linarith only [h1sub_ge])]; nlinarith only [hWEnd_ub, h1sub_ge, hq3]
    have htan1 : quadTanNext θ s ≤ 1 / 4 := by
      have : 2 / (100 * q) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq]
      linarith only [htanNext_ub, this]
    exact le_trans (mul_le_mul hdiv htan1 htanNext_nn (by positivity)) (by linarith only [hq3])
  linarith only [hstop, hΔY_ub, hxG_end_ub]

private def packTrapezoidLoop (q W₀ s : ℝ)
    (hq : 128 ≤ q) (hW0_lo : q ^ 3 ≤ W₀) (hW0_hi : W₀ ≤ q ^ 3 + 3)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hsin_lo : 1 / (2 * q ^ 2) ≤ sin s) (htans_hi : tan s ≤ 3 / q ^ 2) :
    (rem k : ℕ) → (Y θ x_off : ℝ) → (m : ℕ) →
    (hrem : rem + k = ⌊(1000000 : ℝ) * q⌋₊) →
    (hY0 : 0 ≤ Y) →
    (hY_reach : (k : ℝ) * (1 / 500000 * q ^ 3) ≤ Y) →
    (hθ_lo : 1 / (200 * q) ≤ tan θ) →
    (hθ_hi : tan θ ≤ (1 / 200 + (k : ℝ) / (200000000 * q)) / q) →
    (hθ_pos : 0 < θ) →
    (hθ_lt : θ < π / 2) →
    (hx0 : 0 ≤ x_off) →
    (hx_hi : x_off ≤ quadD2 θ s) →
    (hfit_eq : x_off / cos θ + (m : ℝ) + tan θ = (W₀ + Y * tan s) * cos s / cos (θ + s)) →
    (hyG_le : Y + ((W₀ + Y * tan s) / (1 - tan θ * tan s)) * tan θ ≤ q ^ 4) →
    {P : Packing {p | 0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ q ^ 4} //
      (q ^ 4 * W₀ + (q ^ 4) ^ 2 * tan s / 2 - areaBelow W₀ s Y θ) - (P.n : ℝ) ≤
      50 * q ^ 3 + 20 * (q ^ 4 - Y) / q + 50 * (rem : ℝ) * q ^ 2}
  | 0, k, Y, θ, x_off, m, hrem, hY0, hY_reach, hθ_lo, hθ_hi, hθ_pos, hθ_lt,
      hx0, hx_hi, hfit_eq, hyG_le =>
    False.elim (by
      have hq_pos : 0 < q := by linarith
      obtain ⟨_, hq3, _⟩ := q_pows hq
      have hk_ge : 1000000 * q - 1 < (k : ℝ) := by
        have : k = ⌊(1000000 : ℝ) * q⌋₊ := by omega
        rw [this]
        exact Nat.sub_one_lt_floor _
      have hY_gt : q ^ 4 < Y := by
        have h1 : (1000000 * q - 1) * (1 / 500000 * q ^ 3) < (k : ℝ) * (1 / 500000 * q ^ 3) :=
          mul_lt_mul_of_pos_right hk_ge (by positivity)
        have hid : (1000000 * q - 1) * (1 / 500000 * q ^ 3) =
            2 * q ^ 4 - 1 / 500000 * q ^ 3 := by ring
        have hq34 : q ^ 3 ≤ q ^ 4 := by
          have : q ^ 4 = q * q ^ 3 := by ring
          nlinarith only [hq, hq3, this]
        linarith only [hY_reach, h1, hid, hq3, hq34]
      have hcs_ge : 7 / 8 ≤ cos s :=
        cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
      have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
      have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos (by linarith)
      have htanθ_pos : 0 < tan θ := lt_of_lt_of_le (by positivity) hθ_lo
      have hk_ub : (k : ℝ) ≤ 1000000 * q := by
        have : k = ⌊(1000000 : ℝ) * q⌋₊ := by omega
        rw [this]; exact Nat.floor_le (by positivity)
      have htanθ_ub : tan θ ≤ 1 / (100 * q) := by
        have h1 : (k : ℝ) / (200000000 * q) ≤ 1 / 200 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk_ub]
        have h2 : (1 / 200 + (k : ℝ) / (200000000 * q)) / q ≤ 1 / (100 * q) := by
          rw [show (1 : ℝ) / (100 * q) = (1 / 100) / q by ring]
          exact div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hq_pos)
        linarith only [hθ_hi, h2]
      have h1sub_pos : 0 < 1 - tan θ * tan s := by
        have h1 : tan θ * tan s ≤ 1 / (100 * q) * (3 / q ^ 2) :=
          mul_le_mul htanθ_ub htans_hi (le_of_lt htans_pos) (by positivity)
        have h2 : 1 / (100 * q) * (3 / q ^ 2) < 1 := by
          rw [show 1 / (100 * q) * (3 / q ^ 2) = 3 / (100 * q ^ 3) by ring]
          rw [div_lt_one (by positivity)]; linarith only [hq3]
        linarith only [h1, h2]
      have hxG_pos : 0 < (W₀ + Y * tan s) / (1 - tan θ * tan s) :=
        div_pos (by linarith only [hW0_lo, hq3, mul_nonneg hY0 (le_of_lt htans_pos)]) h1sub_pos
      have : 0 < ((W₀ + Y * tan s) / (1 - tan θ * tan s)) * tan θ := mul_pos hxG_pos htanθ_pos
      linarith only [hY_gt, hyG_le, this])
  | rem + 1, k, Y, θ, x_off, m, hrem, hY0, hY_reach, hθ_lo, hθ_hi, hθ_pos, hθ_lt,
      hx0, hx_hi, hfit_eq, hyG_le => by
    have hq_pos : 0 < q := by linarith
    obtain ⟨hq2, hq3, _⟩ := q_pows hq
    have hk_ub : (k : ℝ) ≤ 1000000 * q := by
      have : k ≤ ⌊(1000000 : ℝ) * q⌋₊ := by omega
      exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le (by positivity))
    have htanθ_ub : tan θ ≤ 1 / (100 * q) := by
      have h1 : (k : ℝ) / (200000000 * q) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk_ub]
      have h2 : (1 / 200 + (k : ℝ) / (200000000 * q)) / q ≤ 1 / (100 * q) := by
        rw [show (1 : ℝ) / (100 * q) = (1 / 100) / q by ring]
        exact div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hq_pos)
      linarith only [hθ_hi, h2]
    obtain ⟨hθs, hY_le, hm_ge100, hd2_lo, hd2_hi, hdtan_ub, hdtan_nn, hR_lb_q3, hY_le_YN⟩ :=
      loop_step_bounds hq hW0_lo hs0 hs1 hsin_lo htans_hi hY0 hθ_lo htanθ_ub hθ_pos hθ_lt
        hx0 hx_hi hfit_eq hyG_le
    have hcs_ge : 7 / 8 ≤ cos s :=
      cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
    have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
    have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos (by linarith)
    have htanθ_pos : 0 < tan θ := lt_of_lt_of_le (by positivity) hθ_lo
    set θNext := arctan (quadTanNext θ s)
    have htanNext_eq : tan θNext = quadTanNext θ s := tan_arctan _
    have hθNext_pos : 0 < θNext := by
      dsimp only [θNext]; rw [← arctan_zero]
      exact arctan_strictMono (by linarith only [htanθ_pos, hdtan_nn])
    have hθNext_lt : θNext < π / 2 := arctan_lt_pi_div_two _
    have htanNext_hi_rec :
        tan θNext ≤ (1 / 200 + ((k + 1 : ℕ) : ℝ) / (200000000 * q)) / q := by
      rw [htanNext_eq]
      push_cast
      have hid : (1 / 200 + ((k : ℝ) + 1) / (200000000 * q)) / q =
          (1 / 200 + (k : ℝ) / (200000000 * q)) / q + 1 / (200000000 * q ^ 2) := by
        field_simp; ring
      linarith only [hθ_hi, hdtan_ub, hid]
    have htanNext_ub : quadTanNext θ s ≤ 2 / (100 * q) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 1000000 * q := by
        have : k + 1 ≤ ⌊(1000000 : ℝ) * q⌋₊ := by omega
        exact le_trans (Nat.cast_le.mpr this) (Nat.floor_le (by positivity))
      have h1 : ((k + 1 : ℕ) : ℝ) / (200000000 * q) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk1]
      have h2 : (1 / 200 + ((k + 1 : ℕ) : ℝ) / (200000000 * q)) / q ≤ 1 / (100 * q) := by
        rw [show (1 : ℝ) / (100 * q) = (1 / 100) / q by ring]
        exact div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hq_pos)
      have h3 : 1 / (100 * q) ≤ 2 / (100 * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
      linarith only [htanNext_hi_rec, htanNext_eq, h2, h3]
    have htanNext_nn : 0 ≤ quadTanNext θ s := by linarith only [htanθ_pos, hdtan_nn]
    have hθNext_ub : θNext ≤ 1 / (50 * q) := by
      have h2 : 2 / (100 * q) = 1 / (50 * q) := by ring
      have h14 : 1 / (50 * q) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq]
      exact angle_le_of_tan_le hθNext_pos hθNext_lt (by rw [htanNext_eq, ← h2]; exact htanNext_ub)
        h14
    have hs_ub : s ≤ 3 / q ^ 2 :=
      le_trans (tan_ge_self_of_small (le_of_lt hs0) (by linarith)) htans_hi
    have hθNext_s : θNext + s ≤ 1 / 4 := by
      have h1 : 1 / (50 * q) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq]
      have h2 : 3 / q ^ 2 ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2]
      linarith only [hθNext_ub, hs_ub, h1, h2]
    have hcNext_ge : 7 / 8 ≤ cos θNext :=
      cos_pos_of_small θNext (by rw [abs_of_nonneg (le_of_lt hθNext_pos)]; linarith)
    have hcNexts_ge : 7 / 8 ≤ cos (θNext + s) :=
      cos_pos_of_small (θNext + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hcNext_pos : 0 < cos θNext := by linarith
    have hcNexts_pos : 0 < cos (θNext + s) := by linarith
    have hd2Next_lo : 1 / (2 * q ^ 2) ≤ quadD2 θNext s := by
      unfold quadD2
      calc
        1 / (2 * q ^ 2) ≤ sin s := hsin_lo
        _ ≤ sin s / cos (θNext + s) :=
          (le_div_iff₀ hcNexts_pos).mpr (by nlinarith only [hs_pos, cos_le_one (θNext + s)])
    have hd2Next_pos : 0 < quadD2 θNext s := div_pos hs_pos hcNexts_pos
    set YNext := quadYNext Y x_off θ s m
    set LNext := (W₀ + YNext * tan s) * cos s / cos (θNext + s) - quadTanNext θ s
    set mNext : ℕ := ⌈LNext⌉₊
    set g : ℕ := ⌈((mNext : ℝ) - LNext) / quadD2 θNext s⌉₊
    set YEnd := YNext + (g : ℝ)
    set LEnd := (W₀ + YEnd * tan s) * cos s / cos (θNext + s) - quadTanNext θ s
    set xOffNext := (LEnd - (mNext : ℝ)) * cos θNext
    have h1subNext_pos : 0 < 1 - tan θNext * tan s := by
      rw [htanNext_eq]
      have h1 : quadTanNext θ s * tan s ≤ 2 / (100 * q) * (3 / q ^ 2) :=
        mul_le_mul htanNext_ub htans_hi (le_of_lt htans_pos) (by positivity)
      have h2 : 2 / (100 * q) * (3 / q ^ 2) < 1 := by
        rw [show 2 / (100 * q) * (3 / q ^ 2) = 6 / (100 * q ^ 3) by ring]
        rw [div_lt_one (by positivity)]; linarith only [hq3]
      linarith only [h1, h2]
    have hLNext_nn : 0 ≤ LNext := by
      dsimp only [LNext]
      have hYN_nn : 0 ≤ YNext := by linarith only [hY0, hY_le_YN]
      have h1 : 7 / 8 * q ^ 3 ≤ (W₀ + YNext * tan s) * cos s / cos (θNext + s) := by
        rw [le_div_iff₀ hcNexts_pos]
        have ha : 7 / 8 * q ^ 3 * cos (θNext + s) ≤ 7 / 8 * q ^ 3 := by
          have := mul_le_mul_of_nonneg_left (cos_le_one (θNext + s))
            (by positivity : 0 ≤ 7 / 8 * q ^ 3)
          linarith only [this]
        have hWnn : 0 ≤ W₀ + YNext * tan s := by
          linarith only [hW0_lo, hq3, mul_nonneg hYN_nn (le_of_lt htans_pos)]
        have hb : q ^ 3 * (7 / 8) ≤ (W₀ + YNext * tan s) * cos s :=
          mul_le_mul (by linarith only [hW0_lo, mul_nonneg hYN_nn (le_of_lt htans_pos)]) hcs_ge
            (by norm_num) hWnn
        linarith only [ha, hb]
      have h2 : quadTanNext θ s ≤ 1 := by
        have : 2 / (100 * q) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hq]
        linarith only [htanNext_ub, this]
      linarith only [h1, h2, hq3]
    have hg_ub : (g : ℝ) ≤ 3 * q ^ 2 := by
      dsimp only [g]
      have hdiff_nn : 0 ≤ ((mNext : ℝ) - LNext) / quadD2 θNext s :=
        div_nonneg (by dsimp only [mNext]; linarith [Nat.le_ceil LNext]) (le_of_lt hd2Next_pos)
      have hdiff_le1 : (mNext : ℝ) - LNext ≤ 1 := by
        dsimp only [mNext]; linarith [Nat.ceil_lt_add_one hLNext_nn]
      have hceil := le_of_lt (Nat.ceil_lt_add_one hdiff_nn)
      have hdiv : ((mNext : ℝ) - LNext) / quadD2 θNext s ≤ 1 / (1 / (2 * q ^ 2)) :=
        div_le_div₀ (by norm_num) hdiff_le1 (by positivity) hd2Next_lo
      have hid : 1 / (1 / (2 * q ^ 2)) = 2 * q ^ 2 := by field_simp
      linarith only [hceil, hdiv, hid, hq2]
    by_cases hstop : YEnd + ((W₀ + YEnd * tan s) / (1 - tan θNext * tan s)) * tan θNext ≤ q ^ 4
    · have hLEnd_eq : LEnd = LNext + (g : ℝ) * quadD2 θNext s := by
        dsimp only [LEnd, LNext, YEnd]
        unfold quadD2
        rw [tan_eq_sin_div_cos]
        field_simp [ne_of_gt hcNexts_pos, (by linarith : cos s ≠ 0)]
        ring
      have hxOff_nn : 0 ≤ xOffNext := by
        dsimp only [xOffNext]
        refine mul_nonneg ?_ (le_of_lt hcNext_pos)
        rw [hLEnd_eq]
        have h1 : ((mNext : ℝ) - LNext) / quadD2 θNext s ≤ (g : ℝ) := by
          dsimp only [g]; exact Nat.le_ceil _
        have h2 := (div_le_iff₀ hd2Next_pos).mp h1
        linarith only [h2]
      have hxOff_hi : xOffNext ≤ quadD2 θNext s := by
        dsimp only [xOffNext]
        have hdiff_nn : 0 ≤ ((mNext : ℝ) - LNext) / quadD2 θNext s :=
          div_nonneg (by dsimp only [mNext]; linarith [Nat.le_ceil LNext]) (le_of_lt hd2Next_pos)
        have hg_lt : (g : ℝ) ≤ ((mNext : ℝ) - LNext) / quadD2 θNext s + 1 := by
          dsimp only [g]; exact le_of_lt (Nat.ceil_lt_add_one hdiff_nn)
        have hmul := mul_le_mul_of_nonneg_right hg_lt (le_of_lt hd2Next_pos)
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd2Next_pos), one_mul] at hmul
        have hle_d2 : LEnd - (mNext : ℝ) ≤ quadD2 θNext s := by rw [hLEnd_eq]; linarith only [hmul]
        have h1 : (LEnd - (mNext : ℝ)) * cos θNext ≤ quadD2 θNext s * cos θNext :=
          mul_le_mul_of_nonneg_right hle_d2 (le_of_lt hcNext_pos)
        have h2 : quadD2 θNext s * cos θNext ≤ quadD2 θNext s := by
          have := mul_le_mul_of_nonneg_left (cos_le_one θNext) (le_of_lt hd2Next_pos)
          linarith only [this]
        exact le_trans h1 h2
      have hfitNext_eq :
          xOffNext / cos θNext + (mNext : ℝ) + tan θNext =
          (W₀ + YEnd * tan s) * cos s / cos (θNext + s) := by
        dsimp only [xOffNext, LEnd]
        rw [mul_div_cancel_right₀ _ (ne_of_gt hcNext_pos), htanNext_eq]
        ring
      have hYEnd_nn : 0 ≤ YEnd := by
        dsimp only [YEnd]
        have : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
        linarith only [hY0, hY_le_YN, this]
      have hYEnd_reach : ((k + 1 : ℕ) : ℝ) * (1 / 500000 * q ^ 3) ≤ YEnd := by
        push_cast
        dsimp only [YEnd, YNext]
        unfold quadYNext
        have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
        have h1c_nn : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
        have hcθ_pos : 0 < cos θ := by
          have := cos_pos_of_small θ (by rw [abs_of_nonneg (le_of_lt hθ_pos)]; linarith); linarith
        have hsec_nn : 0 ≤ 1 / cos θ - 1 := by
          have : 1 ≤ 1 / cos θ := (one_le_div hcθ_pos).mpr (cos_le_one θ); linarith
        have hd2_pos : 0 < quadD2 θ s := lt_of_lt_of_le (by positivity) hd2_lo
        have ha : 0 ≤ (x_off + 1) * tan θ :=
          mul_nonneg (by linarith only [hx0]) (le_of_lt htanθ_pos)
        have hb : 0 ≤ (1 + (1 - cos θ) / quadD2 θ s) * (1 / cos θ - 1) :=
          mul_nonneg (by linarith only [div_nonneg h1c_nn (le_of_lt hd2_pos)]) hsec_nn
        linarith only [hY_reach, hR_lb_q3, hg_nn, ha, hb]
      obtain ⟨PQ, hPQ⟩ := packQuadWithGap W₀ s Y θ x_off m g hs0 hθ_pos hθs (by omega) hx0
        (le_of_eq hfit_eq)
      obtain ⟨PRest, hPRest⟩ := packTrapezoidLoop q W₀ s hq hW0_lo hW0_hi hs0 hs1 hsin_lo htans_hi
        rem (k + 1) YEnd θNext xOffNext mNext (by omega) hYEnd_nn hYEnd_reach
        (by rw [htanNext_eq]; linarith only [hθ_lo, hdtan_nn])
        htanNext_hi_rec hθNext_pos hθNext_lt hxOff_nn hxOff_hi hfitNext_eq hstop
      let U := PQ.unionSep PRest (-tan θNext) 1 YEnd (Or.inr one_ne_zero)
        (fun p hp => by rw [htanNext_eq]; linarith [hp.2.2.2])
        (fun p hp => by linarith [hp.2.2.1])
      have hPQ_sub : ∀ p ∈ TrapSlice W₀ s Y θ YEnd (quadTanNext θ s),
          0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ q ^ 4 := by
        rintro p ⟨h1, h2, h3, h4⟩
        have h4' : p.2 ≤ YEnd + p.1 * tan θNext := by rw [htanNext_eq]; exact h4
        have hp_le_xG : p.1 ≤ (W₀ + YEnd * tan s) / (1 - tan θNext * tan s) := by
          rw [le_div_iff₀ h1subNext_pos]
          have h2' : p.2 * tan s ≤ (YEnd + p.1 * tan θNext) * tan s :=
            mul_le_mul_of_nonneg_right h4' (le_of_lt htans_pos)
          linarith only [h2, h2']
        have hp2_le : p.2 ≤ q ^ 4 := by
          have htan_nn : 0 ≤ tan θNext := by rw [htanNext_eq]; exact htanNext_nn
          have := mul_le_mul_of_nonneg_right hp_le_xG htan_nn
          linarith only [h4', this, hstop]
        exact ⟨h1, h2, h3, hp2_le⟩
      have hPRest_sub : ∀ p : ℝ × ℝ, (0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧
          YEnd + p.1 * tan θNext ≤ p.2 ∧ p.2 ≤ q ^ 4) →
          0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y + p.1 * tan θ ≤ p.2 ∧ p.2 ≤ q ^ 4 := by
        rintro p ⟨h1, h2, h3, h4⟩
        have hY_le_YEnd : Y ≤ YEnd := by
          dsimp only [YEnd]; have : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
          linarith only [hY_le_YN, this]
        have htan_le : p.1 * tan θ ≤ p.1 * tan θNext := by
          rw [htanNext_eq]
          exact mul_le_mul_of_nonneg_left (by linarith only [hdtan_nn]) h1
        exact ⟨h1, h2, by linarith only [h3, hY_le_YEnd, htan_le], h4⟩
      refine ⟨U.mono (fun p hp => by
        rcases hp with hp | hp; exact hPQ_sub p hp; exact hPRest_sub p hp), ?_⟩
      have hwQ := quad_waste_bound hq hW0_lo hW0_hi hs0 hs1 hsin_lo htans_hi hθ_pos hθ_lt htanθ_ub
        hY0 hY_le hm_ge100 hx0 hx_hi hg_ub hfit_eq
      have hUn : (U.n : ℝ) = (PQ.n : ℝ) + (PRest.n : ℝ) := by
        simp only [U, Packing.unionSep, Packing.unionDisj, Nat.cast_add]
      have hrem_cast : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; rfl
      have htele : 20 * (YEnd - Y) / q + 20 * (q ^ 4 - YEnd) / q = 20 * (q ^ 4 - Y) / q := by ring
      dsimp only [Packing.mono]
      rw [hUn, hPQ, hrem_cast]
      linarith only [hwQ, hPRest, htele]
    · push Not at hstop
      have hY_gap : q ^ 4 - Y ≤ 3 * q ^ 3 :=
        loop_stop_gap hq hW0_hi hs0 htans_hi hθ_pos hθ_lt htanθ_ub hθs hY_le hx0 hx_hi
          hd2_lo hd2_hi hg_ub htanNext_nn htanNext_ub hfit_eq hstop
      obtain ⟨PBot, hPBot⟩ := packBotRegion hq hW0_lo hW0_hi hs0 hs1 htans_hi hθ_pos hθ_lt
        (by
          have : 1 / (100 * q) ≤ 2 / (100 * q) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq]
          linarith only [htanθ_ub, this])
        hY0 hY_gap hyG_le
      refine ⟨PBot, ?_⟩
      have hnn1 : 0 ≤ 20 * (q ^ 4 - Y) / q :=
        div_nonneg (by linarith only [hY_le]) (le_of_lt hq_pos)
      have hnn2 : 0 ≤ 50 * ((rem + 1 : ℕ) : ℝ) * q ^ 2 := by positivity
      linarith only [hPBot, hnn1, hnn2]

private lemma trap_top_waste {q W₀ s Y₀ θ₀ : ℝ} {M₀ : ℕ}
    (hq : 128 ≤ q) (hW0_lo : q ^ 3 ≤ W₀) (hW0_hi : W₀ ≤ q ^ 3 + 3)
    (htans_pos : 0 < tan s) (htans_hi : tan s ≤ 3 / q ^ 2)
    (htanθ0 : tan θ₀ = 1 / (200 * q))
    (h1sub0_ge : 1 / 2 ≤ 1 - tan θ₀ * tan s)
    (hY0_nn : 0 ≤ Y₀) (hY0_ub : Y₀ ≤ 2 * q ^ 2)
    (hM0 : M₀ = ⌊W₀⌋₊) :
    areaBelow W₀ s Y₀ θ₀ -
      ((∑ j ∈ Finset.range M₀, ⌊Y₀ + (j : ℝ) * tan θ₀⌋₊ : ℕ) : ℝ) ≤ 10 * q ^ 3 := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨hq2, hq3, hq6⟩ := q_pows hq
  have hq23 : 6 * q ^ 2 + 3 ≤ q ^ 3 := by nlinarith only [hq, hq2, hq3]
  have hsum_lb :
      (M₀ : ℝ) * (Y₀ - 1) + (M₀ : ℝ) * ((M₀ : ℝ) - 1) / 2 * tan θ₀ ≤
      ((∑ j ∈ Finset.range M₀, ⌊Y₀ + (j : ℝ) * tan θ₀⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have h1 : ∑ j ∈ Finset.range M₀, (Y₀ + (j : ℝ) * tan θ₀ - 1) ≤
        ∑ j ∈ Finset.range M₀, (⌊Y₀ + (j : ℝ) * tan θ₀⌋₊ : ℝ) := by
      refine Finset.sum_le_sum fun j _ => le_of_lt (Nat.sub_one_lt_floor _)
    have h2 : ∑ j ∈ Finset.range M₀, (Y₀ + (j : ℝ) * tan θ₀ - 1) =
        (M₀ : ℝ) * (Y₀ - 1) + (M₀ : ℝ) * ((M₀ : ℝ) - 1) / 2 * tan θ₀ := by
      have hrw : ∀ j ∈ Finset.range M₀,
          Y₀ + (j : ℝ) * tan θ₀ - 1 = (Y₀ - 1) + (j : ℝ) * tan θ₀ := fun j _ => by ring
      rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, sum_range_cast]
    linarith only [h1, h2]
  have hM0_ge : W₀ - 1 ≤ (M₀ : ℝ) := by rw [hM0]; exact le_of_lt (Nat.sub_one_lt_floor W₀)
  have hM0_le : (M₀ : ℝ) ≤ W₀ := by rw [hM0]; exact Nat.floor_le (by linarith only [hW0_lo, hq3])
  have hW0_ub2 : W₀ ≤ 2 * q ^ 3 := by linarith only [hW0_hi, hq3]
  have hterm1 : W₀ * Y₀ - (M₀ : ℝ) * (Y₀ - 1) ≤ 3 * q ^ 3 := by
    have h1 : (W₀ - (M₀ : ℝ)) * Y₀ ≤ 2 * q ^ 2 := by nlinarith only [hM0_ge, hY0_nn, hY0_ub]
    have h2 : W₀ * Y₀ - (M₀ : ℝ) * (Y₀ - 1) = (W₀ - (M₀ : ℝ)) * Y₀ + (M₀ : ℝ) := by ring
    linarith only [h1, h2, hM0_le, hW0_ub2, hq23, hq2]
  have hterm2 : Y₀ ^ 2 * tan s / 2 ≤ q ^ 3 := by
    have h1 : Y₀ ^ 2 ≤ (2 * q ^ 2) ^ 2 := by nlinarith only [hY0_nn, hY0_ub]
    have h2 := mul_le_mul h1 htans_hi (le_of_lt htans_pos) (by positivity)
    have hid : (2 * q ^ 2) ^ 2 * (3 / q ^ 2) / 2 = 6 * q ^ 2 := by field_simp; ring
    linarith only [h2, hid, hq23]
  have hterm3 : (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / (2 * (1 - tan θ₀ * tan s)) -
      (M₀ : ℝ) * ((M₀ : ℝ) - 1) / 2 * tan θ₀ ≤ 6 * q ^ 3 := by
    have hYts : Y₀ * tan s ≤ 6 := by
      have h1 := mul_le_mul hY0_ub htans_hi (le_of_lt htans_pos) (by positivity)
      have hid : 2 * q ^ 2 * (3 / q ^ 2) = 6 := by field_simp; ring
      linarith only [h1, hid]
    have h1sub_inv : 1 / (1 - tan θ₀ * tan s) ≤ 1 + 1 / q ^ 3 := by
      rw [div_le_iff₀ (by linarith only [h1sub0_ge])]
      have hts : tan θ₀ * tan s ≤ 3 / (200 * q ^ 3) := by
        rw [htanθ0]
        have h1 := mul_le_mul_of_nonneg_left htans_hi (by positivity : 0 ≤ 1 / (200 * q))
        have hid : 1 / (200 * q) * (3 / q ^ 2) = 3 / (200 * q ^ 3) := by ring
        linarith only [h1, hid]
      have hprod : (1 + 1 / q ^ 3) * (1 - 3 / (200 * q ^ 3)) =
          1 + 197 / (200 * q ^ 3) - 3 / (200 * q ^ 6) := by field_simp; ring
      have hsmall : 3 / (200 * q ^ 6) ≤ 197 / (200 * q ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hq3, hq6]
      have hmono := mul_le_mul_of_nonneg_left
        (by linarith only [hts] : 1 - 3 / (200 * q ^ 3) ≤ 1 - tan θ₀ * tan s)
        (by positivity : 0 ≤ 1 + 1 / q ^ 3)
      linarith only [hprod, hsmall, hmono]
    have hnum_ub : (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2 ≤ 1 / 100 * q ^ 5 := by
      have hsq : (W₀ + Y₀ * tan s) ^ 2 ≤ (2 * q ^ 3) ^ 2 := by
        have h1 : W₀ + Y₀ * tan s ≤ 2 * q ^ 3 := by linarith only [hW0_hi, hYts, hq3]
        have h0 : 0 ≤ W₀ + Y₀ * tan s := by
          linarith only [hW0_lo, hq3, mul_nonneg hY0_nn (le_of_lt htans_pos)]
        nlinarith only [h0, h1]
      rw [htanθ0]
      have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 1 / (200 * q))
      have hid : (2 * q ^ 3) ^ 2 * (1 / (200 * q)) / 2 = 1 / 100 * q ^ 5 := by field_simp; ring
      linarith only [hmul, hid]
    have hstep : (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / (2 * (1 - tan θ₀ * tan s)) ≤
        (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2 + q ^ 2 := by
      rw [← div_div, div_eq_mul_one_div]
      have hnn : 0 ≤ (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2 := by rw [htanθ0]; positivity
      have h1 := mul_le_mul_of_nonneg_left h1sub_inv hnn
      have h2 : ((W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2) * (1 / q ^ 3) ≤ q ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hnum_ub (by positivity : 0 ≤ 1 / q ^ 3)
        have hid : 1 / 100 * q ^ 5 * (1 / q ^ 3) = 1 / 100 * q ^ 2 := by field_simp
        linarith only [ha, hid, hq2]
      have hdist : ((W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2) * (1 + 1 / q ^ 3) =
          (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2 +
          ((W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2) * (1 / q ^ 3) := by ring
      linarith only [h1, h2, hdist]
    have hdiff_sq : (W₀ + Y₀ * tan s) ^ 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1) ≤ 20 * q ^ 3 := by
      have h1 : (W₀ + Y₀ * tan s) ^ 2 ≤ (W₀ + 6) ^ 2 := by
        have h0 : 0 ≤ W₀ + Y₀ * tan s := by
          linarith only [hW0_lo, hq3, mul_nonneg hY0_nn (le_of_lt htans_pos)]
        nlinarith only [h0, hYts]
      have h2 : (W₀ - 1) * (W₀ - 2) ≤ (M₀ : ℝ) * ((M₀ : ℝ) - 1) := by
        nlinarith only [hM0_ge, hW0_lo, hq3]
      have hexp : (W₀ + 6) ^ 2 - (W₀ - 1) * (W₀ - 2) = 15 * W₀ + 34 := by ring
      linarith only [h1, h2, hexp, hW0_hi, hq3]
    have hdiff_tan : ((W₀ + Y₀ * tan s) ^ 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1)) / 2 * tan θ₀ ≤
        q ^ 3 := by
      rw [htanθ0]
      have h1 := mul_le_mul_of_nonneg_right hdiff_sq (by positivity : 0 ≤ 1 / (400 * q))
      have hid : 20 * q ^ 3 * (1 / (400 * q)) = 1 / 20 * q ^ 2 := by field_simp; ring
      have hid2 : ((W₀ + Y₀ * tan s) ^ 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1)) / 2 * (1 / (200 * q)) =
          ((W₀ + Y₀ * tan s) ^ 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1)) * (1 / (400 * q)) := by ring
      linarith only [h1, hid, hid2, hq23, hq2]
    have hsplit : (W₀ + Y₀ * tan s) ^ 2 * tan θ₀ / 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1) / 2 * tan θ₀ =
        ((W₀ + Y₀ * tan s) ^ 2 - (M₀ : ℝ) * ((M₀ : ℝ) - 1)) / 2 * tan θ₀ := by ring
    linarith only [hstep, hdiff_tan, hsplit, hq23, hq2]
  unfold areaBelow
  linarith only [hsum_lb, hterm1, hterm2, hterm3]

private def packTrapezoid (H W₀ s : ℝ)
    (hH : (2 : ℝ) ^ 28 ≤ H) (hW0_lo : H ^ ((3 : ℝ) / 4) ≤ W₀)
    (hW0_hi : W₀ ≤ H ^ ((3 : ℝ) / 4) + 3)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hsin_lo : 1 / (2 * Real.sqrt H) ≤ sin s) (htans_hi : tan s ≤ 3 / Real.sqrt H) :
    {P : Packing {p | 0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ 0 ≤ p.2 ∧ p.2 ≤ H} //
      (H * W₀ + H ^ 2 * tan s / 2) - (P.n : ℝ) ≤ 60000000 * H ^ ((3 : ℝ) / 4)} := by
  have hH_pos : 0 < H := by positivity
  set q : ℝ := H ^ ((1 : ℝ) / 4)
  have hq_pos : 0 < q := rpow_pos_of_pos hH_pos _
  have hq4 : q ^ 4 = H := by
    dsimp only [q]
    rw [← rpow_natCast, ← rpow_mul (le_of_lt hH_pos)]
    norm_num
  have hq2 : q ^ 2 = Real.sqrt H := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [q]
    rw [← rpow_natCast, ← rpow_mul (le_of_lt hH_pos)]
    norm_num
  have hq3 : q ^ 3 = H ^ ((3 : ℝ) / 4) := by
    dsimp only [q]
    rw [← rpow_natCast, ← rpow_mul (le_of_lt hH_pos)]
    norm_num
  have hq_ge : 128 ≤ q := by
    have h1 : (128 : ℝ) ^ 4 ≤ q ^ 4 := by rw [hq4]; norm_num at hH ⊢; linarith
    by_contra hlt
    push Not at hlt
    have h2 : q ^ 2 < 128 ^ 2 := by nlinarith only [hq_pos, hlt]
    have h3 : q ^ 4 < (128 : ℝ) ^ 4 := by nlinarith only [h2, sq_nonneg q]
    linarith only [h1, h3]
  obtain ⟨hq2_ge, hq3_ge, _⟩ := q_pows hq_ge
  rw [← hq3] at hW0_lo hW0_hi ⊢
  rw [← hq2] at hsin_lo htans_hi
  have hcs_ge : 7 / 8 ≤ cos s :=
    cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hcs_pos : 0 < cos s := by linarith
  have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  set θ₀ : ℝ := arctan (1 / (200 * q))
  have htanθ0 : tan θ₀ = 1 / (200 * q) := tan_arctan _
  have hθ0_pos : 0 < θ₀ := by
    dsimp only [θ₀]; rw [← arctan_zero]; exact arctan_strictMono (by positivity)
  have hθ0_lt : θ₀ < π / 2 := arctan_lt_pi_div_two _
  have hθ0_ub : θ₀ ≤ 1 / (200 * q) :=
    angle_le_of_tan_le hθ0_pos hθ0_lt (le_of_eq htanθ0)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq_ge])
  have hs_ub : s ≤ 3 / q ^ 2 :=
    le_trans (tan_ge_self_of_small (le_of_lt hs0) (by linarith)) htans_hi
  have hθ0s : θ₀ + s ≤ 1 / 4 := by
    have h1 : 1 / (200 * q) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq_ge]
    have h2 : 3 / q ^ 2 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq2_ge]
    linarith only [hθ0_ub, hs_ub, h1, h2]
  have hcθ0s_ge : 7 / 8 ≤ cos (θ₀ + s) :=
    cos_pos_of_small (θ₀ + s) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hcθ0s_pos : 0 < cos (θ₀ + s) := by linarith
  set L₀ : ℝ := W₀ * cos s / cos (θ₀ + s) - tan θ₀
  set m₀ : ℕ := ⌈L₀⌉₊
  set Y₀ : ℝ := (((m₀ : ℝ) + tan θ₀) * cos (θ₀ + s) / cos s - W₀) / tan s
  have hL0_nn : 0 ≤ L₀ := by
    dsimp only [L₀]
    have h1 : 7 / 8 * q ^ 3 ≤ W₀ * cos s / cos (θ₀ + s) := by
      rw [le_div_iff₀ hcθ0s_pos]
      have ha : 7 / 8 * q ^ 3 * cos (θ₀ + s) ≤ 7 / 8 * q ^ 3 := by
        have := mul_le_mul_of_nonneg_left (cos_le_one (θ₀ + s)) (by positivity : 0 ≤ 7 / 8 * q ^ 3)
        linarith only [this]
      have hb : q ^ 3 * (7 / 8) ≤ W₀ * cos s :=
        mul_le_mul hW0_lo hcs_ge (by norm_num) (by linarith only [hW0_lo, hq3_ge])
      linarith only [ha, hb]
    have h2 : tan θ₀ ≤ 1 := by
      rw [htanθ0]; rw [div_le_one (by positivity)]; linarith only [hq_ge]
    linarith only [h1, h2, hq3_ge]
  have hfit0 : (0 : ℝ) / cos θ₀ + (m₀ : ℝ) + tan θ₀ =
      (W₀ + Y₀ * tan s) * cos s / cos (θ₀ + s) := by
    dsimp only [Y₀]
    rw [zero_div, zero_add, div_mul_cancel₀ _ (ne_of_gt htans_pos)]
    field_simp [ne_of_gt hcs_pos, ne_of_gt hcθ0s_pos]
    ring
  have hY0_nn : 0 ≤ Y₀ := by
    dsimp only [Y₀]
    refine div_nonneg ?_ (le_of_lt htans_pos)
    have h1 : L₀ ≤ (m₀ : ℝ) := Nat.le_ceil L₀
    dsimp only [L₀] at h1
    have h2 : W₀ * cos s / cos (θ₀ + s) ≤ (m₀ : ℝ) + tan θ₀ := by linarith only [h1]
    have h3 := (div_le_iff₀ hcθ0s_pos).mp h2
    have h4 := (le_div_iff₀ hcs_pos).mpr h3
    linarith only [h4]
  have hY0_ub : Y₀ ≤ 2 * q ^ 2 := by
    dsimp only [Y₀]
    have h1 : (m₀ : ℝ) - L₀ ≤ 1 := by
      dsimp only [m₀]; exact le_of_lt (by linarith [Nat.ceil_lt_add_one hL0_nn])
    have hid : (((m₀ : ℝ) + tan θ₀) * cos (θ₀ + s) / cos s - W₀) / tan s =
        ((m₀ : ℝ) - L₀) * (cos (θ₀ + s) / sin s) := by
      dsimp only [L₀]
      rw [tan_eq_sin_div_cos s]
      field_simp [ne_of_gt hcs_pos, ne_of_gt hcθ0s_pos, ne_of_gt hs_pos]
      ring
    rw [hid]
    have h2 : cos (θ₀ + s) / sin s ≤ 1 / (1 / (2 * q ^ 2)) :=
      div_le_div₀ (by norm_num) (cos_le_one _) (by positivity) hsin_lo
    have h3 : 1 / (1 / (2 * q ^ 2)) = 2 * q ^ 2 := by field_simp
    have h5 : 0 ≤ cos (θ₀ + s) / sin s := div_nonneg (le_of_lt hcθ0s_pos) (le_of_lt hs_pos)
    have h6 := mul_le_mul h1 (by linarith only [h2, h3] : cos (θ₀ + s) / sin s ≤ 2 * q ^ 2)
      h5 (by norm_num)
    linarith only [h6]
  have h1sub0_ge : 1 / 2 ≤ 1 - tan θ₀ * tan s := by
    rw [htanθ0]
    have h1 : 1 / (200 * q) * tan s ≤ 1 / (200 * q) * (3 / q ^ 2) :=
      mul_le_mul_of_nonneg_left htans_hi (by positivity)
    have h2 : 1 / (200 * q) * (3 / q ^ 2) ≤ 1 / 2 := by
      rw [show 1 / (200 * q) * (3 / q ^ 2) = 3 / (200 * q ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hq3_ge]
    linarith only [h1, h2]
  have hyG0_le : Y₀ + ((W₀ + Y₀ * tan s) / (1 - tan θ₀ * tan s)) * tan θ₀ ≤ q ^ 4 := by
    have hW_ub : W₀ + Y₀ * tan s ≤ 2 * q ^ 3 := by
      have h1 : Y₀ * tan s ≤ 2 * q ^ 2 * (3 / q ^ 2) :=
        mul_le_mul hY0_ub htans_hi (le_of_lt htans_pos) (by positivity)
      have hid : 2 * q ^ 2 * (3 / q ^ 2) = 6 := by field_simp; ring
      linarith only [hW0_hi, h1, hid, hq3_ge]
    have hdiv : (W₀ + Y₀ * tan s) / (1 - tan θ₀ * tan s) ≤ 4 * q ^ 3 := by
      rw [div_le_iff₀ (by linarith only [h1sub0_ge])]
      nlinarith only [hW_ub, h1sub0_ge, hq3_ge]
    have htan_nn : 0 ≤ tan θ₀ := by rw [htanθ0]; positivity
    have hprod0 : ((W₀ + Y₀ * tan s) / (1 - tan θ₀ * tan s)) * tan θ₀ ≤ 4 * q ^ 3 * tan θ₀ :=
      mul_le_mul_of_nonneg_right hdiv htan_nn
    have hprod : ((W₀ + Y₀ * tan s) / (1 - tan θ₀ * tan s)) * tan θ₀ ≤
        4 * q ^ 3 * (1 / (200 * q)) := by
      calc
        ((W₀ + Y₀ * tan s) / (1 - tan θ₀ * tan s)) * tan θ₀ ≤ 4 * q ^ 3 * tan θ₀ := hprod0
        _ = 4 * q ^ 3 * (1 / (200 * q)) := by rw [htanθ0]
    have hid : 4 * q ^ 3 * (1 / (200 * q)) = 1 / 50 * q ^ 2 := by field_simp; ring
    have hq24 : 3 * q ^ 2 ≤ q ^ 4 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      nlinarith only [hq2_ge, this]
    linarith only [hY0_ub, hprod, hid, hq24, hq2_ge]
  set M₀ : ℕ := ⌊W₀⌋₊
  let hTop : ℕ → ℕ := fun j => ⌊Y₀ + (j : ℝ) * tan θ₀⌋₊
  obtain ⟨PTop, hPTop, _⟩ := packStaircase 0 (fun _ => 0) hTop M₀
  set Kmax : ℕ := ⌊(1000000 : ℝ) * q⌋₊
  obtain ⟨PLoop, hPLoop⟩ := packTrapezoidLoop q W₀ s hq_ge hW0_lo hW0_hi hs0 hs1 hsin_lo htans_hi
    Kmax 0 Y₀ θ₀ 0 m₀ (by omega) hY0_nn (by simp [hY0_nn])
    (by rw [htanθ0])
    (by
      rw [htanθ0]
      simp only [Nat.cast_zero, zero_div, add_zero]
      rw [show (1 / 200 : ℝ) / q = 1 / (200 * q) by ring])
    hθ0_pos hθ0_lt (le_refl 0)
    (div_nonneg (le_of_lt hs_pos) (le_of_lt hcθ0s_pos)) hfit0 hyG0_le
  let U := PTop.unionSep PLoop (-tan θ₀) 1 Y₀ (Or.inr one_ne_zero)
    (fun p ⟨j, _, h1, _, _, h4⟩ => by
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have htan_nn : 0 ≤ tan θ₀ := by rw [htanθ0]; positivity
      have hfl : (hTop j : ℝ) ≤ Y₀ + (j : ℝ) * tan θ₀ := by
        dsimp only [hTop]
        exact Nat.floor_le (by linarith only [hY0_nn, mul_nonneg hj_nn htan_nn])
      have hp_ge : (j : ℝ) * tan θ₀ ≤ p.1 * tan θ₀ :=
        mul_le_mul_of_nonneg_right (by linarith only [h1]) htan_nn
      linarith only [h4, hfl, hp_ge])
    (fun p hp => by linarith [hp.2.2.1])
  have hU_sub : ∀ p : ℝ × ℝ,
      (∃ j < M₀, 0 + (j : ℝ) ≤ p.1 ∧ p.1 ≤ 0 + (j : ℝ) + 1 ∧
        0 ≤ p.2 ∧ p.2 ≤ 0 + (hTop j : ℝ)) ∨
      (0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ Y₀ + p.1 * tan θ₀ ≤ p.2 ∧ p.2 ≤ q ^ 4) →
      0 ≤ p.1 ∧ p.1 ≤ W₀ + p.2 * tan s ∧ 0 ≤ p.2 ∧ p.2 ≤ H := by
    rintro p (⟨j, hj, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj1_le : (j : ℝ) + 1 ≤ W₀ :=
        le_trans (by exact_mod_cast (by omega : j + 1 ≤ M₀))
          (Nat.floor_le (by linarith only [hW0_lo, hq3_ge]))
      have htan_nn : 0 ≤ tan θ₀ := by rw [htanθ0]; positivity
      have hfl : (hTop j : ℝ) ≤ Y₀ + (j : ℝ) * tan θ₀ := by
        dsimp only [hTop]
        exact Nat.floor_le (by linarith only [hY0_nn, mul_nonneg hj_nn htan_nn])
      have hp2_le : p.2 ≤ H := by
        have h1' : (j : ℝ) * tan θ₀ ≤ W₀ * (1 / (200 * q)) := by
          rw [htanθ0]; exact mul_le_mul_of_nonneg_right (by linarith only [hj1_le]) (by positivity)
        have h2' : W₀ * (1 / (200 * q)) ≤ 2 * q ^ 2 := by
          have ha := mul_le_mul_of_nonneg_right
            (by linarith only [hW0_hi, hq3_ge] : W₀ ≤ 2 * q ^ 3)
            (by positivity : 0 ≤ 1 / (200 * q))
          have hid : 2 * q ^ 3 * (1 / (200 * q)) = 1 / 100 * q ^ 2 := by field_simp; ring
          linarith only [ha, hid, hq2_ge]
        have hq24 : 4 * q ^ 2 ≤ q ^ 4 := by
          have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
          nlinarith only [hq2_ge, this]
        rw [← hq4]; linarith only [h4, hfl, h1', h2', hY0_ub, hq24]
      exact ⟨by linarith only [h1, hj_nn],
        by linarith only [h2, hj1_le, mul_nonneg h3 (le_of_lt htans_pos)], h3, hp2_le⟩
    · have htan_nn : 0 ≤ tan θ₀ := by rw [htanθ0]; positivity
      exact ⟨h1, h2, by linarith only [h3, hY0_nn, mul_nonneg h1 htan_nn], by rw [← hq4]; exact h4⟩
  refine ⟨U.mono (fun p hp => hU_sub p hp), ?_⟩
  have hTop_waste : areaBelow W₀ s Y₀ θ₀ - (PTop.n : ℝ) ≤ 10 * q ^ 3 := by
    rw [hPTop]
    exact trap_top_waste hq_ge hW0_lo hW0_hi htans_pos htans_hi htanθ0 h1sub0_ge hY0_nn hY0_ub rfl
  have hUn : (U.n : ℝ) = (PTop.n : ℝ) + (PLoop.n : ℝ) := by
    simp only [U, Packing.unionSep, Packing.unionDisj, Nat.cast_add]
  have hKmax_le : (Kmax : ℝ) ≤ 1000000 * q := Nat.floor_le (by positivity)
  have hq4Y : 20 * (q ^ 4 - Y₀) / q ≤ 20 * q ^ 3 := by
    rw [div_le_iff₀ hq_pos]
    have h1 : 20 * q ^ 3 * q = 20 * q ^ 4 := by ring
    linarith only [hY0_nn, h1]
  have h50K : 50 * (Kmax : ℝ) * q ^ 2 ≤ 50000000 * q ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hKmax_le (by positivity : 0 ≤ 50 * q ^ 2)
    have hid : 1000000 * q * (50 * q ^ 2) = 50000000 * q ^ 3 := by ring
    have hl : 50 * (Kmax : ℝ) * q ^ 2 = (Kmax : ℝ) * (50 * q ^ 2) := by ring
    linarith only [h1, hid, hl]
  dsimp only [Packing.mono]
  rw [← hq4, hUn]
  linarith only [hTop_waste, hPLoop, hq4Y, h50K, hq3_ge]

private def packStrip (m L : ℝ)
    (hm : (2 : ℝ) ^ 28 ≤ m) (hL : 4 * m ^ ((3 : ℝ) / 4) + 4 * Real.sqrt m + 4 ≤ L) :
    {P : Packing {p | 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ L} //
      m * L - (P.n : ℝ) ≤ L * (3 / Real.sqrt m) + 120000000 * m ^ ((3 : ℝ) / 4)} := by
  have hm_pos : 0 < m := by positivity
  have hm100 : 100 ≤ m := by norm_num at hm ⊢; linarith
  have hex := exists_strip_angle hm100
  let M : ℕ := Classical.choose hex
  have hMspec := Classical.choose_spec hex
  let s : ℝ := Classical.choose hMspec
  have hsSpec := Classical.choose_spec hMspec
  have hs0 : 0 < s := hsSpec.2.1
  have hs1 : s ≤ 1 / 4 := hsSpec.2.2.1
  have hMs : (M : ℝ) * cos s + sin s = m := hsSpec.2.2.2.1
  have hsin_lo : 1 / (2 * Real.sqrt m) ≤ sin s := hsSpec.2.2.2.2.1
  have htans_hi : tan s ≤ 3 / Real.sqrt m := hsSpec.2.2.2.2.2
  have hcs_ge : 7 / 8 ≤ cos s :=
    cos_pos_of_small s (by rw [abs_of_nonneg (le_of_lt hs0)]; linarith)
  have hcs_pos : 0 < cos s := by linarith
  have hs_pos : 0 < sin s := lt_of_lt_of_le (by positivity) hsin_lo
  have htans_pos : 0 < tan s := by rw [tan_eq_sin_div_cos]; exact div_pos hs_pos hcs_pos
  set W₀ : ℝ := m ^ ((3 : ℝ) / 4)
  have hmtan_ub : m * tan s ≤ 3 * Real.sqrt m := by
    have h1 := mul_le_mul_of_nonneg_left htans_hi (le_of_lt hm_pos)
    have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (le_of_lt hm_pos)
    have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hid : m * (3 / Real.sqrt m) = 3 * Real.sqrt m := by
      field_simp [ne_of_gt hsm_pos]
      linarith only [hsq]
    linarith
  have hHpara_nn : 0 ≤ L - 2 * W₀ - m * tan s := by
    have : 0 ≤ W₀ := by positivity
    have : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
    linarith
  set P : ℕ := ⌊(L - 2 * W₀ - m * tan s) * cos s⌋₊
  set Wtop : ℝ := L - W₀ - (P : ℝ) / cos s - m * tan s
  have hWtop_lo : W₀ ≤ Wtop := by
    have h1 : (P : ℝ) ≤ (L - 2 * W₀ - m * tan s) * cos s :=
      Nat.floor_le (mul_nonneg hHpara_nn (le_of_lt hcs_pos))
    have h2 : (P : ℝ) / cos s ≤ L - 2 * W₀ - m * tan s := (div_le_iff₀ hcs_pos).mpr h1
    dsimp only [Wtop]; linarith
  have hWtop_hi : Wtop ≤ W₀ + 3 := by
    have h1 : (L - 2 * W₀ - m * tan s) * cos s - 1 < (P : ℝ) := Nat.sub_one_lt_floor _
    have h2 : L - 2 * W₀ - m * tan s - 1 / cos s < (P : ℝ) / cos s := by
      rw [lt_div_iff₀ hcs_pos]
      have hid : (L - 2 * W₀ - m * tan s - 1 / cos s) * cos s =
          (L - 2 * W₀ - m * tan s) * cos s - 1 := by field_simp [ne_of_gt hcs_pos]
      linarith
    have h3 : 1 / cos s ≤ 8 / 7 := by rw [div_le_div_iff₀ hcs_pos (by norm_num)]; linarith
    dsimp only [Wtop]; linarith
  obtain ⟨PBot0, hPBot0⟩ := packTrapezoid m W₀ s hm (le_refl _) (by linarith) hs0 hs1
    hsin_lo htans_hi
  obtain ⟨PMid, hPMid⟩ := packParallelogram M s W₀ (le_of_lt hs0) hs1 P
  obtain ⟨PTop0, hPTop0⟩ := packTrapezoid m Wtop s hm hWtop_lo hWtop_hi hs0 hs1 hsin_lo htans_hi
  let PBot := PBot0.swapXY
  let PTop := (PTop0.swapXY).rot180 m L
  let U1 := PBot.unionSep PMid (-tan s) 1 W₀ (Or.inr one_ne_zero)
    (fun p hp => by linarith [hp.2.1])
    (fun p hp => by linarith [hp.2.2.1])
  let U := U1.unionSep PTop (-tan s) 1 (W₀ + (P : ℝ) / cos s) (Or.inr one_ne_zero)
    (fun p hp => by
      rcases hp with hp | hp
      · have hPnn : 0 ≤ (P : ℝ) / cos s := div_nonneg (Nat.cast_nonneg P) (le_of_lt hcs_pos)
        linarith [hp.2.1]
      · linarith [hp.2.2.2])
    (fun p hp => by
      have h1 : L - p.2 ≤ Wtop + (m - p.1) * tan s := hp.2.1
      dsimp only [Wtop] at h1
      linarith)
  have hU_sub : ∀ p : ℝ × ℝ,
      ((0 ≤ p.2 ∧ p.2 ≤ W₀ + p.1 * tan s ∧ 0 ≤ p.1 ∧ p.1 ≤ m) ∨
        (0 ≤ p.1 ∧ p.1 ≤ (M : ℝ) * cos s + sin s ∧
          W₀ + p.1 * tan s ≤ p.2 ∧ p.2 ≤ W₀ + (P : ℝ) / cos s + p.1 * tan s)) ∨
      (0 ≤ L - p.2 ∧ L - p.2 ≤ Wtop + (m - p.1) * tan s ∧ 0 ≤ m - p.1 ∧ m - p.1 ≤ m) →
      0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ L := by
    rintro p ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, h4⟩)
    · have hp2_le : p.2 ≤ L := by
        have : p.1 * tan s ≤ m * tan s := mul_le_mul_of_nonneg_right h4 (le_of_lt htans_pos)
        have hW0_nn : 0 ≤ W₀ := by positivity
        linarith
      exact ⟨h3, h4, h1, hp2_le⟩
    · have hp2_nn : 0 ≤ p.2 := by
        have : 0 ≤ W₀ := by positivity
        have : 0 ≤ p.1 * tan s := mul_nonneg h1 (le_of_lt htans_pos)
        linarith
      have hp2_le : p.2 ≤ L := by
        have h1' : (P : ℝ) / cos s ≤ L - 2 * W₀ - m * tan s := by
          rw [div_le_iff₀ hcs_pos]
          exact Nat.floor_le (mul_nonneg hHpara_nn (le_of_lt hcs_pos))
        have h2' : p.1 * tan s ≤ m * tan s :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt htans_pos)
        have : 0 ≤ W₀ := by positivity
        linarith
      exact ⟨h1, by linarith, hp2_nn, hp2_le⟩
    · have hp1_nn : 0 ≤ p.1 := by linarith
      have hp2_nn : 0 ≤ p.2 := by
        dsimp only [Wtop] at h2
        have hW0_nn : 0 ≤ W₀ := by positivity
        have hPnn : 0 ≤ (P : ℝ) / cos s := div_nonneg (Nat.cast_nonneg P) (le_of_lt hcs_pos)
        have hpt_nn : 0 ≤ p.1 * tan s := mul_nonneg hp1_nn (le_of_lt htans_pos)
        linarith
      exact ⟨hp1_nn, by linarith, hp2_nn, by linarith⟩
  refine ⟨U.mono (fun p hp => hU_sub p hp), ?_⟩
  have hUn : (U.n : ℝ) = (PBot0.n : ℝ) + (P : ℝ) * (M : ℝ) + (PTop0.n : ℝ) := by
    simp only [U, U1, PBot, PTop, Packing.unionSep, Packing.unionDisj, Packing.swapXY,
      Packing.rot180, hPMid, Nat.cast_add, Nat.cast_mul]
  have hpara_area : m * ((P : ℝ) / cos s) - (P : ℝ) * (M : ℝ) = (P : ℝ) * tan s := by
    rw [← hMs, tan_eq_sin_div_cos]
    field_simp [ne_of_gt hcs_pos]
    ring
  have hP_le_L : (P : ℝ) ≤ L := by
    have h1 : (P : ℝ) ≤ (L - 2 * W₀ - m * tan s) * cos s :=
      Nat.floor_le (mul_nonneg hHpara_nn (le_of_lt hcs_pos))
    have h2 : (L - 2 * W₀ - m * tan s) * cos s ≤ L - 2 * W₀ - m * tan s := by
      have := mul_le_mul_of_nonneg_left (cos_le_one s) hHpara_nn; linarith
    have : 0 ≤ W₀ := by positivity
    have : 0 ≤ m * tan s := mul_nonneg (le_of_lt hm_pos) (le_of_lt htans_pos)
    linarith
  have hPtans : (P : ℝ) * tan s ≤ L * (3 / Real.sqrt m) :=
    mul_le_mul hP_le_L htans_hi (le_of_lt htans_pos) (by linarith)
  have harea_split :
      m * L = (m * W₀ + m ^ 2 * tan s / 2) + m * ((P : ℝ) / cos s) +
        (m * Wtop + m ^ 2 * tan s / 2) := by
    dsimp only [Wtop]; ring
  dsimp only [Packing.mono]
  rw [hUn, harea_split]
  linarith

end

end SquarePackingWasteUpper

theorem BR.solution : Boundless.Problems.Curated.SquarePackingWaste.Upper := by
  open SquarePackingWasteUpper Real Boundless.Problems.Curated.SquarePackingWaste in
  refine ⟨(2 : ℝ) ^ 72 + 500000000, fun x hx => ?_⟩
  by_cases hbig : (2 : ℝ) ^ 36 ≤ x
  · have hx_pos : 0 < x := by positivity
    set x45 : ℝ := x ^ ((4 : ℝ) / 5)
    have hx45_ge : (2 : ℝ) ^ 28 ≤ x45 := by
      have h1 : ((2 : ℝ) ^ 36) ^ ((4 : ℝ) / 5) ≤ x45 :=
        rpow_le_rpow (by positivity) hbig (by norm_num)
      have h2 : (2 : ℝ) ^ 28 ≤ ((2 : ℝ) ^ 36) ^ ((4 : ℝ) / 5) := by
        rw [← rpow_natCast (2 : ℝ) 28, ← rpow_natCast (2 : ℝ) 36, ← rpow_mul (by norm_num)]
        exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have hx45_le_half : x45 + 1 ≤ x / 2 := by
      have h1 : x45 / x = x ^ (-(1 : ℝ) / 5) := by
        dsimp only [x45]
        rw [← rpow_sub_one (ne_of_gt hx_pos)]
        congr 1; norm_num
      have h2 : x ^ (-(1 : ℝ) / 5) ≤ 1 / 4 := by
        have h3 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
          have ha : ((2 : ℝ) ^ 36) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 5) :=
            rpow_le_rpow (by positivity) hbig (by norm_num)
          have hb : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) := by norm_num
          have hc : (2 : ℝ) ^ ((2 : ℝ)) ≤ ((2 : ℝ) ^ 36) ^ ((1 : ℝ) / 5) := by
            rw [← rpow_natCast (2 : ℝ) 36, ← rpow_mul (by norm_num)]
            exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          linarith
        rw [show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, rpow_neg (le_of_lt hx_pos)]
        rw [inv_eq_one_div, div_le_div_iff₀ (rpow_pos_of_pos hx_pos _) (by norm_num)]
        linarith
      have h3 : x45 ≤ x / 4 := by
        have := (div_le_iff₀ hx_pos).mp (by linarith : x45 / x ≤ 1 / 4)
        linarith
      linarith
    set K : ℕ := ⌊x - x45⌋₊
    set m : ℝ := x - (K : ℝ)
    have hm_lo : x45 ≤ m := by
      have hK_le : (K : ℝ) ≤ x - x45 := Nat.floor_le (by linarith)
      dsimp only [m]; linarith
    have hm_hi : m ≤ x45 + 1 := by
      have hK_gt : x - x45 - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
      dsimp only [m]; linarith
    have hm_ge28 : (2 : ℝ) ^ 28 ≤ m := le_trans hx45_ge hm_lo
    have hm_le_2x45 : m ≤ 2 * x45 := by linarith
    have hK_ge_half : x / 2 ≤ (K : ℝ) := by dsimp only [m] at hm_hi; linarith
    have hK_le_x : (K : ℝ) ≤ x := by
      have : 0 ≤ m := by positivity
      dsimp only [m] at this; linarith
    have hstrip_cond : 4 * m ^ ((3 : ℝ) / 4) + 4 * Real.sqrt m + 4 ≤ (K : ℝ) := by
      have hm_pos : 0 < m := by positivity
      have hm34_le : m ^ ((3 : ℝ) / 4) ≤ m / 16 := by
        have h1 : m ^ ((3 : ℝ) / 4) / m = m ^ (-(1 : ℝ) / 4) := by
          rw [← rpow_sub_one (ne_of_gt hm_pos)]; congr 1; norm_num
        have h2 : m ^ (-(1 : ℝ) / 4) ≤ 1 / 16 := by
          have h3 : (16 : ℝ) ≤ m ^ ((1 : ℝ) / 4) := by
            have ha : ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) ≤ m ^ ((1 : ℝ) / 4) :=
              rpow_le_rpow (by positivity) hm_ge28 (by norm_num)
            have hb : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℝ)) := by norm_num
            have hc : (2 : ℝ) ^ ((4 : ℝ)) ≤ ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) := by
              rw [← rpow_natCast (2 : ℝ) 28, ← rpow_mul (by norm_num)]
              exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            linarith
          rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, rpow_neg (le_of_lt hm_pos)]
          rw [inv_eq_one_div, div_le_div_iff₀ (rpow_pos_of_pos hm_pos _) (by norm_num)]
          linarith
        have := (div_le_iff₀ hm_pos).mp (by linarith : m ^ ((3 : ℝ) / 4) / m ≤ 1 / 16)
        linarith
      have hsm_le : Real.sqrt m ≤ m / 16 := by
        have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (le_of_lt hm_pos)
        have : 16 ≤ Real.sqrt m := by nlinarith
        nlinarith
      linarith
    obtain ⟨PRect, hPRect⟩ := packRect 0 0 K K
    obtain ⟨PS1, hPS1⟩ := packStrip m (K : ℝ) hm_ge28 hstrip_cond
    obtain ⟨PS2, hPS2⟩ := packStrip m x hm_ge28 (le_trans hstrip_cond hK_le_x)
    let PRight := PS1.translate (K : ℝ) 0
    let PTop := PS2.swapXY.translate 0 (K : ℝ)
    let U1 := PRect.unionSep PRight 1 0 (K : ℝ) (Or.inl one_ne_zero)
      (fun p hp => by linarith [hp.2.1])
      (fun p hp => by linarith [hp.1])
    let U := U1.unionSep PTop 0 1 (K : ℝ) (Or.inr one_ne_zero)
      (fun p hp => by
        rcases hp with hp | hp
        · linarith [hp.2.2.2]
        · linarith [hp.2.2.2])
      (fun p hp => by linarith [hp.1])
    refine ⟨U.n, ⟨U.c, U.θ, ?_, U.disj⟩, ?_⟩
    · intro i p hp
      have hmem := U.inR i p hp
      rcases hmem with (h1 | h2) | h3
      · exact ⟨by linarith [h1.1], by linarith [h1.2.1],
          by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩
      · exact ⟨by linarith [h2.1, (Nat.cast_nonneg K : (0 : ℝ) ≤ (K : ℝ))],
          by dsimp only [m] at h2; linarith [h2.2.1],
          by linarith [h2.2.2.1], by linarith [h2.2.2.2]⟩
      · exact ⟨by linarith [h3.2.2.1], by linarith [h3.2.2.2],
          by linarith [h3.1, (Nat.cast_nonneg K : (0 : ℝ) ≤ (K : ℝ))],
          by dsimp only [m] at h3; linarith [h3.2.1]⟩
    · have hUn : (U.n : ℝ) = (K : ℝ) * (K : ℝ) + (PS1.n : ℝ) + (PS2.n : ℝ) := by
        simp only [U, U1, PRight, PTop, Packing.unionSep, Packing.unionDisj, Packing.translate,
          Packing.swapXY, hPRect, Nat.cast_add, Nat.cast_mul]
      have hsq_split : x ^ 2 = (K : ℝ) * (K : ℝ) + m * (K : ℝ) + m * x := by
        dsimp only [m]; ring
      have hsm_ge : x ^ ((2 : ℝ) / 5) ≤ Real.sqrt m := by
        rw [Real.sqrt_eq_rpow]
        have h1 : x45 ^ ((1 : ℝ) / 2) ≤ m ^ ((1 : ℝ) / 2) :=
          rpow_le_rpow (by positivity) hm_lo (by norm_num)
        have h2 : x45 ^ ((1 : ℝ) / 2) = x ^ ((2 : ℝ) / 5) := by
          dsimp only [x45]; rw [← rpow_mul (le_of_lt hx_pos)]; norm_num
        linarith
      have hx_div_sm : ((K : ℝ) + x) * (3 / Real.sqrt m) ≤ 6 * x ^ ((3 : ℝ) / 5) := by
        have h1 : ((K : ℝ) + x) * (3 / Real.sqrt m) ≤ (2 * x) * (3 / x ^ ((2 : ℝ) / 5)) := by
          have hdiv : 3 / Real.sqrt m ≤ 3 / x ^ ((2 : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by norm_num) (rpow_pos_of_pos hx_pos _) hsm_ge
          exact mul_le_mul (by linarith) hdiv (by positivity) (by positivity)
        have h2 : (2 * x) * (3 / x ^ ((2 : ℝ) / 5)) = 6 * x ^ ((3 : ℝ) / 5) := by
          have hmul : x ^ ((3 : ℝ) / 5) * x ^ ((2 : ℝ) / 5) = x := by
            rw [← rpow_add hx_pos]; norm_num
          have hne : x ^ ((2 : ℝ) / 5) ≠ 0 := ne_of_gt (rpow_pos_of_pos hx_pos _)
          field_simp [hne]
          linear_combination -6 * hmul
        linarith
      have hm34_ub : m ^ ((3 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 5) := by
        have h1 : m ^ ((3 : ℝ) / 4) ≤ (2 * x45) ^ ((3 : ℝ) / 4) :=
          rpow_le_rpow (by positivity) hm_le_2x45 (by norm_num)
        have h2 : (2 * x45) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((3 : ℝ) / 4) * x ^ ((3 : ℝ) / 5) := by
          rw [mul_rpow (by norm_num) (by positivity)]
          dsimp only [x45]; rw [← rpow_mul (le_of_lt hx_pos)]; norm_num
        have h3 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
          calc
            (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := rpow_one 2
        have := mul_le_mul_of_nonneg_right h3 (rpow_nonneg (le_of_lt hx_pos) ((3 : ℝ) / 5))
        linarith
      have hx35_le_58 : x ^ ((3 : ℝ) / 5) ≤ x ^ ((5 : ℝ) / 8) :=
        rpow_le_rpow_of_exponent_le hx (by norm_num)
      have hwaste_35 : x ^ 2 - (U.n : ℝ) ≤ 480000006 * x ^ ((3 : ℝ) / 5) := by
        rw [hsq_split, hUn]
        linarith
      have hC_ge : (480000006 : ℝ) ≤ (2 : ℝ) ^ 72 + 500000000 := by norm_num
      have hnn : 0 ≤ x ^ ((5 : ℝ) / 8) := rpow_nonneg (by linarith) _
      nlinarith
  · push Not at hbig
    refine ⟨0, ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
    simp only [Nat.cast_zero, sub_zero]
    have hx2 : x ^ 2 ≤ (2 : ℝ) ^ 72 := by
      have : x ^ 2 ≤ ((2 : ℝ) ^ 36) ^ 2 := by nlinarith
      norm_num at this ⊢
      linarith
    have hx58 : 1 ≤ x ^ ((5 : ℝ) / 8) := one_le_rpow hx (by norm_num)
    nlinarith
