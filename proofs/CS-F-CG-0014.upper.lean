import Boundless.Problems.Zip.PlanarHalvingLines
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Boundless.Problems.Zip.PlanarHalvingLines

namespace Wave13Cg0014

noncomputable section

section GenericPosition

abbrev DirEdge := (ℝ × ℝ) × (ℝ × ℝ)

def GenericPos (S : Finset (ℝ × ℝ)) : Prop :=
  GeneralPosition S ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) ∧
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S,
    p.1 < q.1 → r.1 < s.1 → (p, q) ≠ (r, s) →
      (q.2 - p.2) / (q.1 - p.1) ≠ (s.2 - r.2) / (s.1 - r.1))

lemma halvingPairs_image_of_sign_preserving {S : Finset (ℝ × ℝ)} (f : ℝ × ℝ → ℝ × ℝ)
    (hinj : Set.InjOn f S)
    (hpos : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, 0 < cross (f p) (f q) (f r) ↔ 0 < cross p q r)
    (hneg : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, cross (f p) (f q) (f r) < 0 ↔ cross p q r < 0) :
    (S.image f).card = S.card ∧
    (GeneralPosition S → GeneralPosition (S.image f)) ∧
    halvingPairs (S.image f) = halvingPairs S := by
  classical
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  refine ⟨hcard, ?_, ?_⟩
  · intro hgp p' hp' q' hq' r' hr' hpq hpr hqr hzero
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
    have hne : cross p q r ≠ 0 :=
      hgp p hp q hq r hr (fun h => hpq (congrArg f h))
        (fun h => hpr (congrArg f h)) (fun h => hqr (congrArg f h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hneg p hp q hq r hr).mpr hlt; linarith
    · have := (hpos p hp q hq r hr).mpr hgt; linarith
  · unfold halvingPairs
    symm
    refine Finset.card_bij (fun pq _ => (f pq.1, f pq.2)) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
      rcases hpq with ⟨⟨hp, hq⟩, hne, hce⟩
      refine ⟨⟨Finset.mem_image_of_mem f hp, Finset.mem_image_of_mem f hq⟩,
        fun h => hne (hinj hp hq h), ?_⟩
      have hc1 : (S.filter (fun r => 0 < cross pq.1 pq.2 r)).card =
          ((S.image f).filter (fun r => 0 < cross (f pq.1) (f pq.2) r)).card := by
        refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrS, hcr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem f hrS, (hpos pq.1 hp pq.2 hq r hrS).mpr hcr⟩
        · intro r1 hr1 r2 hr2 heq
          exact hinj (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
        · intro r' hr'
          rcases Finset.mem_filter.mp hr' with ⟨hrS', hcr'⟩
          rcases Finset.mem_image.mp hrS' with ⟨r, hrS, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨hrS, (hpos pq.1 hp pq.2 hq r hrS).mp hcr'⟩, rfl⟩
      have hc2 : (S.filter (fun r => cross pq.1 pq.2 r < 0)).card =
          ((S.image f).filter (fun r => cross (f pq.1) (f pq.2) r < 0)).card := by
        refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrS, hcr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem f hrS, (hneg pq.1 hp pq.2 hq r hrS).mpr hcr⟩
        · intro r1 hr1 r2 hr2 heq
          exact hinj (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
        · intro r' hr'
          rcases Finset.mem_filter.mp hr' with ⟨hrS', hcr'⟩
          rcases Finset.mem_image.mp hrS' with ⟨r, hrS, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨hrS, (hneg pq.1 hp pq.2 hq r hrS).mp hcr'⟩, rfl⟩
      rw [← hc1, ← hc2, hce]
    · intro pq1 hpq1 pq2 hpq2 heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1
      exact Prod.ext (hinj h1.1 h2.1 (congrArg Prod.fst heq))
        (hinj h1.2 h2.2 (congrArg Prod.snd heq))
    · rintro ⟨p', q'⟩ hpq'
      simp only [Finset.mem_filter, Finset.mem_product] at hpq'
      rcases hpq' with ⟨⟨hp', hq'⟩, hne', hce'⟩
      rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      refine ⟨(p, q), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hp, hq⟩, fun h => hne' (congrArg f h), ?_⟩
      have hc1 : (S.filter (fun r => 0 < cross p q r)).card =
          ((S.image f).filter (fun r => 0 < cross (f p) (f q) r)).card := by
        refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrS, hcr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem f hrS, (hpos p hp q hq r hrS).mpr hcr⟩
        · intro r1 hr1 r2 hr2 heq
          exact hinj (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
        · intro r' hr'
          rcases Finset.mem_filter.mp hr' with ⟨hrS', hcr'⟩
          rcases Finset.mem_image.mp hrS' with ⟨r, hrS, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨hrS, (hpos p hp q hq r hrS).mp hcr'⟩, rfl⟩
      have hc2 : (S.filter (fun r => cross p q r < 0)).card =
          ((S.image f).filter (fun r => cross (f p) (f q) r < 0)).card := by
        refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrS, hcr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem f hrS, (hneg p hp q hq r hrS).mpr hcr⟩
        · intro r1 hr1 r2 hr2 heq
          exact hinj (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
        · intro r' hr'
          rcases Finset.mem_filter.mp hr' with ⟨hrS', hcr'⟩
          rcases Finset.mem_image.mp hrS' with ⟨r, hrS, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨hrS, (hneg p hp q hq r hrS).mp hcr'⟩, rfl⟩
      rw [hc1, hc2, hce']

def rot (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - t ^ 2) * p.1 - 2 * t * p.2) / (1 + t ^ 2),
   (2 * t * p.1 + (1 - t ^ 2) * p.2) / (1 + t ^ 2))

lemma rot_inv (t : ℝ) (p : ℝ × ℝ) : rot (-t) (rot t p) = p := by
  have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hd' : (1 : ℝ) + (-t) ^ 2 ≠ 0 := by positivity
  ext <;> simp only [rot] <;> field_simp [hd, hd'] <;> ring

lemma rot_injective (t : ℝ) : Function.Injective (rot t) :=
  Function.LeftInverse.injective (rot_inv t)

lemma cross_rot (t : ℝ) (p q r : ℝ × ℝ) :
    cross (rot t p) (rot t q) (rot t r) = cross p q r := by
  have hd : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  simp only [cross, rot]
  field_simp [hd]
  ring

lemma finite_quad_roots (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Set.Finite {t : ℝ | a * t ^ 2 + b * t + c = 0} := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (fun h0 => h0 ha)
    refine (Set.finite_singleton (-c / b)).subset (fun t ht => ?_)
    have heq : b * t + c = 0 := by simpa [ha] using ht
    rw [Set.mem_singleton_iff]
    field_simp [hb]
    linarith
  · let disc := b ^ 2 - 4 * a * c
    let r1 := (-b + Real.sqrt disc) / (2 * a)
    let r2 := (-b - Real.sqrt disc) / (2 * a)
    refine ((Set.finite_singleton r1).union (Set.finite_singleton r2)).subset (fun t ht => ?_)
    have hsq : (2 * a * t + b) ^ 2 = disc := by
      have ht0 : a * t ^ 2 + b * t + c = 0 := ht
      have hdiff : (2 * a * t + b) ^ 2 - (b ^ 2 - 4 * a * c) =
          4 * a * (a * t ^ 2 + b * t + c) := by ring
      rw [ht0, mul_zero] at hdiff
      dsimp only [disc]
      linarith
    have hdisc_nn : 0 ≤ disc := hsq ▸ sq_nonneg _
    have hsq2 : (2 * a * t + b) ^ 2 = (Real.sqrt disc) ^ 2 := by
      rw [hsq, Real.sq_sqrt hdisc_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · left; rw [Set.mem_singleton_iff]; dsimp only [r1]; field_simp [ha]; linarith
    · right; rw [Set.mem_singleton_iff]; dsimp only [r2]; field_simp [ha]; linarith

lemma finite_linear_roots (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Set.Finite {t : ℝ | a * t + b = 0} := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (fun h0 => h0 ha)
    have hempty : {t : ℝ | a * t + b = 0} = ∅ := by
      ext t; simp [ha, hb]
    rw [hempty]; exact Set.finite_empty
  · refine (Set.finite_singleton (-b / a)).subset (fun t ht => ?_)
    have heq : a * t + b = 0 := ht
    rw [Set.mem_singleton_iff]
    field_simp [ha]
    linarith

lemma exists_rot_distinct_xy (S : Finset (ℝ × ℝ)) (hgp : GeneralPosition S) :
    ∃ S1 : Finset (ℝ × ℝ), S1.card = S.card ∧ GeneralPosition S1 ∧
      halvingPairs S1 = halvingPairs S ∧
      (∀ p ∈ S1, ∀ q ∈ S1, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  classical
  let badPair : ℝ × ℝ → ℝ × ℝ → Set ℝ := fun p q =>
    {t : ℝ | ((1 - t ^ 2) * (p.1 - q.1) - 2 * t * (p.2 - q.2) = 0) ∨
      (2 * t * (p.1 - q.1) + (1 - t ^ 2) * (p.2 - q.2) = 0)}
  have hfin_pair : ∀ p q : ℝ × ℝ, p ≠ q → (badPair p q).Finite := by
    intro p q hne
    have hd : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext (sub_eq_zero.mp hall.1) (sub_eq_zero.mp hall.2))
    have hf1 : Set.Finite {t : ℝ | (1 - t ^ 2) * (p.1 - q.1) - 2 * t * (p.2 - q.2) = 0} := by
      have heq : {t : ℝ | (1 - t ^ 2) * (p.1 - q.1) - 2 * t * (p.2 - q.2) = 0} =
          {t : ℝ | (-(p.1 - q.1)) * t ^ 2 + (-2 * (p.2 - q.2)) * t + (p.1 - q.1) = 0} := by
        ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [heq]
      refine finite_quad_roots _ _ _ ?_
      rcases hd with h1 | h2
      · left; exact neg_ne_zero.mpr h1
      · right; exact mul_ne_zero (by norm_num) h2
    have hf2 : Set.Finite {t : ℝ | 2 * t * (p.1 - q.1) + (1 - t ^ 2) * (p.2 - q.2) = 0} := by
      have heq : {t : ℝ | 2 * t * (p.1 - q.1) + (1 - t ^ 2) * (p.2 - q.2) = 0} =
          {t : ℝ | (-(p.2 - q.2)) * t ^ 2 + (2 * (p.1 - q.1)) * t + (p.2 - q.2) = 0} := by
        ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [heq]
      refine finite_quad_roots _ _ _ ?_
      rcases hd with h1 | h2
      · right; exact mul_ne_zero (by norm_num) h1
      · left; exact neg_ne_zero.mpr h2
    exact hf1.union hf2
  let P := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  let bad : Set ℝ := ⋃ pq ∈ P, badPair pq.1 pq.2
  have hbad_fin : bad.Finite :=
    Set.Finite.biUnion P.finite_toSet
      (fun pq hpq => hfin_pair pq.1 pq.2 (Finset.mem_filter.mp hpq).2)
  have huniv_inf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨t, _, ht⟩ := huniv_inf.exists_notMem_finset hbad_fin.toFinset
  have ht_not : t ∉ bad := fun h => ht (hbad_fin.mem_toFinset.mpr h)
  have hpres := halvingPairs_image_of_sign_preserving (S := S) (rot t)
    (fun _ _ _ _ h => rot_injective t h)
    (fun p _ q _ r _ => by rw [cross_rot])
    (fun p _ q _ r _ => by rw [cross_rot])
  refine ⟨S.image (rot t), hpres.1, hpres.2.1 hgp, hpres.2.2, ?_⟩
  intro p' hp' q' hq' hne'
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  have hne : p ≠ q := fun h => hne' (congrArg (rot t) h)
  have hpqP : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
  have hnot_pq : t ∉ badPair p q := fun h => ht_not (Set.mem_biUnion hpqP h)
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  constructor
  · intro heq
    apply hnot_pq
    left
    have hnum : (1 - t ^ 2) * p.1 - 2 * t * p.2 = (1 - t ^ 2) * q.1 - 2 * t * q.2 := by
      simp only [rot] at heq
      exact (div_left_inj₀ hden).mp heq
    linarith
  · intro heq
    apply hnot_pq
    right
    have hnum : 2 * t * p.1 + (1 - t ^ 2) * p.2 = 2 * t * q.1 + (1 - t ^ 2) * q.2 := by
      simp only [rot] at heq
      exact (div_left_inj₀ hden).mp heq
    linarith

def projMap (β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (1 + β * p.2), p.2 / (1 + β * p.2))

lemma cross_projMap (β : ℝ) (p q r : ℝ × ℝ)
    (hp : 1 + β * p.2 ≠ 0) (hq : 1 + β * q.2 ≠ 0) (hr : 1 + β * r.2 ≠ 0) :
    cross (projMap β p) (projMap β q) (projMap β r) =
      cross p q r / ((1 + β * p.2) * (1 + β * q.2) * (1 + β * r.2)) := by
  simp only [cross, projMap]
  field_simp [hp, hq, hr]
  ring

lemma exists_generic_equiv (S : Finset (ℝ × ℝ)) (hgp : GeneralPosition S) :
    ∃ S' : Finset (ℝ × ℝ), S'.card = S.card ∧ halvingPairs S' = halvingPairs S ∧ GenericPos S' := by
  classical
  obtain ⟨S1, hcard1, hgp1, hhp1, hxy1⟩ := exists_rot_distinct_xy S hgp
  let M : ℝ := 1 + ∑ p ∈ S1, |p.2|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ p ∈ S1, |p.2| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let δ : ℝ := 1 / M
  have hδ_pos : 0 < δ := div_pos one_pos hM_pos
  have hden_pos : ∀ β ∈ Set.Ioo (0 : ℝ) δ, ∀ p ∈ S1, 0 < 1 + β * p.2 := by
    intro β hβ p hp
    have hle : |p.2| ≤ ∑ q ∈ S1, |q.2| :=
      Finset.single_le_sum (fun q _ => abs_nonneg q.2) hp
    have hβM : β * M < 1 := by
      have h1 : β < 1 / M := hβ.2
      exact (lt_div_iff₀ hM_pos).mp h1
    have habs : |β * p.2| ≤ β * |p.2| := by
      rw [abs_mul, abs_of_pos hβ.1]
    have hlt1 : β * |p.2| < 1 := by nlinarith [hβ.1]
    have hneg : -|β * p.2| ≤ β * p.2 := neg_abs_le _
    linarith
  let badX : ℝ × ℝ → ℝ × ℝ → Set ℝ := fun p q =>
    {β : ℝ | (q.1 * p.2 - p.1 * q.2) * β + (q.1 - p.1) = 0}
  have hfinX : ∀ p ∈ S1, ∀ q ∈ S1, p ≠ q → (badX p q).Finite := fun p hp q hq hne =>
    finite_linear_roots _ _ (Or.inr (sub_ne_zero.mpr (hxy1 p hp q hq hne).1.symm))
  let badSlope : DirEdge → DirEdge → Set ℝ := fun e1 e2 =>
    {β : ℝ |
      ((e1.1.2 * e1.2.1 - e1.2.2 * e1.1.1) * (e2.2.2 - e2.1.2) -
        (e1.2.2 - e1.1.2) * (e2.1.2 * e2.2.1 - e2.2.2 * e2.1.1)) * β +
      ((e1.2.1 - e1.1.1) * (e2.2.2 - e2.1.2) - (e1.2.2 - e1.1.2) * (e2.2.1 - e2.1.1)) = 0}
  have hfinSlope : ∀ e1 ∈ S1 ×ˢ S1, ∀ e2 ∈ S1 ×ˢ S1,
      e1.1 ≠ e1.2 → e2.1 ≠ e2.2 → e1 ≠ e2 → e1 ≠ (e2.2, e2.1) →
      (badSlope e1 e2).Finite := by
    intro e1 he1 e2 he2 hne1 hne2 hneq1 hneq2
    rcases Finset.mem_product.mp he1 with ⟨hp, hq⟩
    rcases Finset.mem_product.mp he2 with ⟨hr, hs⟩
    refine finite_linear_roots _ _ ?_
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hc1, hc0⟩
    have hy1 : e1.2.2 - e1.1.2 ≠ 0 := sub_ne_zero.mpr (hxy1 e1.1 hp e1.2 hq hne1).2.symm
    have hy2 : e2.2.2 - e2.1.2 ≠ 0 := sub_ne_zero.mpr (hxy1 e2.1 hr e2.2 hs hne2).2.symm
    have hcr_r : cross e1.1 e1.2 e2.1 = 0 := by
      have hid : (e2.2.2 - e2.1.2) * cross e1.1 e1.2 e2.1 =
          e2.1.2 * ((e1.2.1 - e1.1.1) * (e2.2.2 - e2.1.2) -
            (e1.2.2 - e1.1.2) * (e2.2.1 - e2.1.1)) -
          ((e1.1.2 * e1.2.1 - e1.2.2 * e1.1.1) * (e2.2.2 - e2.1.2) -
            (e1.2.2 - e1.1.2) * (e2.1.2 * e2.2.1 - e2.2.2 * e2.1.1)) := by
        simp only [cross]; ring
      have hmul : (e2.2.2 - e2.1.2) * cross e1.1 e1.2 e2.1 = 0 := by
        rw [hid, hc0, hc1]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hy2
    have hcr_s : cross e1.1 e1.2 e2.2 = 0 := by
      have hid : (e2.2.2 - e2.1.2) * cross e1.1 e1.2 e2.2 =
          e2.2.2 * ((e1.2.1 - e1.1.1) * (e2.2.2 - e2.1.2) -
            (e1.2.2 - e1.1.2) * (e2.2.1 - e2.1.1)) -
          ((e1.1.2 * e1.2.1 - e1.2.2 * e1.1.1) * (e2.2.2 - e2.1.2) -
            (e1.2.2 - e1.1.2) * (e2.1.2 * e2.2.1 - e2.2.2 * e2.1.1)) := by
        simp only [cross]; ring
      have hmul : (e2.2.2 - e2.1.2) * cross e1.1 e1.2 e2.2 = 0 := by
        rw [hid, hc0, hc1]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hy2
    by_cases hr1 : e2.1 = e1.1
    · by_cases hs2 : e2.2 = e1.2
      · exact hneq1 (Prod.ext hr1.symm hs2.symm)
      · exact hgp1 e1.1 hp e1.2 hq e2.2 hs hne1 (fun h => hne2 (hr1.trans h))
          (Ne.symm hs2) hcr_s
    · by_cases hr2 : e2.1 = e1.2
      · by_cases hs1 : e2.2 = e1.1
        · exact hneq2 (Prod.ext hs1.symm hr2.symm)
        · exact hgp1 e1.1 hp e1.2 hq e2.2 hs hne1 (Ne.symm hs1)
            (fun h => hne2 (hr2.trans h)) hcr_s
      · exact hgp1 e1.1 hp e1.2 hq e2.1 hr hne1 (Ne.symm hr1) (Ne.symm hr2) hcr_r
  let P1 := (S1 ×ˢ S1).filter (fun pq => pq.1 ≠ pq.2)
  let Q1 := (P1 ×ˢ P1).filter (fun ee => ee.1 ≠ ee.2 ∧ ee.1 ≠ (ee.2.2, ee.2.1))
  let bad : Set ℝ := (⋃ pq ∈ P1, badX pq.1 pq.2) ∪ (⋃ ee ∈ Q1, badSlope ee.1 ee.2)
  have hbad_fin : bad.Finite := by
    refine Set.Finite.union ?_ ?_
    · refine Set.Finite.biUnion P1.finite_toSet (fun pq hpq => ?_)
      rcases Finset.mem_filter.mp hpq with ⟨hprod, hne⟩
      rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
      exact hfinX pq.1 hp pq.2 hq hne
    · refine Set.Finite.biUnion Q1.finite_toSet (fun ee hee => ?_)
      rcases Finset.mem_filter.mp hee with ⟨hprod, hneq1, hneq2⟩
      rcases Finset.mem_product.mp hprod with ⟨he1, he2⟩
      exact hfinSlope ee.1 (Finset.mem_filter.mp he1).1 ee.2 (Finset.mem_filter.mp he2).1
        (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 hneq1 hneq2
  have hioo_inf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
  obtain ⟨β, hβ_ioo, hβ_not_fin⟩ := hioo_inf.exists_notMem_finset hbad_fin.toFinset
  have hβ_not : β ∉ bad := fun h => hβ_not_fin (hbad_fin.mem_toFinset.mpr h)
  have hβ_den : ∀ p ∈ S1, 0 < 1 + β * p.2 := hden_pos β hβ_ioo
  have hβ_inj : Set.InjOn (projMap β) S1 := by
    intro p hp q hq heq
    by_contra hne
    have hpqP : (p, q) ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    apply hβ_not
    left
    refine Set.mem_biUnion hpqP ?_
    have hx := congrArg Prod.fst heq
    simp only [projMap] at hx
    have hdp : 1 + β * p.2 ≠ 0 := ne_of_gt (hβ_den p hp)
    have hdq : 1 + β * q.2 ≠ 0 := ne_of_gt (hβ_den q hq)
    have hmul : p.1 * (1 + β * q.2) = q.1 * (1 + β * p.2) := (div_eq_div_iff hdp hdq).mp hx
    change (q.1 * p.2 - p.1 * q.2) * β + (q.1 - p.1) = 0
    linarith
  have hpres := halvingPairs_image_of_sign_preserving (S := S1) (projMap β) hβ_inj
    (fun p hp q hq r hr => by
      have hdp := hβ_den p hp; have hdq := hβ_den q hq; have hdr := hβ_den r hr
      rw [cross_projMap β p q r (ne_of_gt hdp) (ne_of_gt hdq) (ne_of_gt hdr)]
      exact div_pos_iff_of_pos_right (mul_pos (mul_pos hdp hdq) hdr))
    (fun p hp q hq r hr => by
      have hdp := hβ_den p hp; have hdq := hβ_den q hq; have hdr := hβ_den r hr
      rw [cross_projMap β p q r (ne_of_gt hdp) (ne_of_gt hdq) (ne_of_gt hdr)]
      exact div_neg_iff.trans (by
        have hpos : 0 < (1 + β * p.2) * (1 + β * q.2) * (1 + β * r.2) :=
          mul_pos (mul_pos hdp hdq) hdr
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩); linarith; exact h1
        · intro h1; right; exact ⟨h1, hpos⟩))
  refine ⟨S1.image (projMap β), hpres.1.trans hcard1, hpres.2.2.trans hhp1,
    hpres.2.1 hgp1, ?_, ?_⟩
  · intro p' hp' q' hq' hne' heqx
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    have hne : p ≠ q := fun h => hne' (congrArg (projMap β) h)
    have hpqP : (p, q) ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    apply hβ_not
    left
    refine Set.mem_biUnion hpqP ?_
    simp only [projMap] at heqx
    have hdp : 1 + β * p.2 ≠ 0 := ne_of_gt (hβ_den p hp)
    have hdq : 1 + β * q.2 ≠ 0 := ne_of_gt (hβ_den q hq)
    have hmul : p.1 * (1 + β * q.2) = q.1 * (1 + β * p.2) := (div_eq_div_iff hdp hdq).mp heqx
    change (q.1 * p.2 - p.1 * q.2) * β + (q.1 - p.1) = 0
    linarith
  · intro p' hp' q' hq' r' hr' s' hs' hlt1 hlt2 hne_pair heq_sl
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
    have hne1 : p ≠ q := fun h => ne_of_lt hlt1 (by rw [h])
    have hne2 : r ≠ s := fun h => ne_of_lt hlt2 (by rw [h])
    have hneq1 : (p, q) ≠ (r, s) := fun h => hne_pair (by
      have h1 : p = r := congrArg Prod.fst h
      have h2 : q = s := congrArg Prod.snd h
      rw [h1, h2])
    have hneq2 : (p, q) ≠ (s, r) := fun h => by
      have h1 : projMap β p = projMap β s := congrArg (projMap β) (congrArg Prod.fst h)
      have h2 : projMap β q = projMap β r := congrArg (projMap β) (congrArg Prod.snd h)
      linarith [congrArg Prod.fst h1, congrArg Prod.fst h2]
    have heeQ : ((p, q), (r, s)) ∈ Q1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hs⟩, hne2⟩⟩, hneq1, hneq2⟩
    apply hβ_not
    right
    refine Set.mem_biUnion heeQ ?_
    have hdp : 1 + β * p.2 ≠ 0 := ne_of_gt (hβ_den p hp)
    have hdq : 1 + β * q.2 ≠ 0 := ne_of_gt (hβ_den q hq)
    have hdr : 1 + β * r.2 ≠ 0 := ne_of_gt (hβ_den r hr)
    have hds : 1 + β * s.2 ≠ 0 := ne_of_gt (hβ_den s hs)
    have hdx1 : (projMap β q).1 - (projMap β p).1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt1)
    have hdx2 : (projMap β s).1 - (projMap β r).1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt2)
    have hcross := (div_eq_div_iff hdx1 hdx2).mp heq_sl
    simp only [projMap] at hcross
    have hclear : ∀ (a b c d : ℝ), c ≠ 0 → d ≠ 0 →
        (a / c - b / d) * (d * c) = a * d - b * c := fun a b c d hc hd => by
      rw [sub_mul, mul_comm d c, ← mul_assoc, div_mul_cancel₀ a hc,
        mul_comm c d, ← mul_assoc, div_mul_cancel₀ b hd]
    have hdy1 : (q.2 / (1 + β * q.2) - p.2 / (1 + β * p.2)) *
        ((1 + β * p.2) * (1 + β * q.2)) = q.2 - p.2 := by
      rw [hclear _ _ _ _ hdq hdp]; ring
    have hdx1m : (q.1 / (1 + β * q.2) - p.1 / (1 + β * p.2)) *
        ((1 + β * p.2) * (1 + β * q.2)) =
        (q.1 - p.1) + β * (q.1 * p.2 - p.1 * q.2) := by
      rw [hclear _ _ _ _ hdq hdp]; ring
    have hdy2 : (s.2 / (1 + β * s.2) - r.2 / (1 + β * r.2)) *
        ((1 + β * r.2) * (1 + β * s.2)) = s.2 - r.2 := by
      rw [hclear _ _ _ _ hds hdr]; ring
    have hdx2m : (s.1 / (1 + β * s.2) - r.1 / (1 + β * r.2)) *
        ((1 + β * r.2) * (1 + β * s.2)) =
        (s.1 - r.1) + β * (s.1 * r.2 - r.1 * s.2) := by
      rw [hclear _ _ _ _ hds hdr]; ring
    have hmul0 : (q.2 - p.2) * ((s.1 - r.1) + β * (s.1 * r.2 - r.1 * s.2)) =
        (s.2 - r.2) * ((q.1 - p.1) + β * (q.1 * p.2 - p.1 * q.2)) := by
      rw [← hdy1, ← hdx2m, ← hdy2, ← hdx1m]
      have hlin := congrArg (fun u => u * ((1 + β * p.2) * (1 + β * q.2) *
        ((1 + β * r.2) * (1 + β * s.2)))) hcross
      linarith
    change ((p.2 * q.1 - q.2 * p.1) * (s.2 - r.2) -
        (q.2 - p.2) * (r.2 * s.1 - s.2 * r.1)) * β +
      ((q.1 - p.1) * (s.2 - r.2) - (q.2 - p.2) * (s.1 - r.1)) = 0
    linarith

end GenericPosition

section PlanarBound

def yVal (e : DirEdge) (x : ℝ) : ℝ :=
  e.1.2 + (e.2.2 - e.1.2) * (x - e.1.1) / (e.2.1 - e.1.1)

lemma yVal_left (e : DirEdge) : yVal e e.1.1 = e.1.2 := by
  simp [yVal]

lemma yVal_right (e : DirEdge) (h : e.1.1 < e.2.1) : yVal e e.2.1 = e.2.2 := by
  have hd : e.2.1 - e.1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  simp only [yVal]
  field_simp [hd]
  ring

lemma cross_yVal (e : DirEdge) (r : ℝ × ℝ) (h : e.1.1 < e.2.1) :
    cross e.1 e.2 r = (e.2.1 - e.1.1) * (r.2 - yVal e r.1) := by
  have hd : e.2.1 - e.1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  simp only [cross, yVal]
  field_simp [hd]
  ring

def Crosses (e1 e2 : DirEdge) : Prop :=
  e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 ∧
  cross e1.1 e1.2 e2.1 * cross e1.1 e1.2 e2.2 < 0 ∧
  cross e2.1 e2.2 e1.1 * cross e2.1 e2.2 e1.2 < 0

lemma crosses_symm {e1 e2 : DirEdge} (h : Crosses e1 e2) : Crosses e2 e1 :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

lemma crosses_of_yVal_eq {V : Finset (ℝ × ℝ)} (hgp : GeneralPosition V)
    {e1 e2 : DirEdge} (h1 : e1.1 ∈ V ∧ e1.2 ∈ V ∧ e1.1.1 < e1.2.1)
    (h2 : e2.1 ∈ V ∧ e2.2 ∈ V ∧ e2.1.1 < e2.2.1) (hne : e1 ≠ e2)
    {x : ℝ} (hx1 : e1.1.1 < x ∧ x < e1.2.1) (hx2 : e2.1.1 < x ∧ x < e2.2.1)
    (hy : yVal e1 x = yVal e2 x) : Crosses e1 e2 := by
  let y := yVal e1 x
  let lam := (x - e1.1.1) / (e1.2.1 - e1.1.1)
  let mu := (x - e2.1.1) / (e2.2.1 - e2.1.1)
  have hdx1 : 0 < e1.2.1 - e1.1.1 := sub_pos.mpr h1.2.2
  have hdx2 : 0 < e2.2.1 - e2.1.1 := sub_pos.mpr h2.2.2
  have hlam0 : 0 < lam := div_pos (sub_pos.mpr hx1.1) hdx1
  have hlam1 : lam < 1 := (div_lt_one hdx1).mpr (by linarith [hx1.2])
  have hmu0 : 0 < mu := div_pos (sub_pos.mpr hx2.1) hdx2
  have hmu1 : mu < 1 := (div_lt_one hdx2).mpr (by linarith [hx2.2])
  have hcomb1 : (1 - lam) * cross e2.1 e2.2 e1.1 + lam * cross e2.1 e2.2 e1.2 = 0 := by
    have h1y : (1 - lam) * e1.1.1 + lam * e1.2.1 = x := by
      dsimp only [lam]; field_simp [ne_of_gt hdx1]; ring
    have h2y : (1 - lam) * e1.1.2 + lam * e1.2.2 = y := by
      dsimp only [y, yVal, lam]; field_simp [ne_of_gt hdx1]; ring
    have hcy : cross e2.1 e2.2 (x, y) = 0 := by
      rw [cross_yVal e2 (x, y) h2.2.2]; dsimp only [y]; rw [hy, sub_self, mul_zero]
    have hlin : (1 - lam) * cross e2.1 e2.2 e1.1 + lam * cross e2.1 e2.2 e1.2 =
        cross e2.1 e2.2 ((1 - lam) * e1.1.1 + lam * e1.2.1, (1 - lam) * e1.1.2 + lam * e1.2.2) := by
      simp only [cross]; ring
    rw [hlin, h1y, h2y, hcy]
  have hcomb2 : (1 - mu) * cross e1.1 e1.2 e2.1 + mu * cross e1.1 e1.2 e2.2 = 0 := by
    have h1y : (1 - mu) * e2.1.1 + mu * e2.2.1 = x := by
      dsimp only [mu]; field_simp [ne_of_gt hdx2]; ring
    have h2y : (1 - mu) * e2.1.2 + mu * e2.2.2 = y := by
      dsimp only [y, mu]; rw [hy]; dsimp only [yVal]; field_simp [ne_of_gt hdx2]; ring
    have hcy : cross e1.1 e1.2 (x, y) = 0 := by
      rw [cross_yVal e1 (x, y) h1.2.2]; simp [y]
    have hlin : (1 - mu) * cross e1.1 e1.2 e2.1 + mu * cross e1.1 e1.2 e2.2 =
        cross e1.1 e1.2 ((1 - mu) * e2.1.1 + mu * e2.2.1, (1 - mu) * e2.1.2 + mu * e2.2.2) := by
      simp only [cross]; ring
    rw [hlin, h1y, h2y, hcy]
  have hdisj1 : e1.1 ≠ e2.1 := by
    intro heq
    have hcr0 : cross e1.1 e1.2 e2.1 = 0 := by rw [heq]; simp [cross]
    rw [hcr0, mul_zero, zero_add] at hcomb2
    have hcr2 : cross e1.1 e1.2 e2.2 = 0 := (mul_eq_zero.mp hcomb2).resolve_left (ne_of_gt hmu0)
    have hne12 : e1.1 ≠ e1.2 := fun h => ne_of_lt h1.2.2 (by rw [h])
    have hne12' : e1.1 ≠ e2.2 := fun h => ne_of_lt h2.2.2 (by rw [← heq, h])
    have hne22 : e1.2 ≠ e2.2 := fun h => hne (Prod.ext heq h)
    exact hgp e1.1 h1.1 e1.2 h1.2.1 e2.2 h2.2.1 hne12 hne12' hne22 hcr2
  have hdisj2 : e1.1 ≠ e2.2 := fun heq => by linarith [hx1.1, hx2.2, congrArg Prod.fst heq]
  have hdisj3 : e1.2 ≠ e2.1 := fun heq => by linarith [hx1.2, hx2.1, congrArg Prod.fst heq]
  have hdisj4 : e1.2 ≠ e2.2 := by
    intro heq
    have hcr0 : cross e1.1 e1.2 e2.2 = 0 := by rw [heq]; simp [cross]; ring
    rw [hcr0, mul_zero, add_zero] at hcomb2
    have hcr1 : cross e1.1 e1.2 e2.1 = 0 := (mul_eq_zero.mp hcomb2).resolve_left (by linarith)
    have hne12 : e1.1 ≠ e1.2 := fun h => ne_of_lt h1.2.2 (by rw [h])
    exact hgp e1.1 h1.1 e1.2 h1.2.1 e2.1 h2.1 hne12 hdisj1 hdisj3 hcr1
  have hne_c1 : cross e1.1 e1.2 e2.1 ≠ 0 :=
    hgp e1.1 h1.1 e1.2 h1.2.1 e2.1 h2.1 (fun h => ne_of_lt h1.2.2 (by rw [h])) hdisj1 hdisj3
  have hne_c2 : cross e2.1 e2.2 e1.1 ≠ 0 :=
    hgp e2.1 h2.1 e2.2 h2.2.1 e1.1 h1.1 (fun h => ne_of_lt h2.2.2 (by rw [h]))
      hdisj1.symm hdisj2.symm
  refine ⟨hdisj1, hdisj2, hdisj3, hdisj4, ?_, ?_⟩
  · have hprod : cross e1.1 e1.2 e2.2 = -((1 - mu) / mu) * cross e1.1 e1.2 e2.1 := by
      field_simp [ne_of_gt hmu0]; linarith
    rw [hprod]
    have hsq : 0 < (cross e1.1 e1.2 e2.1) ^ 2 := sq_pos_of_ne_zero hne_c1
    have hrat : 0 < (1 - mu) / mu := div_pos (by linarith) hmu0
    nlinarith
  · have hprod : cross e2.1 e2.2 e1.2 = -((1 - lam) / lam) * cross e2.1 e2.2 e1.1 := by
      field_simp [ne_of_gt hlam0]; linarith
    rw [hprod]
    have hsq : 0 < (cross e2.1 e2.2 e1.1) ^ 2 := sq_pos_of_ne_zero hne_c2
    have hrat : 0 < (1 - lam) / lam := div_pos (by linarith) hlam0
    nlinarith

lemma yVal_no_flip {V : Finset (ℝ × ℝ)} (hgp : GeneralPosition V)
    {e1 e2 : DirEdge} (h1 : e1.1 ∈ V ∧ e1.2 ∈ V ∧ e1.1.1 < e1.2.1)
    (h2 : e2.1 ∈ V ∧ e2.2 ∈ V ∧ e2.1.1 < e2.2.1) (hne : e1 ≠ e2) (hnc : ¬ Crosses e1 e2)
    {x1 x2 : ℝ} (hx1 : e1.1.1 ≤ x1 ∧ x1 ≤ e1.2.1 ∧ e2.1.1 ≤ x1 ∧ x1 ≤ e2.2.1)
    (hx2 : e1.1.1 ≤ x2 ∧ x2 ≤ e1.2.1 ∧ e2.1.1 ≤ x2 ∧ x2 ≤ e2.2.1)
    (hy1 : yVal e1 x1 < yVal e2 x1) (hy2 : yVal e2 x2 < yVal e1 x2) : False := by
  let a := yVal e2 x1 - yVal e1 x1
  let b := yVal e1 x2 - yVal e2 x2
  have ha : 0 < a := sub_pos.mpr hy1
  have hb : 0 < b := sub_pos.mpr hy2
  have hab : 0 < a + b := add_pos ha hb
  let θ := a / (a + b)
  have hθ0 : 0 < θ := div_pos ha hab
  have hθ1 : θ < 1 := (div_lt_one hab).mpr (by linarith)
  let x := (1 - θ) * x1 + θ * x2
  have hne_x : x1 ≠ x2 := fun h => by rw [h] at hy1; linarith
  have hx1_lt : e1.1.1 < x ∧ x < e1.2.1 := by
    rcases lt_or_gt_of_ne hne_x with h | h <;> constructor <;> nlinarith
  have hx2_lt : e2.1.1 < x ∧ x < e2.2.1 := by
    rcases lt_or_gt_of_ne hne_x with h | h <;> constructor <;> nlinarith
  have hy_lin : ∀ e : DirEdge, e.1.1 < e.2.1 →
      yVal e x = (1 - θ) * yVal e x1 + θ * yVal e x2 := by
    intro e he
    have hd : e.2.1 - e.1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt he)
    simp only [yVal, x]
    field_simp [hd]
    ring
  have hy_eq : yVal e1 x = yVal e2 x := by
    rw [hy_lin e1 h1.2.2, hy_lin e2 h2.2.2]
    dsimp only [θ, a, b]
    field_simp [ne_of_gt hab]
    ring
  exact hnc (crosses_of_yVal_eq hgp h1 h2 hne hx1_lt hx2_lt hy_eq)

open Classical in
lemma components_ge_sub {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (α × α)) :
    Fintype.card α ≤
      (Finset.univ.image (Quot.mk (Relation.EqvGen (fun a b => (a, b) ∈ P ∨ (b, a) ∈ P)))).card +
        P.card := by
  induction P using Finset.induction with
  | empty =>
    have heq : ∀ a b : α,
        Relation.EqvGen (fun x y => (x, y) ∈ (∅ : Finset (α × α)) ∨ (y, x) ∈ (∅ : Finset (α × α)))
          a b ↔ a = b := by
      intro a b
      constructor
      · intro h
        induction h with
        | rel x y hr => simp at hr
        | refl x => rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
      · rintro rfl; exact Relation.EqvGen.refl a
    have hinj : Function.Injective (Quot.mk (Relation.EqvGen
        (fun x y => (x, y) ∈ (∅ : Finset (α × α)) ∨ (y, x) ∈ (∅ : Finset (α × α))))) := by
      intro a b h
      have hrel := Quotient.exact (s := Relation.EqvGen.setoid _) h
      exact (heq a b).mp hrel
    rw [Finset.card_empty, add_zero, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  | insert e P he ih =>
    rw [Finset.card_insert_of_notMem he]
    let R := Relation.EqvGen (fun a b => (a, b) ∈ P ∨ (b, a) ∈ P)
    let R' := Relation.EqvGen (fun a b => (a, b) ∈ insert e P ∨ (b, a) ∈ insert e P)
    have hRR' : ∀ a b, R a b → R' a b := by
      intro a b h
      induction h with
      | rel x y hr =>
        refine Relation.EqvGen.rel x y ?_
        rcases hr with hr | hr
        · exact Or.inl (Finset.mem_insert_of_mem hr)
        · exact Or.inr (Finset.mem_insert_of_mem hr)
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ihh => exact Relation.EqvGen.symm _ _ ihh
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hR'_eq : ∀ a b, R' a b → R a b ∨ (R a e.1 ∧ R b e.2) ∨ (R a e.2 ∧ R b e.1) := by
      intro a b h
      induction h with
      | rel x y hr =>
        rcases hr with hr | hr
        · rcases Finset.mem_insert.mp hr with hxy | hxy
          · right; left; exact ⟨hxy ▸ Relation.EqvGen.refl _, hxy ▸ Relation.EqvGen.refl _⟩
          · exact Or.inl (Relation.EqvGen.rel x y (Or.inl hxy))
        · rcases Finset.mem_insert.mp hr with hyx | hyx
          · right; right; exact ⟨hyx ▸ Relation.EqvGen.refl _, hyx ▸ Relation.EqvGen.refl _⟩
          · exact Or.inl (Relation.EqvGen.rel x y (Or.inr hyx))
      | refl x => exact Or.inl (Relation.EqvGen.refl x)
      | symm x y _ ihh =>
        rcases ihh with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
      | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
        · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
        · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
        · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
    let q : Quot R → Quot R' := Quot.lift (Quot.mk R') (fun a b h => Quot.sound (hRR' a b h))
    let S0 := Finset.univ.image (Quot.mk R)
    let S1 := Finset.univ.image (Quot.mk R')
    have hq_maps : ∀ x ∈ S0.erase (Quot.mk R e.1), q x ∈ S1 := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hq_inj : Set.InjOn q (S0.erase (Quot.mk R e.1)) := by
      intro x hx y hy hxy
      have hxu : x ≠ Quot.mk R e.1 := (Finset.mem_erase.mp hx).1
      have hyu : y ≠ Quot.mk R e.1 := (Finset.mem_erase.mp hy).1
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
      have hR'ab : R' a b := Quotient.exact (s := Relation.EqvGen.setoid _) hxy
      rcases hR'_eq a b hR'ab with hab | ⟨ha1, _⟩ | ⟨_, hb1⟩
      · exact Quot.sound hab
      · exact False.elim (hxu (Quot.sound ha1))
      · exact False.elim (hyu (Quot.sound hb1))
    have hcard_le : (S0.erase (Quot.mk R e.1)).card ≤ S1.card :=
      Finset.card_le_card_of_injOn q hq_maps hq_inj
    have hmem_u : Quot.mk R e.1 ∈ S0 := Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩
    have herase : (S0.erase (Quot.mk R e.1)).card + 1 = S0.card :=
      Finset.card_erase_add_one hmem_u
    change Fintype.card α ≤ S1.card + (P.card + 1)
    change Fintype.card α ≤ S0.card + P.card at ih
    omega

lemma strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (a : Fin m) :
    f a = a := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hge : ∀ x : Fin (m + 1), x.val ≤ (f x).val := by
      intro x
      induction x using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ x ihx =>
        have hltv : (f x.castSucc).val < (f x.succ).val := hf (Fin.castSucc_lt_succ (i := x))
        simp only [Fin.val_succ, Fin.val_castSucc] at ihx ⊢
        omega
    have hle : ∀ x : Fin (m + 1), (f x).val ≤ x.val := by
      intro x
      induction x using Fin.reverseInduction with
      | last => have := (f (Fin.last m)).isLt; simp only [Fin.val_last]; omega
      | cast x ihx =>
        have hltv : (f x.castSucc).val < (f x.succ).val := hf (Fin.castSucc_lt_succ (i := x))
        simp only [Fin.val_succ, Fin.val_castSucc] at ihx ⊢
        omega
    exact Fin.ext (le_antisymm (hle a) (hge a))

lemma planar_edge_bound {V : Finset (ℝ × ℝ)} (hgp : GeneralPosition V)
    (hxdist : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p.1 ≠ q.1)
    {E : Finset DirEdge} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1)
    (hnc : ∀ e1 ∈ E, ∀ e2 ∈ E, ¬ Crosses e1 e2) :
    E.card ≤ 3 * V.card := by
  classical
  set n := V.card with hn_def
  by_cases hn0 : n = 0
  · have hVempty : V = ∅ := Finset.card_eq_zero.mp hn0
    have hEempty : E = ∅ := Finset.eq_empty_of_forall_notMem (fun e he => by
      have := (hE e he).1; rw [hVempty] at this; exact Finset.notMem_empty _ this)
    rw [hEempty, Finset.card_empty]; omega
  have hxs_card : (V.image Prod.fst).card = n :=
    Finset.card_image_of_injOn (fun p hp q hq h => by
      by_contra hne; exact hxdist p hp q hq hne h)
  let xEmb : Fin n ↪o ℝ := (V.image Prod.fst).orderEmbOfFin hxs_card
  have hx_mem : ∀ i : Fin n, ∃ p ∈ V, p.1 = xEmb i := fun i => by
    have hmem : xEmb i ∈ V.image Prod.fst := Finset.orderEmbOfFin_mem _ hxs_card i
    exact Finset.mem_image.mp hmem
  let v : Fin n → ℝ × ℝ := fun i => (hx_mem i).choose
  have hv_mem : ∀ i : Fin n, v i ∈ V := fun i => (hx_mem i).choose_spec.1
  have hv_x : ∀ i : Fin n, (v i).1 = xEmb i := fun i => (hx_mem i).choose_spec.2
  have hv_mono : StrictMono (fun i : Fin n => (v i).1) := fun a b hab => by
    dsimp only; rw [hv_x, hv_x]; exact xEmb.strictMono hab
  have hv_surj : ∀ p ∈ V, ∃ i : Fin n, v i = p := by
    intro p hp
    have hpx : p.1 ∈ V.image Prod.fst := Finset.mem_image_of_mem Prod.fst hp
    obtain ⟨i, hi⟩ := (Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin _ hxs_card]; exact hpx))
    refine ⟨i, ?_⟩
    by_contra hne
    exact hxdist (v i) (hv_mem i) p hp hne (by rw [hv_x, hi])
  let m : Fin (n + 1) → ℝ := fun s =>
    if hs0 : s.val = 0 then (v ⟨0, by omega⟩).1 - 1
    else if hsn : s.val = n then (v ⟨n - 1, by omega⟩).1 + 1
    else ((v ⟨s.val - 1, by omega⟩).1 + (v ⟨s.val, by omega⟩).1) / 2
  have hm_gt : ∀ (s : Fin (n + 1)) (i : Fin n), i.val < s.val → (v i).1 < m s := by
    intro s i hi
    dsimp only [m]
    split_ifs with hs0 hsn
    · omega
    · have hle : (v i).1 ≤ (v ⟨n - 1, by omega⟩).1 :=
        hv_mono.monotone (show i.val ≤ n - 1 by omega)
      linarith
    · have hle : (v i).1 ≤ (v ⟨s.val - 1, by omega⟩).1 :=
        hv_mono.monotone (show i.val ≤ s.val - 1 by omega)
      have hlt : (v ⟨s.val - 1, by omega⟩).1 < (v ⟨s.val, by omega⟩).1 :=
        hv_mono (show s.val - 1 < s.val by omega)
      linarith
  have hm_lt : ∀ (s : Fin (n + 1)) (i : Fin n), s.val ≤ i.val → m s < (v i).1 := by
    intro s i hi
    dsimp only [m]
    split_ifs with hs0 hsn
    · have hle : (v ⟨0, by omega⟩).1 ≤ (v i).1 :=
        hv_mono.monotone (show 0 ≤ i.val by omega)
      linarith
    · omega
    · have hle : (v ⟨s.val, by omega⟩).1 ≤ (v i).1 :=
        hv_mono.monotone (show s.val ≤ i.val by omega)
      have hlt : (v ⟨s.val - 1, by omega⟩).1 < (v ⟨s.val, by omega⟩).1 :=
        hv_mono (show s.val - 1 < s.val by omega)
      linarith
  let A : Fin (n + 1) → Finset DirEdge := fun s =>
    E.filter (fun e => e.1.1 < m s ∧ m s < e.2.1)
  have hA_inj : ∀ s : Fin (n + 1), Set.InjOn (fun e => yVal e (m s)) (A s) := by
    intro s e1 he1 e2 he2 hy
    by_contra hne
    rcases Finset.mem_filter.mp he1 with ⟨he1E, h1l, h1r⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2E, h2l, h2r⟩
    exact hnc e1 he1E e2 he2E
      (crosses_of_yVal_eq hgp (hE e1 he1E) (hE e2 he2E) hne ⟨h1l, h1r⟩ ⟨h2l, h2r⟩ hy)
  have hA_ys_card : ∀ s : Fin (n + 1), ((A s).image (fun e => yVal e (m s))).card = (A s).card :=
    fun s => Finset.card_image_of_injOn (hA_inj s)
  let yEmb : ∀ s : Fin (n + 1), Fin (A s).card ↪o ℝ :=
    fun s => ((A s).image (fun e => yVal e (m s))).orderEmbOfFin (hA_ys_card s)
  have hedge_ex : ∀ (s : Fin (n + 1)) (i : Fin (A s).card),
      ∃ e ∈ A s, yVal e (m s) = yEmb s i := fun s i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ (hA_ys_card s) i)
  let ed : ∀ s : Fin (n + 1), Fin (A s).card → DirEdge := fun s i => (hedge_ex s i).choose
  have hed_mem : ∀ s i, ed s i ∈ A s := fun s i => (hedge_ex s i).choose_spec.1
  have hed_y : ∀ s i, yVal (ed s i) (m s) = yEmb s i := fun s i => (hedge_ex s i).choose_spec.2
  have hed_mono : ∀ s, StrictMono (fun i => yVal (ed s i) (m s)) := fun s a b hab => by
    dsimp only; rw [hed_y, hed_y]; exact (yEmb s).strictMono hab
  have hed_inj : ∀ s, Function.Injective (ed s) := fun s a b hab =>
    (hed_mono s).injective (by rw [hab])
  have hed_surj : ∀ s e, e ∈ A s → ∃ i : Fin (A s).card, ed s i = e := by
    intro s e he
    have hy : yVal e (m s) ∈ (A s).image (fun e => yVal e (m s)) := Finset.mem_image_of_mem _ he
    obtain ⟨i, hi⟩ := Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin _ (hA_ys_card s)]; exact hy)
    exact ⟨i, hA_inj s (hed_mem s i) he ((hed_y s i).trans hi)⟩
  let B : Fin n → Finset DirEdge := fun s =>
    E.filter (fun e => e.1.1 < (v s).1 ∧ (v s).1 < e.2.1)
  have hB_eq : ∀ s : Fin n, B s = A s.castSucc ∩ A s.succ := by
    intro s
    ext e
    simp only [B, A, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨heE, hlt1, hlt2⟩
      obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
      obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
      have ha_lt : a.val < s.val := by
        by_contra hge
        have : (v s).1 ≤ (v a).1 := hv_mono.monotone (by omega)
        rw [ha] at this; linarith
      have hs_lt : s.val < b.val := by
        by_contra hge
        have : (v b).1 ≤ (v s).1 := hv_mono.monotone (by omega)
        rw [hb] at this; linarith
      refine ⟨⟨heE, ?_, ?_⟩, ⟨heE, ?_, ?_⟩⟩
      · rw [← ha]; exact hm_gt s.castSucc a (by simp [ha_lt])
      · rw [← hb]; exact hm_lt s.castSucc b (by simp; omega)
      · rw [← ha]; exact hm_gt s.succ a (by simp; omega)
      · rw [← hb]; exact hm_lt s.succ b (by simp; omega)
    · rintro ⟨⟨heE, h1l, _⟩, ⟨_, _, h2r⟩⟩
      refine ⟨heE, ?_, ?_⟩
      · have : m s.castSucc < (v s).1 := hm_lt s.castSucc s (by simp)
        linarith
      · have : (v s).1 < m s.succ := hm_gt s.succ s (by simp)
        linarith
  have hB_not_v : ∀ (s : Fin n) (e : DirEdge), e ∈ B s → yVal e (v s).1 ≠ (v s).2 := by
    intro s e he hy
    rcases Finset.mem_filter.mp he with ⟨heE, hl, hr⟩
    have hcr := cross_yVal e (v s) (hE e heE).2.2
    rw [hy, sub_self, mul_zero] at hcr
    exact hgp e.1 (hE e heE).1 e.2 (hE e heE).2.1 (v s) (hv_mem s)
      (fun h => ne_of_lt (hE e heE).2.2 (by rw [h]))
      (fun h => ne_of_lt hl (by rw [h]))
      (fun h => ne_of_lt hr (by rw [h])) hcr
  let Bbot : Fin n → Finset DirEdge := fun s => (B s).filter (fun e => yVal e (v s).1 < (v s).2)
  let Btop : Fin n → Finset DirEdge := fun s => (B s).filter (fun e => (v s).2 < yVal e (v s).1)
  let Ein : Fin n → Finset DirEdge := fun s => (A s.castSucc).filter (fun e => e.2 = v s)
  let Eout : Fin n → Finset DirEdge := fun s => (A s.succ).filter (fun e => e.1 = v s)
  have hA_left_part : ∀ s : Fin n, A s.castSucc = Bbot s ∪ Ein s ∪ Btop s := by
    intro s
    ext e
    simp only [Finset.mem_union, Bbot, Btop, Ein, B, A, Finset.mem_filter]
    constructor
    · rintro ⟨heE, h1, h2⟩
      obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
      have hs_le : s.val ≤ b.val := by
        by_contra hlt
        have : (v b).1 < m s.castSucc := hm_gt s.castSucc b (by simp; omega)
        rw [hb] at this; linarith
      by_cases hbe : b = s
      · left; right; exact ⟨⟨heE, h1, h2⟩, by rw [← hb, hbe]⟩
      · have hlt_x : (v s).1 < e.2.1 := by
          rw [← hb]; exact hv_mono (show s.val < b.val by
            have : b.val ≠ s.val := fun h => hbe (Fin.ext h); omega)
        have hl_x : e.1.1 < (v s).1 := lt_trans h1 (hm_lt s.castSucc s (by simp))
        have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl_x, hlt_x⟩
        rcases lt_or_gt_of_ne (hB_not_v s e heB) with hlt | hgt
        · left; left; exact ⟨⟨heE, hl_x, hlt_x⟩, hlt⟩
        · right; exact ⟨⟨heE, hl_x, hlt_x⟩, hgt⟩
    · rintro ((⟨⟨heE, hl, hr⟩, _⟩ | ⟨h, _⟩) | ⟨⟨heE, hl, hr⟩, _⟩)
      · have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl, hr⟩
        rw [hB_eq s] at heB
        exact Finset.mem_filter.mp (Finset.mem_inter.mp heB).1
      · exact h
      · have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl, hr⟩
        rw [hB_eq s] at heB
        exact Finset.mem_filter.mp (Finset.mem_inter.mp heB).1
  have hA_right_part : ∀ s : Fin n, A s.succ = Bbot s ∪ Eout s ∪ Btop s := by
    intro s
    ext e
    simp only [Finset.mem_union, Bbot, Btop, Eout, B, A, Finset.mem_filter]
    constructor
    · rintro ⟨heE, h1, h2⟩
      obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
      have ha_le : a.val ≤ s.val := by
        by_contra hgt
        have : m s.succ < (v a).1 := hm_lt s.succ a (by simp; omega)
        rw [ha] at this; linarith
      by_cases hae : a = s
      · left; right; exact ⟨⟨heE, h1, h2⟩, by rw [← ha, hae]⟩
      · have hl_x : e.1.1 < (v s).1 := by
          rw [← ha]; exact hv_mono (show a.val < s.val by
            have : a.val ≠ s.val := fun h => hae (Fin.ext h); omega)
        have hr_x : (v s).1 < e.2.1 := lt_trans (hm_gt s.succ s (by simp)) h2
        have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl_x, hr_x⟩
        rcases lt_or_gt_of_ne (hB_not_v s e heB) with hlt | hgt
        · left; left; exact ⟨⟨heE, hl_x, hr_x⟩, hlt⟩
        · right; exact ⟨⟨heE, hl_x, hr_x⟩, hgt⟩
    · rintro ((⟨⟨heE, hl, hr⟩, _⟩ | ⟨h, _⟩) | ⟨⟨heE, hl, hr⟩, _⟩)
      · have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl, hr⟩
        rw [hB_eq s] at heB
        exact Finset.mem_filter.mp (Finset.mem_inter.mp heB).2
      · exact h
      · have heB : e ∈ B s := Finset.mem_filter.mpr ⟨heE, hl, hr⟩
        rw [hB_eq s] at heB
        exact Finset.mem_filter.mp (Finset.mem_inter.mp heB).2
  have hB_card : ∀ s : Fin n, (Bbot s).card + (Btop s).card = (B s).card := by
    intro s
    have hdisj : Disjoint (Bbot s) (Btop s) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
    have hunion : Bbot s ∪ Btop s = B s := by
      ext e
      simp only [Finset.mem_union, Bbot, Btop, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        rcases lt_or_gt_of_ne (hB_not_v s e he) with h | h
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨he, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAL_card : ∀ s : Fin n,
      (A s.castSucc).card = (Bbot s).card + (Ein s).card + (Btop s).card := by
    intro s
    have hd1 : Disjoint (Bbot s) (Ein s) := Finset.disjoint_left.mpr (fun e h1 h2 => by
      have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have he2 := (Finset.mem_filter.mp h2).2
      rw [he2] at hr; exact lt_irrefl _ hr)
    have hd2 : Disjoint (Bbot s ∪ Ein s) (Btop s) := Finset.disjoint_left.mpr (fun e h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      · have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
        have he2 := (Finset.mem_filter.mp h1).2
        rw [he2] at hr; exact lt_irrefl _ hr)
    rw [hA_left_part s, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hAR_card : ∀ s : Fin n, (A s.succ).card = (Bbot s).card + (Eout s).card + (Btop s).card := by
    intro s
    have hd1 : Disjoint (Bbot s) (Eout s) := Finset.disjoint_left.mpr (fun e h1 h2 => by
      have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have he1 := (Finset.mem_filter.mp h2).2
      rw [he1] at hl; exact lt_irrefl _ hl)
    have hd2 : Disjoint (Bbot s ∪ Eout s) (Btop s) := Finset.disjoint_left.mpr (fun e h1 h2 => by
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      · have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
        have he1 := (Finset.mem_filter.mp h1).2
        rw [he1] at hl; exact lt_irrefl _ hl)
    rw [hA_right_part s, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hord_bot_in : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Bbot s → e2 ∈ Ein s → yVal e1 (m s.castSucc) < yVal e2 (m s.castSucc) := by
    intro s e1 e2 h1 h2
    have h1B := (Finset.mem_filter.mp h1).1
    have h1E := (Finset.mem_filter.mp h1B).1
    have h1A := (Finset.mem_inter.mp ((hB_eq s) ▸ h1B)).1
    have h2A := (Finset.mem_filter.mp h2).1
    have h2E := (Finset.mem_filter.mp h2A).1
    have hne : e1 ≠ e2 := fun heq => by
      have := (Finset.mem_filter.mp h1B).2.2
      rw [heq, (Finset.mem_filter.mp h2).2] at this; exact lt_irrefl _ this
    have hne_y : yVal e1 (m s.castSucc) ≠ yVal e2 (m s.castSucc) :=
      fun h => hne (hA_inj s.castSucc h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 := by
        have h2v : e2.2 = v s := (Finset.mem_filter.mp h2).2
        have hy2v : yVal e2 (v s).1 = (v s).2 := by
          rw [← h2v]; exact yVal_right e2 (hE e2 h2E).2.2
        rw [hy2v]; exact (Finset.mem_filter.mp h1).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨le_of_lt (Finset.mem_filter.mp h1B).2.1, le_of_lt (Finset.mem_filter.mp h1B).2.2,
         le_of_lt (lt_trans (Finset.mem_filter.mp h2A).2.1 (hm_lt s.castSucc s (by simp))),
         by rw [(Finset.mem_filter.mp h2).2]⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_in_top : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Ein s → e2 ∈ Btop s → yVal e1 (m s.castSucc) < yVal e2 (m s.castSucc) := by
    intro s e1 e2 h1 h2
    have h2B := (Finset.mem_filter.mp h2).1
    have h2E := (Finset.mem_filter.mp h2B).1
    have h2A := (Finset.mem_inter.mp ((hB_eq s) ▸ h2B)).1
    have h1A := (Finset.mem_filter.mp h1).1
    have h1E := (Finset.mem_filter.mp h1A).1
    have hne : e1 ≠ e2 := fun heq => by
      have := (Finset.mem_filter.mp h2B).2.2
      rw [← heq, (Finset.mem_filter.mp h1).2] at this; exact lt_irrefl _ this
    have hne_y : yVal e1 (m s.castSucc) ≠ yVal e2 (m s.castSucc) :=
      fun h => hne (hA_inj s.castSucc h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 := by
        have h1v : e1.2 = v s := (Finset.mem_filter.mp h1).2
        have hy1v : yVal e1 (v s).1 = (v s).2 := by
          rw [← h1v]; exact yVal_right e1 (hE e1 h1E).2.2
        rw [hy1v]; exact (Finset.mem_filter.mp h2).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨le_of_lt (lt_trans (Finset.mem_filter.mp h1A).2.1 (hm_lt s.castSucc s (by simp))),
         by rw [(Finset.mem_filter.mp h1).2],
         le_of_lt (Finset.mem_filter.mp h2B).2.1, le_of_lt (Finset.mem_filter.mp h2B).2.2⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_bot_top_L : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Bbot s → e2 ∈ Btop s → yVal e1 (m s.castSucc) < yVal e2 (m s.castSucc) := by
    intro s e1 e2 h1 h2
    have h1B := (Finset.mem_filter.mp h1).1
    have h2B := (Finset.mem_filter.mp h2).1
    have h1E := (Finset.mem_filter.mp h1B).1
    have h2E := (Finset.mem_filter.mp h2B).1
    have h1A := (Finset.mem_inter.mp ((hB_eq s) ▸ h1B)).1
    have h2A := (Finset.mem_inter.mp ((hB_eq s) ▸ h2B)).1
    have hne : e1 ≠ e2 := fun heq => lt_asymm (Finset.mem_filter.mp h1).2
      (heq ▸ (Finset.mem_filter.mp h2).2)
    have hne_y : yVal e1 (m s.castSucc) ≠ yVal e2 (m s.castSucc) :=
      fun h => hne (hA_inj s.castSucc h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 :=
        lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨le_of_lt (Finset.mem_filter.mp h1B).2.1, le_of_lt (Finset.mem_filter.mp h1B).2.2,
         le_of_lt (Finset.mem_filter.mp h2B).2.1, le_of_lt (Finset.mem_filter.mp h2B).2.2⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_bot_out : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Bbot s → e2 ∈ Eout s → yVal e1 (m s.succ) < yVal e2 (m s.succ) := by
    intro s e1 e2 h1 h2
    have h1B := (Finset.mem_filter.mp h1).1
    have h1E := (Finset.mem_filter.mp h1B).1
    have h1A := (Finset.mem_inter.mp ((hB_eq s) ▸ h1B)).2
    have h2A := (Finset.mem_filter.mp h2).1
    have h2E := (Finset.mem_filter.mp h2A).1
    have hne : e1 ≠ e2 := fun heq => by
      have := (Finset.mem_filter.mp h1B).2.1
      rw [heq, (Finset.mem_filter.mp h2).2] at this; exact lt_irrefl _ this
    have hne_y : yVal e1 (m s.succ) ≠ yVal e2 (m s.succ) :=
      fun h => hne (hA_inj s.succ h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 := by
        have h2v : e2.1 = v s := (Finset.mem_filter.mp h2).2
        have hy2v : yVal e2 (v s).1 = (v s).2 := by rw [← h2v]; exact yVal_left e2
        rw [hy2v]; exact (Finset.mem_filter.mp h1).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨le_of_lt (Finset.mem_filter.mp h1B).2.1, le_of_lt (Finset.mem_filter.mp h1B).2.2,
         by rw [(Finset.mem_filter.mp h2).2],
         le_of_lt (lt_trans (hm_gt s.succ s (by simp)) (Finset.mem_filter.mp h2A).2.2)⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_out_top : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Eout s → e2 ∈ Btop s → yVal e1 (m s.succ) < yVal e2 (m s.succ) := by
    intro s e1 e2 h1 h2
    have h2B := (Finset.mem_filter.mp h2).1
    have h2E := (Finset.mem_filter.mp h2B).1
    have h2A := (Finset.mem_inter.mp ((hB_eq s) ▸ h2B)).2
    have h1A := (Finset.mem_filter.mp h1).1
    have h1E := (Finset.mem_filter.mp h1A).1
    have hne : e1 ≠ e2 := fun heq => by
      have := (Finset.mem_filter.mp h2B).2.1
      rw [← heq, (Finset.mem_filter.mp h1).2] at this; exact lt_irrefl _ this
    have hne_y : yVal e1 (m s.succ) ≠ yVal e2 (m s.succ) :=
      fun h => hne (hA_inj s.succ h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 := by
        have h1v : e1.1 = v s := (Finset.mem_filter.mp h1).2
        have hy1v : yVal e1 (v s).1 = (v s).2 := by rw [← h1v]; exact yVal_left e1
        rw [hy1v]; exact (Finset.mem_filter.mp h2).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨by rw [(Finset.mem_filter.mp h1).2],
         le_of_lt (lt_trans (hm_gt s.succ s (by simp)) (Finset.mem_filter.mp h1A).2.2),
         le_of_lt (Finset.mem_filter.mp h2B).2.1, le_of_lt (Finset.mem_filter.mp h2B).2.2⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_bot_top_R : ∀ (s : Fin n) (e1 e2 : DirEdge),
      e1 ∈ Bbot s → e2 ∈ Btop s → yVal e1 (m s.succ) < yVal e2 (m s.succ) := by
    intro s e1 e2 h1 h2
    have h1B := (Finset.mem_filter.mp h1).1
    have h2B := (Finset.mem_filter.mp h2).1
    have h1E := (Finset.mem_filter.mp h1B).1
    have h2E := (Finset.mem_filter.mp h2B).1
    have h1A := (Finset.mem_inter.mp ((hB_eq s) ▸ h1B)).2
    have h2A := (Finset.mem_inter.mp ((hB_eq s) ▸ h2B)).2
    have hne : e1 ≠ e2 := fun heq => lt_asymm (Finset.mem_filter.mp h1).2
      (heq ▸ (Finset.mem_filter.mp h2).2)
    have hne_y : yVal e1 (m s.succ) ≠ yVal e2 (m s.succ) :=
      fun h => hne (hA_inj s.succ h1A h2A h)
    rcases lt_or_gt_of_ne hne_y with hlt | hgt
    · exact hlt
    · exfalso
      have hvs : yVal e1 (v s).1 < yVal e2 (v s).1 :=
        lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
        ⟨le_of_lt (Finset.mem_filter.mp h1B).2.1, le_of_lt (Finset.mem_filter.mp h1B).2.2,
         le_of_lt (Finset.mem_filter.mp h2B).2.1, le_of_lt (Finset.mem_filter.mp h2B).2.2⟩
        ⟨le_of_lt (Finset.mem_filter.mp h1A).2.1, le_of_lt (Finset.mem_filter.mp h1A).2.2,
         le_of_lt (Finset.mem_filter.mp h2A).2.1, le_of_lt (Finset.mem_filter.mp h2A).2.2⟩
        hvs hgt
  have hord_LR : ∀ (s : Fin n) (e1 e2 : DirEdge), e1 ∈ B s → e2 ∈ B s →
      (yVal e1 (m s.castSucc) < yVal e2 (m s.castSucc) ↔
        yVal e1 (m s.succ) < yVal e2 (m s.succ)) := by
    intro s e1 e2 h1 h2
    have h1E := (Finset.mem_filter.mp h1).1
    have h2E := (Finset.mem_filter.mp h2).1
    have h1AL := (Finset.mem_inter.mp ((hB_eq s) ▸ h1)).1
    have h2AL := (Finset.mem_inter.mp ((hB_eq s) ▸ h2)).1
    have h1AR := (Finset.mem_inter.mp ((hB_eq s) ▸ h1)).2
    have h2AR := (Finset.mem_inter.mp ((hB_eq s) ▸ h2)).2
    constructor
    · intro hlt
      have hne : e1 ≠ e2 := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
      rcases lt_or_gt_of_ne (fun h => hne (hA_inj s.succ h1AR h2AR h)) with h | h
      · exact h
      · exact False.elim (yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
          ⟨le_of_lt (Finset.mem_filter.mp h1AL).2.1, le_of_lt (Finset.mem_filter.mp h1AL).2.2,
           le_of_lt (Finset.mem_filter.mp h2AL).2.1, le_of_lt (Finset.mem_filter.mp h2AL).2.2⟩
          ⟨le_of_lt (Finset.mem_filter.mp h1AR).2.1, le_of_lt (Finset.mem_filter.mp h1AR).2.2,
           le_of_lt (Finset.mem_filter.mp h2AR).2.1, le_of_lt (Finset.mem_filter.mp h2AR).2.2⟩
          hlt h)
    · intro hlt
      have hne : e1 ≠ e2 := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
      rcases lt_or_gt_of_ne (fun h => hne (hA_inj s.castSucc h1AL h2AL h)) with h | h
      · exact h
      · exact False.elim (yVal_no_flip hgp (hE e1 h1E) (hE e2 h2E) hne (hnc e1 h1E e2 h2E)
          ⟨le_of_lt (Finset.mem_filter.mp h1AR).2.1, le_of_lt (Finset.mem_filter.mp h1AR).2.2,
           le_of_lt (Finset.mem_filter.mp h2AR).2.1, le_of_lt (Finset.mem_filter.mp h2AR).2.2⟩
          ⟨le_of_lt (Finset.mem_filter.mp h1AL).2.1, le_of_lt (Finset.mem_filter.mp h1AL).2.2,
           le_of_lt (Finset.mem_filter.mp h2AL).2.1, le_of_lt (Finset.mem_filter.mp h2AL).2.2⟩
          hlt h)
  have hprefix_L : ∀ (s : Fin n) (i : Fin (A s.castSucc).card),
      (ed s.castSucc i ∈ Bbot s ↔ i.val < (Bbot s).card) ∧
      (ed s.castSucc i ∈ Ein s ↔ (Bbot s).card ≤ i.val ∧ i.val < (Bbot s).card + (Ein s).card) ∧
      (ed s.castSucc i ∈ Btop s ↔ (Bbot s).card + (Ein s).card ≤ i.val) := by
    intro s i
    let e := ed s.castSucc i
    have hless_card : ((A s.castSucc).filter
        (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc))).card = i.val := by
      have hbij : ((A s.castSucc).filter
          (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc))).card =
          (Finset.univ.filter (fun j : Fin (A s.castSucc).card => j.val < i.val)).card := by
        refine Finset.card_bij
          (fun e' he' => (hed_surj s.castSucc e' (Finset.mem_filter.mp he').1).choose) ?_ ?_ ?_
        · intro e' he'
          have hmem := (Finset.mem_filter.mp he').1
          have hlt := (Finset.mem_filter.mp he').2
          set j := (hed_surj s.castSucc e' hmem).choose
          have hj : ed s.castSucc j = e' := (hed_surj s.castSucc e' hmem).choose_spec
          rw [← hj] at hlt
          have hjlt : j < i := (hed_mono s.castSucc).lt_iff_lt.mp hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
        · intro e1 he1 e2 he2 heq
          have h1 := (hed_surj s.castSucc e1 (Finset.mem_filter.mp he1).1).choose_spec
          have h2 := (hed_surj s.castSucc e2 (Finset.mem_filter.mp he2).1).choose_spec
          rw [← h1, ← h2, heq]
        · intro j hj
          have hjlt : j < i := (Finset.mem_filter.mp hj).2
          refine ⟨ed s.castSucc j,
            Finset.mem_filter.mpr ⟨hed_mem s.castSucc j, hed_mono s.castSucc hjlt⟩, ?_⟩
          exact hed_inj s.castSucc
            (hed_surj s.castSucc (ed s.castSucc j) (hed_mem s.castSucc j)).choose_spec
      rw [hbij]
      have hcard_lt : (Finset.univ.filter (fun j : Fin (A s.castSucc).card => j.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro a ha
          have halt := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_trans halt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩, rfl⟩
      rw [hcard_lt, Finset.card_range]
    have hbot : e ∈ Bbot s → i.val < (Bbot s).card := by
      intro he
      have hsub : (A s.castSucc).filter (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc)) ⊆
          (Bbot s).erase e := by
        intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨hA', hlt⟩
        have hne : e' ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        refine Finset.mem_erase.mpr ⟨hne, ?_⟩
        rw [hA_left_part s] at hA'
        rcases Finset.mem_union.mp hA' with h1 | htop
        · rcases Finset.mem_union.mp h1 with hbot' | hin'
          · exact hbot'
          · exact False.elim (lt_asymm hlt (hord_bot_in s e e' he hin'))
        · exact False.elim (lt_asymm hlt (hord_bot_top_L s e e' he htop))
      have hle := Finset.card_le_card hsub
      rw [hless_card] at hle
      have her := Finset.card_erase_add_one he
      omega
    have hin : e ∈ Ein s → (Bbot s).card ≤ i.val ∧ i.val < (Bbot s).card + (Ein s).card := by
      intro he
      constructor
      · have hsub : Bbot s ⊆
            (A s.castSucc).filter (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc)) := by
          intro e' he'
          have he'A : e' ∈ A s.castSucc := by
            rw [hA_left_part s]; exact Finset.mem_union_left _ (Finset.mem_union_left _ he')
          exact Finset.mem_filter.mpr ⟨he'A, hord_bot_in s e' e he' he⟩
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : (A s.castSucc).filter
            (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc)) ⊆
            Bbot s ∪ (Ein s).erase e := by
          intro e' he'
          rcases Finset.mem_filter.mp he' with ⟨hA', hlt⟩
          have hne : e' ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [hA_left_part s] at hA'
          rcases Finset.mem_union.mp hA' with h1 | htop
          · rcases Finset.mem_union.mp h1 with hbot' | hin'
            · exact Finset.mem_union_left _ hbot'
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hin'⟩)
          · exact False.elim (lt_asymm hlt (hord_in_top s e e' he htop))
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le (Bbot s) ((Ein s).erase e)
        have her := Finset.card_erase_add_one he
        omega
    have htop : e ∈ Btop s → (Bbot s).card + (Ein s).card ≤ i.val := by
      intro he
      have hsub : Bbot s ∪ Ein s ⊆
          (A s.castSucc).filter (fun e' => yVal e' (m s.castSucc) < yVal e (m s.castSucc)) := by
        intro e' he'
        have he'A : e' ∈ A s.castSucc := by rw [hA_left_part s]; exact Finset.mem_union_left _ he'
        rcases Finset.mem_union.mp he' with hbot' | hin'
        · exact Finset.mem_filter.mpr ⟨he'A, hord_bot_top_L s e' e hbot' he⟩
        · exact Finset.mem_filter.mpr ⟨he'A, hord_in_top s e' e hin' he⟩
      have hd1 : Disjoint (Bbot s) (Ein s) := Finset.disjoint_left.mpr (fun e' h1 h2 => by
        have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
        rw [(Finset.mem_filter.mp h2).2] at hr; exact lt_irrefl _ hr)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd1, hless_card] at hle
      exact hle
    have hmemA : e ∈ Bbot s ∪ Ein s ∪ Btop s := by rw [← hA_left_part s]; exact hed_mem s.castSucc i
    refine ⟨⟨hbot, fun hlt => ?_⟩, ⟨hin, fun ⟨h1, h2⟩ => ?_⟩, ⟨htop, fun hle => ?_⟩⟩
    · rcases Finset.mem_union.mp hmemA with h1 | ht
      · rcases Finset.mem_union.mp h1 with hb | hi
        · exact hb
        · have := (hin hi).1; omega
      · have := htop ht; omega
    · rcases Finset.mem_union.mp hmemA with h | ht
      · rcases Finset.mem_union.mp h with hb | hi
        · have := hbot hb; omega
        · exact hi
      · have := htop ht; omega
    · rcases Finset.mem_union.mp hmemA with h | ht
      · rcases Finset.mem_union.mp h with hb | hi
        · have := hbot hb; omega
        · have := (hin hi).2; omega
      · exact ht
  have hprefix_R : ∀ (s : Fin n) (i : Fin (A s.succ).card),
      (ed s.succ i ∈ Bbot s ↔ i.val < (Bbot s).card) ∧
      (ed s.succ i ∈ Eout s ↔ (Bbot s).card ≤ i.val ∧ i.val < (Bbot s).card + (Eout s).card) ∧
      (ed s.succ i ∈ Btop s ↔ (Bbot s).card + (Eout s).card ≤ i.val) := by
    intro s i
    let e := ed s.succ i
    have hless_card : ((A s.succ).filter
        (fun e' => yVal e' (m s.succ) < yVal e (m s.succ))).card = i.val := by
      have hbij : ((A s.succ).filter (fun e' => yVal e' (m s.succ) < yVal e (m s.succ))).card =
          (Finset.univ.filter (fun j : Fin (A s.succ).card => j.val < i.val)).card := by
        refine Finset.card_bij
          (fun e' he' => (hed_surj s.succ e' (Finset.mem_filter.mp he').1).choose) ?_ ?_ ?_
        · intro e' he'
          have hmem := (Finset.mem_filter.mp he').1
          have hlt := (Finset.mem_filter.mp he').2
          set j := (hed_surj s.succ e' hmem).choose
          have hj : ed s.succ j = e' := (hed_surj s.succ e' hmem).choose_spec
          rw [← hj] at hlt
          have hjlt : j < i := (hed_mono s.succ).lt_iff_lt.mp hlt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
        · intro e1 he1 e2 he2 heq
          have h1 := (hed_surj s.succ e1 (Finset.mem_filter.mp he1).1).choose_spec
          have h2 := (hed_surj s.succ e2 (Finset.mem_filter.mp he2).1).choose_spec
          rw [← h1, ← h2, heq]
        · intro j hj
          have hjlt : j < i := (Finset.mem_filter.mp hj).2
          refine ⟨ed s.succ j, Finset.mem_filter.mpr ⟨hed_mem s.succ j, hed_mono s.succ hjlt⟩, ?_⟩
          exact hed_inj s.succ (hed_surj s.succ (ed s.succ j) (hed_mem s.succ j)).choose_spec
      rw [hbij]
      have hcard_lt : (Finset.univ.filter (fun j : Fin (A s.succ).card => j.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro a ha
          have halt := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_trans halt i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩, rfl⟩
      rw [hcard_lt, Finset.card_range]
    have hbot : e ∈ Bbot s → i.val < (Bbot s).card := by
      intro he
      have hsub : (A s.succ).filter (fun e' => yVal e' (m s.succ) < yVal e (m s.succ)) ⊆
          (Bbot s).erase e := by
        intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨hA', hlt⟩
        have hne : e' ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        refine Finset.mem_erase.mpr ⟨hne, ?_⟩
        rw [hA_right_part s] at hA'
        rcases Finset.mem_union.mp hA' with h1 | htop
        · rcases Finset.mem_union.mp h1 with hbot' | hout'
          · exact hbot'
          · exact False.elim (lt_asymm hlt (hord_bot_out s e e' he hout'))
        · exact False.elim (lt_asymm hlt (hord_bot_top_R s e e' he htop))
      have hle := Finset.card_le_card hsub
      rw [hless_card] at hle
      have her := Finset.card_erase_add_one he
      omega
    have hout : e ∈ Eout s → (Bbot s).card ≤ i.val ∧ i.val < (Bbot s).card + (Eout s).card := by
      intro he
      constructor
      · have hsub : Bbot s ⊆
            (A s.succ).filter (fun e' => yVal e' (m s.succ) < yVal e (m s.succ)) := by
          intro e' he'
          have he'A : e' ∈ A s.succ := by
            rw [hA_right_part s]; exact Finset.mem_union_left _ (Finset.mem_union_left _ he')
          exact Finset.mem_filter.mpr ⟨he'A, hord_bot_out s e' e he' he⟩
        have hle := Finset.card_le_card hsub
        omega
      · have hsub : (A s.succ).filter (fun e' => yVal e' (m s.succ) < yVal e (m s.succ)) ⊆
            Bbot s ∪ (Eout s).erase e := by
          intro e' he'
          rcases Finset.mem_filter.mp he' with ⟨hA', hlt⟩
          have hne : e' ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          rw [hA_right_part s] at hA'
          rcases Finset.mem_union.mp hA' with h1 | htop
          · rcases Finset.mem_union.mp h1 with hbot' | hout'
            · exact Finset.mem_union_left _ hbot'
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hout'⟩)
          · exact False.elim (lt_asymm hlt (hord_out_top s e e' he htop))
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le (Bbot s) ((Eout s).erase e)
        have her := Finset.card_erase_add_one he
        omega
    have htop : e ∈ Btop s → (Bbot s).card + (Eout s).card ≤ i.val := by
      intro he
      have hsub : Bbot s ∪ Eout s ⊆
          (A s.succ).filter (fun e' => yVal e' (m s.succ) < yVal e (m s.succ)) := by
        intro e' he'
        have he'A : e' ∈ A s.succ := by rw [hA_right_part s]; exact Finset.mem_union_left _ he'
        rcases Finset.mem_union.mp he' with hbot' | hout'
        · exact Finset.mem_filter.mpr ⟨he'A, hord_bot_top_R s e' e hbot' he⟩
        · exact Finset.mem_filter.mpr ⟨he'A, hord_out_top s e' e hout' he⟩
      have hd1 : Disjoint (Bbot s) (Eout s) := Finset.disjoint_left.mpr (fun e' h1 h2 => by
        have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        rw [(Finset.mem_filter.mp h2).2] at hl; exact lt_irrefl _ hl)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd1, hless_card] at hle
      exact hle
    have hmemA : e ∈ Bbot s ∪ Eout s ∪ Btop s := by rw [← hA_right_part s]; exact hed_mem s.succ i
    refine ⟨⟨hbot, fun hlt => ?_⟩, ⟨hout, fun ⟨h1, h2⟩ => ?_⟩, ⟨htop, fun hle => ?_⟩⟩
    · rcases Finset.mem_union.mp hmemA with h1 | ht
      · rcases Finset.mem_union.mp h1 with hb | ho
        · exact hb
        · have := (hout ho).1; omega
      · have := htop ht; omega
    · rcases Finset.mem_union.mp hmemA with h | ht
      · rcases Finset.mem_union.mp h with hb | ho
        · have := hbot hb; omega
        · exact ho
      · have := htop ht; omega
    · rcases Finset.mem_union.mp hmemA with h | ht
      · rcases Finset.mem_union.mp h with hb | ho
        · have := hbot hb; omega
        · have := (hout ho).2; omega
      · exact ht
  have hmatch_bot : ∀ (s : Fin n) (j : ℕ) (hj : j < (Bbot s).card),
      ed s.castSucc ⟨j, by have := hAL_card s; omega⟩ =
        ed s.succ ⟨j, by have := hAR_card s; omega⟩ := by
    intro s j hj
    have hbij : ∀ (a : ℕ) (ha : a < (Bbot s).card) (b : ℕ) (hb : b < (Bbot s).card),
        (yVal (ed s.castSucc ⟨a, by have := hAL_card s; omega⟩) (m s.castSucc) <
          yVal (ed s.castSucc ⟨b, by have := hAL_card s; omega⟩) (m s.castSucc)) ↔
        (yVal (ed s.castSucc ⟨a, by have := hAL_card s; omega⟩) (m s.succ) <
          yVal (ed s.castSucc ⟨b, by have := hAL_card s; omega⟩) (m s.succ)) := fun a ha b hb =>
      hord_LR s _ _
        (Finset.mem_filter.mp ((hprefix_L s ⟨a, by have := hAL_card s; omega⟩).1.mpr ha)).1
        (Finset.mem_filter.mp ((hprefix_L s ⟨b, by have := hAL_card s; omega⟩).1.mpr hb)).1
    let fL : Fin (Bbot s).card → DirEdge :=
      fun a => ed s.castSucc ⟨a.val, by have := hAL_card s; have := a.isLt; omega⟩
    let fR : Fin (Bbot s).card → DirEdge :=
      fun a => ed s.succ ⟨a.val, by have := hAR_card s; have := a.isLt; omega⟩
    have hL_in_R : ∀ a : Fin (Bbot s).card, ∃ b : Fin (Bbot s).card, fR b = fL a := by
      intro a
      have haB : fL a ∈ Bbot s := (hprefix_L s _).1.mpr a.isLt
      have haAR : fL a ∈ A s.succ := by
        rw [hA_right_part s]; exact Finset.mem_union_left _ (Finset.mem_union_left _ haB)
      obtain ⟨idx, hidx⟩ := hed_surj s.succ (fL a) haAR
      have hidx_lt : idx.val < (Bbot s).card := (hprefix_R s idx).1.mp (hidx.symm ▸ haB)
      exact ⟨⟨idx.val, hidx_lt⟩, hidx⟩
    let perm : Fin (Bbot s).card → Fin (Bbot s).card := fun a => (hL_in_R a).choose
    have hperm_eq : ∀ a, fR (perm a) = fL a := fun a => (hL_in_R a).choose_spec
    have hperm_mono : StrictMono perm := by
      intro a b hab
      have hltL : yVal (fL a) (m s.castSucc) < yVal (fL b) (m s.castSucc) :=
        hed_mono s.castSucc hab
      have hltR : yVal (fL a) (m s.succ) < yVal (fL b) (m s.succ) :=
        (hbij a.val a.isLt b.val b.isLt).mp hltL
      rw [← hperm_eq a, ← hperm_eq b] at hltR
      exact (hed_mono s.succ).lt_iff_lt.mp hltR
    have hperm_id : ∀ a : Fin (Bbot s).card, perm a = a := strictMono_fin_eq_id hperm_mono
    have := hperm_eq ⟨j, hj⟩
    rw [hperm_id] at this
    exact this.symm
  have hmatch_top : ∀ (s : Fin n) (j : ℕ) (hj : j < (Btop s).card),
      ed s.castSucc ⟨(Bbot s).card + (Ein s).card + j, by have := hAL_card s; omega⟩ =
        ed s.succ ⟨(Bbot s).card + (Eout s).card + j, by have := hAR_card s; omega⟩ := by
    intro s j hj
    let fL : Fin (Btop s).card → DirEdge :=
      fun a => ed s.castSucc
        ⟨(Bbot s).card + (Ein s).card + a.val, by have := hAL_card s; have := a.isLt; omega⟩
    let fR : Fin (Btop s).card → DirEdge :=
      fun a => ed s.succ
        ⟨(Bbot s).card + (Eout s).card + a.val, by have := hAR_card s; have := a.isLt; omega⟩
    have hL_in_R : ∀ a : Fin (Btop s).card, ∃ b : Fin (Btop s).card, fR b = fL a := by
      intro a
      have haT : fL a ∈ Btop s := (hprefix_L s _).2.2.mpr (by dsimp; omega)
      have haAR : fL a ∈ A s.succ := by rw [hA_right_part s]; exact Finset.mem_union_right _ haT
      obtain ⟨idx, hidx⟩ := hed_surj s.succ (fL a) haAR
      have hidx_ge : (Bbot s).card + (Eout s).card ≤ idx.val :=
        (hprefix_R s idx).2.2.mp (hidx.symm ▸ haT)
      have hidx_lt := idx.isLt
      have hAR := hAR_card s
      refine ⟨⟨idx.val - ((Bbot s).card + (Eout s).card), by omega⟩, ?_⟩
      have heq_idx : (⟨(Bbot s).card + (Eout s).card + (idx.val - ((Bbot s).card + (Eout s).card)),
          by omega⟩ : Fin (A s.succ).card) = idx := Fin.ext (by dsimp; omega)
      dsimp only [fR]; rw [heq_idx]; exact hidx
    let perm : Fin (Btop s).card → Fin (Btop s).card := fun a => (hL_in_R a).choose
    have hperm_eq : ∀ a, fR (perm a) = fL a := fun a => (hL_in_R a).choose_spec
    have hperm_mono : StrictMono perm := by
      intro a b hab
      have hltL : yVal (fL a) (m s.castSucc) < yVal (fL b) (m s.castSucc) :=
        hed_mono s.castSucc (show (Bbot s).card + (Ein s).card + a.val <
          (Bbot s).card + (Ein s).card + b.val by have : a.val < b.val := hab; omega)
      have hltR : yVal (fL a) (m s.succ) < yVal (fL b) (m s.succ) :=
        (hord_LR s _ _
          (Finset.mem_filter.mp ((hprefix_L s _).2.2.mpr (by dsimp; omega))).1
          (Finset.mem_filter.mp ((hprefix_L s _).2.2.mpr (by dsimp; omega))).1).mp hltL
      rw [← hperm_eq a, ← hperm_eq b] at hltR
      have hlt_idx := (hed_mono s.succ).lt_iff_lt.mp hltR
      show (perm a).val < (perm b).val
      have : (Bbot s).card + (Eout s).card + (perm a).val <
          (Bbot s).card + (Eout s).card + (perm b).val := hlt_idx
      omega
    have hperm_id : ∀ a : Fin (Btop s).card, perm a = a := strictMono_fin_eq_id hperm_mono
    have := hperm_eq ⟨j, hj⟩
    rw [hperm_id] at this
    exact this.symm
  let Cell := Σ s : Fin (n + 1), Fin ((A s).card + 1)
  let mkBotPortal : ∀ (s : Fin n), Fin ((Bbot s).card + 1) → Cell × Cell := fun s j =>
    (⟨s.castSucc, ⟨j.val, by have := hAL_card s; have := j.isLt; omega⟩⟩,
     ⟨s.succ, ⟨j.val, by have := hAR_card s; have := j.isLt; omega⟩⟩)
  let mkTopPortal : ∀ (s : Fin n), Fin ((Btop s).card + 1) → Cell × Cell := fun s j =>
    (⟨s.castSucc, ⟨(Bbot s).card + (Ein s).card + j.val,
        by have := hAL_card s; have := j.isLt; omega⟩⟩,
     ⟨s.succ, ⟨(Bbot s).card + (Eout s).card + j.val,
        by have := hAR_card s; have := j.isLt; omega⟩⟩)
  let Pbot : Finset (Cell × Cell) :=
    Finset.univ.biUnion (fun s : Fin n => Finset.univ.image (mkBotPortal s))
  let Ptop : Finset (Cell × Cell) :=
    Finset.univ.biUnion (fun s : Fin n => Finset.univ.image (mkTopPortal s))
  let P : Finset (Cell × Cell) := Pbot ∪ Ptop
  have hP_card : P.card ≤ 2 * n + ∑ s : Fin n, (B s).card := by
    have h1 : P.card ≤ Pbot.card + Ptop.card := Finset.card_union_le Pbot Ptop
    have h2 : Pbot.card ≤ ∑ s : Fin n, ((Bbot s).card + 1) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun s _ => ?_))
      exact (Finset.card_image_le).trans (by simp)
    have h3 : Ptop.card ≤ ∑ s : Fin n, ((Btop s).card + 1) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun s _ => ?_))
      exact (Finset.card_image_le).trans (by simp)
    have hsum : (∑ s : Fin n, ((Bbot s).card + 1)) + (∑ s : Fin n, ((Btop s).card + 1)) =
        2 * n + ∑ s : Fin n, (B s).card := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ s : Fin n, ((Bbot s).card + 1) + ((Btop s).card + 1) = (B s).card + 2 :=
        fun s => by have := hB_card s; omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega
    omega
  have hC_card : Fintype.card Cell = (n + 1) + ∑ s : Fin (n + 1), (A s).card := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
  have hAB_diff : ∑ s : Fin (n + 1), (A s).card = E.card + ∑ s : Fin n, (B s).card := by
    have hA_swap : ∑ s : Fin (n + 1), (A s).card =
        ∑ e ∈ E, (Finset.univ.filter (fun s : Fin (n + 1) => e ∈ A s)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext e; simp only [A, Finset.mem_filter]; tauto
    have hB_swap : ∑ s : Fin n, (B s).card =
        ∑ e ∈ E, (Finset.univ.filter (fun s : Fin n => e ∈ B s)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext e; simp only [B, Finset.mem_filter]; tauto
    rw [hA_swap, hB_swap]
    have hE_sum : E.card = ∑ _e ∈ E, 1 := by simp
    conv_rhs => rw [hE_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e heE => ?_)
    obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
    obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
    have hab : a.val < b.val := by
      have : (v a).1 < (v b).1 := by rw [ha, hb]; exact (hE e heE).2.2
      exact hv_mono.lt_iff_lt.mp this
    have hcA : (Finset.univ.filter (fun s : Fin (n + 1) => e ∈ A s)).card = b.val - a.val := by
      have hbij : (Finset.univ.filter (fun s : Fin (n + 1) => e ∈ A s)).card =
          (Finset.Ioc a.val b.val).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hs).2 with ⟨_, h1, h2⟩
          rw [Finset.mem_Ioc]
          constructor
          · by_contra hle; have := hm_lt s a (by omega); rw [ha] at this; linarith
          · by_contra hgt; have := hm_gt s b (by omega); rw [hb] at this; linarith
        · intro s1 _ s2 _ h; exact Fin.ext h
        · intro x hx
          rcases Finset.mem_Ioc.mp hx with ⟨h1, h2⟩
          have hxn : x < n + 1 := by have := b.isLt; omega
          refine ⟨⟨x, hxn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩⟩, rfl⟩
          · rw [← ha]; exact hm_gt ⟨x, hxn⟩ a h1
          · rw [← hb]; exact hm_lt ⟨x, hxn⟩ b h2
      rw [hbij, Nat.card_Ioc]
    have hcB : (Finset.univ.filter (fun s : Fin n => e ∈ B s)).card = b.val - a.val - 1 := by
      have hbij : (Finset.univ.filter (fun s : Fin n => e ∈ B s)).card =
          (Finset.Ioo a.val b.val).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hs).2 with ⟨_, h1, h2⟩
          rw [Finset.mem_Ioo, ← ha, ← hb] at *
          exact ⟨hv_mono.lt_iff_lt.mp h1, hv_mono.lt_iff_lt.mp h2⟩
        · intro s1 _ s2 _ h; exact Fin.ext h
        · intro x hx
          rcases Finset.mem_Ioo.mp hx with ⟨h1, h2⟩
          have hxn : x < n := by have := b.isLt; omega
          refine ⟨⟨x, hxn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩⟩, rfl⟩
          · rw [← ha]; exact hv_mono h1
          · rw [← hb]; exact hv_mono h2
      rw [hbij, Nat.card_Ioo]
    omega
  let R := Relation.EqvGen (fun c1 c2 : Cell => (c1, c2) ∈ P ∨ (c2, c1) ∈ P)
  have hrel_fwd : ∀ {c1 c2 : Cell}, (c1, c2) ∈ P → Quot.mk R c1 = Quot.mk R c2 :=
    fun h => Quot.sound (show R _ _ from Relation.EqvGen.rel _ _ (Or.inl h))
  have hrel_bwd : ∀ {c1 c2 : Cell}, (c1, c2) ∈ P → Quot.mk R c2 = Quot.mk R c1 :=
    fun h => Quot.sound (show R _ _ from Relation.EqvGen.rel _ _ (Or.inr h))
  have hcell_eq : ∀ {s1 s2 : Fin (n + 1)} (hs : s1 = s2)
      {i1 : Fin ((A s1).card + 1)} {i2 : Fin ((A s2).card + 1)},
      i1.val = i2.val → (⟨s1, i1⟩ : Cell) = ⟨s2, i2⟩ := by
    intro s1 s2 hs i1 i2 hi
    cases hs
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  have hed_eq : ∀ {s1 s2 : Fin (n + 1)} (hs : s1 = s2)
      {i1 : Fin (A s1).card} {i2 : Fin (A s2).card},
      i1.val = i2.val → ed s1 i1 = ed s2 i2 := by
    intro s1 s2 hs i1 i2 hi
    cases hs
    congr 1
    exact Fin.ext hi
  let Comps : Finset (Quot R) := Finset.univ.image (Quot.mk R)
  have hF_ge : E.card + 1 ≤ Comps.card + n := by
    have hc := components_ge_sub P
    change Fintype.card Cell ≤ Comps.card + P.card at hc
    rw [hC_card, hAB_diff] at hc
    omega
  let cOut : Cell := ⟨0, ⟨0, Nat.zero_lt_succ _⟩⟩
  let kOut : Quot R := Quot.mk R cOut
  have hbot_out : ∀ s : Fin (n + 1), Quot.mk R ⟨s, ⟨0, Nat.zero_lt_succ _⟩⟩ = kOut := by
    intro s
    induction s using Fin.induction with
    | zero => rfl
    | succ s ih =>
      have hp : mkBotPortal s ⟨0, Nat.zero_lt_succ _⟩ ∈ P :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, rfl⟩⟩)
      exact (hrel_bwd hp).trans ih
  have htop_out : ∀ s : Fin (n + 1),
      Quot.mk R ⟨s, ⟨(A s).card, Nat.lt_succ_self _⟩⟩ = kOut := by
    have hA0 : (A 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heE ⟨h1, _⟩
      obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
      have := hm_lt 0 a (Nat.zero_le _)
      rw [ha] at this; linarith
    intro s
    induction s using Fin.induction with
    | zero =>
      have : (⟨0, ⟨(A 0).card, Nat.lt_succ_self _⟩⟩ : Cell) = cOut :=
        hcell_eq rfl (by dsimp [cOut]; exact hA0)
      rw [this]
    | succ s ih =>
      have hp : mkTopPortal s ⟨(Btop s).card, Nat.lt_succ_self _⟩ ∈ P :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨(Btop s).card, Nat.lt_succ_self _⟩, Finset.mem_univ _, rfl⟩⟩)
      have h1 : (mkTopPortal s ⟨(Btop s).card, Nat.lt_succ_self _⟩).1 =
          ⟨s.castSucc, ⟨(A s.castSucc).card, Nat.lt_succ_self _⟩⟩ :=
        hcell_eq rfl (by dsimp [mkTopPortal]; have := hAL_card s; omega)
      have h2 : (mkTopPortal s ⟨(Btop s).card, Nat.lt_succ_self _⟩).2 =
          ⟨s.succ, ⟨(A s.succ).card, Nat.lt_succ_self _⟩⟩ :=
        hcell_eq rfl (by dsimp [mkTopPortal]; have := hAR_card s; omega)
      have hp' : (⟨s.castSucc, ⟨(A s.castSucc).card, Nat.lt_succ_self _⟩⟩,
          ⟨s.succ, ⟨(A s.succ).card, Nat.lt_succ_self _⟩⟩) ∈ P := by
        rw [← h1, ← h2]; exact hp
      exact (hrel_bwd hp').trans ih
  have hside_inv : ∀ (e : DirEdge) (s : Fin n) (iL : Fin (A s.castSucc).card)
      (iR : Fin (A s.succ).card), ed s.castSucc iL = e → ed s.succ iR = e →
      Quot.mk R ⟨s.castSucc, ⟨iL.val, by omega⟩⟩ = Quot.mk R ⟨s.succ, ⟨iR.val, by omega⟩⟩ ∧
      Quot.mk R ⟨s.castSucc, ⟨iL.val + 1, by omega⟩⟩ =
        Quot.mk R ⟨s.succ, ⟨iR.val + 1, by omega⟩⟩ := by
    intro e s iL iR hL hR
    have heB : e ∈ B s := by
      rw [hB_eq s]
      exact Finset.mem_inter.mpr ⟨hL ▸ hed_mem s.castSucc iL, hR ▸ hed_mem s.succ iR⟩
    rcases lt_or_gt_of_ne (hB_not_v s e heB) with hlt | hgt
    · have heBot : e ∈ Bbot s := Finset.mem_filter.mpr ⟨heB, hlt⟩
      have hiL_lt : iL.val < (Bbot s).card := (hprefix_L s iL).1.mp (hL.symm ▸ heBot)
      have hm_eq := hmatch_bot s iL.val hiL_lt
      have hiR_eq : iR.val = iL.val := by
        have := hed_inj s.succ (hR.trans (hL.symm.trans hm_eq))
        exact congrArg Fin.val this
      have hp0 : mkBotPortal s ⟨iL.val, by omega⟩ ∈ P :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨iL.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
      have hp1 : mkBotPortal s ⟨iL.val + 1, by omega⟩ ∈ P :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨iL.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
      constructor
      · have h2 : (mkBotPortal s ⟨iL.val, by omega⟩).2 = ⟨s.succ, ⟨iR.val, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext hiR_eq.symm))
        rw [← h2]; exact Quot.sound (Relation.EqvGen.rel _ _ (Or.inl hp0))
      · have h2 : (mkBotPortal s ⟨iL.val + 1, by omega⟩).2 =
            ⟨s.succ, ⟨iR.val + 1, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [mkBotPortal]; omega)))
        rw [← h2]; exact Quot.sound (Relation.EqvGen.rel _ _ (Or.inl hp1))
    · have heTop : e ∈ Btop s := Finset.mem_filter.mpr ⟨heB, hgt⟩
      have hiL_ge : (Bbot s).card + (Ein s).card ≤ iL.val :=
        (hprefix_L s iL).2.2.mp (hL.symm ▸ heTop)
      let j := iL.val - ((Bbot s).card + (Ein s).card)
      have hj_lt : j < (Btop s).card := by have := hAL_card s; have := iL.isLt; omega
      have hm_eq := hmatch_top s j hj_lt
      have hiL_eq : (⟨(Bbot s).card + (Ein s).card + j, by have := hAL_card s; omega⟩ :
          Fin (A s.castSucc).card) = iL := Fin.ext (by dsimp [j]; omega)
      rw [hiL_eq] at hm_eq
      have hiR_eq : iR.val = (Bbot s).card + (Eout s).card + j := by
        have := hed_inj s.succ (hR.trans (hL.symm.trans hm_eq))
        exact congrArg Fin.val this
      have hp0 : mkTopPortal s ⟨j, by omega⟩ ∈ P :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
      have hp1 : mkTopPortal s ⟨j + 1, by omega⟩ ∈ P :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨j + 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
      constructor
      · have h1 : (mkTopPortal s ⟨j, by omega⟩).1 = ⟨s.castSucc, ⟨iL.val, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [mkTopPortal, j]; omega)))
        have h2 : (mkTopPortal s ⟨j, by omega⟩).2 = ⟨s.succ, ⟨iR.val, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [mkTopPortal]; omega)))
        rw [← h1, ← h2]; exact Quot.sound (Relation.EqvGen.rel _ _ (Or.inl hp0))
      · have h1 : (mkTopPortal s ⟨j + 1, by omega⟩).1 = ⟨s.castSucc, ⟨iL.val + 1, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [mkTopPortal, j]; omega)))
        have h2 : (mkTopPortal s ⟨j + 1, by omega⟩).2 = ⟨s.succ, ⟨iR.val + 1, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [mkTopPortal]; omega)))
        rw [← h1, ← h2]; exact Quot.sound (Relation.EqvGen.rel _ _ (Or.inl hp1))
  have hside_all : ∀ (e : DirEdge) (s1 s2 : Fin (n + 1))
      (i1 : Fin (A s1).card) (i2 : Fin (A s2).card),
      ed s1 i1 = e → ed s2 i2 = e →
      Quot.mk R ⟨s1, ⟨i1.val, by omega⟩⟩ = Quot.mk R ⟨s2, ⟨i2.val, by omega⟩⟩ ∧
      Quot.mk R ⟨s1, ⟨i1.val + 1, by omega⟩⟩ = Quot.mk R ⟨s2, ⟨i2.val + 1, by omega⟩⟩ := by
    intro e s1 s2 i1 i2 h1 h2
    wlog hle : s1.val ≤ s2.val generalizing s1 s2 i1 i2
    · have := this s2 s1 i2 i1 h2 h1 (by omega)
      exact ⟨this.1.symm, this.2.symm⟩
    have hstep : ∀ d : ℕ, ∀ (s1 s2 : Fin (n + 1)) (i1 : Fin (A s1).card) (i2 : Fin (A s2).card),
        s2.val = s1.val + d → ed s1 i1 = e → ed s2 i2 = e →
        Quot.mk R ⟨s1, ⟨i1.val, by omega⟩⟩ = Quot.mk R ⟨s2, ⟨i2.val, by omega⟩⟩ ∧
        Quot.mk R ⟨s1, ⟨i1.val + 1, by omega⟩⟩ = Quot.mk R ⟨s2, ⟨i2.val + 1, by omega⟩⟩ := by
      intro d
      induction d with
      | zero =>
        intro s1 s2 i1 i2 hdiff h1 h2
        have hs : s1 = s2 := Fin.ext (by omega)
        subst hs
        have hi : i1 = i2 := hed_inj s1 (h1.trans h2.symm)
        subst hi
        exact ⟨rfl, rfl⟩
      | succ d ih =>
        intro s1 s2 i1 i2 hdiff h1 h2
        have hs1_lt : s1.val < n := by have := s2.isLt; omega
        let s' : Fin n := ⟨s1.val, hs1_lt⟩
        have hs1_eq : s'.castSucc = s1 := Fin.ext rfl
        have heA1 : e ∈ A s1 := h1 ▸ hed_mem s1 i1
        have heA2 : e ∈ A s2 := h2 ▸ hed_mem s2 i2
        have heE : e ∈ E := (Finset.mem_filter.mp heA1).1
        obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
        obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
        have ha_lt : a.val < s1.val := by
          by_contra hge; have := hm_lt s1 a (by omega)
          rw [ha] at this; linarith [(Finset.mem_filter.mp heA1).2.1]
        have hs2_le : s2.val ≤ b.val := by
          by_contra hgt; have := hm_gt s2 b (by omega)
          rw [hb] at this; linarith [(Finset.mem_filter.mp heA2).2.2]
        have heAs' : e ∈ A s'.succ := Finset.mem_filter.mpr ⟨heE,
          by rw [← ha]; exact hm_gt s'.succ a (by simp [s']; omega),
          by rw [← hb]; exact hm_lt s'.succ b (by simp [s']; omega)⟩
        obtain ⟨i', hi'⟩ := hed_surj s'.succ e heAs'
        have hcard_eq : (A s'.castSucc).card = (A s1).card :=
          congrArg (fun x => (A x).card) hs1_eq
        let i1' : Fin (A s'.castSucc).card := ⟨i1.val, by rw [hcard_eq]; exact i1.isLt⟩
        have hstep1 := hside_inv e s' i1' i' ((hed_eq hs1_eq rfl).trans h1) hi'
        have hc1a : (⟨s1, ⟨i1.val, by omega⟩⟩ : Cell) =
            ⟨s'.castSucc, ⟨i1'.val, by omega⟩⟩ := hcell_eq hs1_eq.symm rfl
        have hc1b : (⟨s1, ⟨i1.val + 1, by omega⟩⟩ : Cell) =
            ⟨s'.castSucc, ⟨i1'.val + 1, by omega⟩⟩ := hcell_eq hs1_eq.symm rfl
        have hstep1' :
            Quot.mk R ⟨s1, ⟨i1.val, by omega⟩⟩ = Quot.mk R ⟨s'.succ, ⟨i'.val, by omega⟩⟩ ∧
            Quot.mk R ⟨s1, ⟨i1.val + 1, by omega⟩⟩ =
              Quot.mk R ⟨s'.succ, ⟨i'.val + 1, by omega⟩⟩ :=
          ⟨by rw [hc1a]; exact hstep1.1, by rw [hc1b]; exact hstep1.2⟩
        have hrest := ih s'.succ s2 i' i2 (by simp [s']; omega) hi' h2
        exact ⟨hstep1'.1.trans hrest.1, hstep1'.2.trans hrest.2⟩
    exact hstep (s2.val - s1.val) s1 s2 i1 i2 (by omega) h1 h2
  have he_has_slab : ∀ e ∈ E, ∃ s : Fin (n + 1), e ∈ A s := by
    intro e heE
    obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
    obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
    have hab : a.val < b.val := hv_mono.lt_iff_lt.mp (by rw [ha, hb]; exact (hE e heE).2.2)
    refine ⟨a.succ, Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩⟩
    · rw [← ha]; exact hm_gt a.succ a (by simp)
    · rw [← hb]; exact hm_lt a.succ b (by simp; omega)
  let compOf : DirEdge × Bool → Quot R := fun eb =>
    if he : eb.1 ∈ E then
      let s := (he_has_slab eb.1 he).choose
      let hs := (he_has_slab eb.1 he).choose_spec
      let i := (hed_surj s eb.1 hs).choose
      if eb.2 then Quot.mk R ⟨s, ⟨i.val + 1, by omega⟩⟩ else Quot.mk R ⟨s, ⟨i.val, by omega⟩⟩
    else kOut
  have hcomp_top : ∀ (s : Fin (n + 1)) (i : Fin (A s).card),
      compOf (ed s i, true) = Quot.mk R ⟨s, ⟨i.val + 1, by omega⟩⟩ := by
    intro s i
    have heE : ed s i ∈ E := (Finset.mem_filter.mp (hed_mem s i)).1
    let s0 := (he_has_slab (ed s i) heE).choose
    let hs0 := (he_has_slab (ed s i) heE).choose_spec
    let i0 := (hed_surj s0 (ed s i) hs0).choose
    have hcomp_eq : compOf (ed s i, true) = Quot.mk R ⟨s0, ⟨i0.val + 1, by omega⟩⟩ := by
      dsimp only [compOf]
      split_ifs with h
      · rfl
      · exact False.elim (h rfl)
    rw [hcomp_eq]
    exact (hside_all (ed s i) s0 s i0 i (hed_surj s0 (ed s i) hs0).choose_spec rfl).2
  have hcomp_bot : ∀ (s : Fin (n + 1)) (i : Fin (A s).card),
      compOf (ed s i, false) = Quot.mk R ⟨s, ⟨i.val, by omega⟩⟩ := by
    intro s i
    have heE : ed s i ∈ E := (Finset.mem_filter.mp (hed_mem s i)).1
    let s0 := (he_has_slab (ed s i) heE).choose
    let hs0 := (he_has_slab (ed s i) heE).choose_spec
    let i0 := (hed_surj s0 (ed s i) hs0).choose
    have hcomp_eq : compOf (ed s i, false) = Quot.mk R ⟨s0, ⟨i0.val, by omega⟩⟩ := by
      dsimp only [compOf]
      split_ifs with h
      · exact False.elim h
      · rfl
    rw [hcomp_eq]
    exact (hside_all (ed s i) s0 s i0 i (hed_surj s0 (ed s i) hs0).choose_spec rfl).1
  let NonOut : Finset (Quot R) := Comps.erase kOut
  have hnonout_3 : ∀ K ∈ NonOut, 3 ≤ ((E ×ˢ (Finset.univ : Finset Bool)).filter
      (fun eb => compOf eb = K)).card := by
    intro K hK
    have hK_ne : K ≠ kOut := (Finset.mem_erase.mp hK).1
    have hK_mem : K ∈ Comps := (Finset.mem_erase.mp hK).2
    let cellsK : Finset Cell := Finset.univ.filter (fun c => Quot.mk R c = K)
    have hcellsK_ne : cellsK.Nonempty := by
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hK_mem
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    obtain ⟨cMin, hcMin_mem, hcMin_le⟩ :=
      Finset.exists_min_image cellsK (fun c => c.1.val) hcellsK_ne
    obtain ⟨cMax, hcMax_mem, hcMax_ge⟩ :=
      Finset.exists_max_image cellsK (fun c => c.1.val) hcellsK_ne
    have hK_min : Quot.mk R cMin = K := (Finset.mem_filter.mp hcMin_mem).2
    have hK_max : Quot.mk R cMax = K := (Finset.mem_filter.mp hcMax_mem).2
    have hcMin_pos : 0 < cMin.2.val ∧ cMin.2.val < (A cMin.1).card := by
      have h1 : cMin.2.val ≠ 0 := fun h0 => hK_ne (by
        rw [← hK_min]
        have : cMin = ⟨cMin.1, ⟨0, Nat.zero_lt_succ _⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext h0))
        rw [this]; exact hbot_out cMin.1)
      have h2 : cMin.2.val ≠ (A cMin.1).card := fun ht => hK_ne (by
        rw [← hK_min]
        have : cMin = ⟨cMin.1, ⟨(A cMin.1).card, Nat.lt_succ_self _⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext ht))
        rw [this]; exact htop_out cMin.1)
      have := cMin.2.isLt; omega
    have hcMax_pos : 0 < cMax.2.val ∧ cMax.2.val < (A cMax.1).card := by
      have h1 : cMax.2.val ≠ 0 := fun h0 => hK_ne (by
        rw [← hK_max]
        have : cMax = ⟨cMax.1, ⟨0, Nat.zero_lt_succ _⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext h0))
        rw [this]; exact hbot_out cMax.1)
      have h2 : cMax.2.val ≠ (A cMax.1).card := fun ht => hK_ne (by
        rw [← hK_max]
        have : cMax = ⟨cMax.1, ⟨(A cMax.1).card, Nat.lt_succ_self _⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext ht))
        rw [this]; exact htop_out cMax.1)
      have := cMax.2.isLt; omega
    have hcMin_spos : 0 < cMin.1.val := by
      by_contra h0
      have hs0 : cMin.1 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hA0 : (A 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heE ⟨h1, _⟩
        obtain ⟨a, ha⟩ := hv_surj e.1 (hE e heE).1
        have := hm_lt 0 a (Nat.zero_le _); rw [ha] at this; linarith
      have hcard0 : (A cMin.1).card = 0 := by rw [hs0]; exact hA0
      omega
    have hcMax_slt : cMax.1.val < n := by
      by_contra hge
      have hsn : cMax.1 = ⟨n, Nat.lt_succ_self _⟩ := Fin.ext (by
        have := cMax.1.isLt; dsimp only; omega)
      have hAn : (A ⟨n, Nat.lt_succ_self _⟩).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heE ⟨_, h2⟩
        obtain ⟨b, hb⟩ := hv_surj e.2 (hE e heE).2.1
        have := hm_gt ⟨n, Nat.lt_succ_self _⟩ b b.isLt; rw [hb] at this; linarith
      have hcardn : (A cMax.1).card = 0 := by rw [hsn]; exact hAn
      omega
    let sMin : Fin n := ⟨cMin.1.val - 1, by have := cMin.1.isLt; omega⟩
    have hsMin_eq : sMin.succ = cMin.1 := Fin.ext (by simp [sMin]; omega)
    let sMax : Fin n := ⟨cMax.1.val, hcMax_slt⟩
    have hsMax_eq : sMax.castSucc = cMax.1 := Fin.ext rfl
    have hmin_mid : (Bbot sMin).card < cMin.2.val ∧
        cMin.2.val < (Bbot sMin).card + (Eout sMin).card := by
      constructor
      · by_contra hle
        push Not at hle
        let p := mkBotPortal sMin ⟨cMin.2.val, by omega⟩
        have hp : p ∈ P := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨sMin, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨cMin.2.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
        have hp2 : p.2 = cMin := hcell_eq hsMin_eq rfl
        have hKp2 : Quot.mk R p.2 = K := by rw [hp2]; exact hK_min
        have hmem1 : p.1 ∈ cellsK := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hrel_fwd hp).trans hKp2⟩
        have hle1 := hcMin_le p.1 hmem1
        have : p.1.1.val = cMin.1.val - 1 := by simp [p, mkBotPortal, sMin]
        omega
      · by_contra hge
        push Not at hge
        let j := cMin.2.val - ((Bbot sMin).card + (Eout sMin).card)
        have hj_lt : j < (Btop sMin).card + 1 := by
          have hceq : (A sMin.succ).card = (A cMin.1).card :=
            congrArg (fun x => (A x).card) hsMin_eq
          have := hAR_card sMin; have := cMin.2.isLt; omega
        let p := mkTopPortal sMin ⟨j, hj_lt⟩
        have hp : p ∈ P := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨sMin, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩⟩)
        have hp2 : p.2 = cMin := hcell_eq hsMin_eq (by dsimp [p, mkTopPortal, j]; omega)
        have hKp2 : Quot.mk R p.2 = K := by rw [hp2]; exact hK_min
        have hmem1 : p.1 ∈ cellsK := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hrel_fwd hp).trans hKp2⟩
        have hle1 := hcMin_le p.1 hmem1
        have : p.1.1.val = cMin.1.val - 1 := by simp [p, mkTopPortal, sMin]
        omega
    have hmax_mid : (Bbot sMax).card < cMax.2.val ∧
        cMax.2.val < (Bbot sMax).card + (Ein sMax).card := by
      constructor
      · by_contra hle
        push Not at hle
        let p := mkBotPortal sMax ⟨cMax.2.val, by omega⟩
        have hp : p ∈ P := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨sMax, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨cMax.2.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
        have hp1 : p.1 = cMax := hcell_eq hsMax_eq rfl
        have hKp1 : Quot.mk R p.1 = K := by rw [hp1]; exact hK_max
        have hmem2 : p.2 ∈ cellsK := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hrel_bwd hp).trans hKp1⟩
        have hge2 := hcMax_ge p.2 hmem2
        have : p.2.1.val = cMax.1.val + 1 := by simp [p, mkBotPortal, sMax]
        omega
      · by_contra hge
        push Not at hge
        let j := cMax.2.val - ((Bbot sMax).card + (Ein sMax).card)
        have hj_lt : j < (Btop sMax).card + 1 := by
          have hceq : (A sMax.castSucc).card = (A cMax.1).card :=
            congrArg (fun x => (A x).card) hsMax_eq
          have := hAL_card sMax; have := cMax.2.isLt; omega
        let p := mkTopPortal sMax ⟨j, hj_lt⟩
        have hp : p ∈ P := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨sMax, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩⟩)
        have hp1 : p.1 = cMax := hcell_eq hsMax_eq (by dsimp [p, mkTopPortal, j]; omega)
        have hKp1 : Quot.mk R p.1 = K := by rw [hp1]; exact hK_max
        have hmem2 : p.2 ∈ cellsK := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hrel_bwd hp).trans hKp1⟩
        have hge2 := hcMax_ge p.2 hmem2
        have : p.2.1.val = cMax.1.val + 1 := by simp [p, mkTopPortal, sMax]
        omega
    let i1L : Fin (A cMin.1).card := ⟨cMin.2.val - 1, by omega⟩
    let i2L : Fin (A cMin.1).card := ⟨cMin.2.val, hcMin_pos.2⟩
    let i1R : Fin (A cMax.1).card := ⟨cMax.2.val - 1, by omega⟩
    let i2R : Fin (A cMax.1).card := ⟨cMax.2.val, hcMax_pos.2⟩
    let e1 := ed cMin.1 i1L
    let e2 := ed cMin.1 i2L
    let e3 := ed cMax.1 i1R
    let e4 := ed cMax.1 i2R
    have hcardMin : (A sMin.succ).card = (A cMin.1).card :=
      congrArg (fun x => (A x).card) hsMin_eq
    have hcardMax : (A sMax.castSucc).card = (A cMax.1).card :=
      congrArg (fun x => (A x).card) hsMax_eq
    have he1_out : e1.1 = v sMin := by
      let i1L' : Fin (A sMin.succ).card := ⟨i1L.val, by rw [hcardMin]; exact i1L.isLt⟩
      have hmem : ed sMin.succ i1L' ∈ Eout sMin :=
        (hprefix_R sMin i1L').2.1.mpr (by dsimp [i1L', i1L]; omega)
      have heq : ed sMin.succ i1L' = e1 := hed_eq hsMin_eq (i2 := i1L) rfl
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have he2_out : e2.1 = v sMin := by
      let i2L' : Fin (A sMin.succ).card := ⟨i2L.val, by rw [hcardMin]; exact i2L.isLt⟩
      have hmem : ed sMin.succ i2L' ∈ Eout sMin :=
        (hprefix_R sMin i2L').2.1.mpr (by dsimp [i2L', i2L]; omega)
      have heq : ed sMin.succ i2L' = e2 := hed_eq hsMin_eq (i2 := i2L) rfl
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have he3_in : e3.2 = v sMax := by
      let i1R' : Fin (A sMax.castSucc).card := ⟨i1R.val, by rw [hcardMax]; exact i1R.isLt⟩
      have hmem : ed sMax.castSucc i1R' ∈ Ein sMax :=
        (hprefix_L sMax i1R').2.1.mpr (by dsimp [i1R', i1R]; omega)
      have heq : ed sMax.castSucc i1R' = e3 := hed_eq hsMax_eq (i2 := i1R) rfl
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have he4_in : e4.2 = v sMax := by
      let i2R' : Fin (A sMax.castSucc).card := ⟨i2R.val, by rw [hcardMax]; exact i2R.isLt⟩
      have hmem : ed sMax.castSucc i2R' ∈ Ein sMax :=
        (hprefix_L sMax i2R').2.1.mpr (by dsimp [i2R', i2R]; omega)
      have heq : ed sMax.castSucc i2R' = e4 := hed_eq hsMax_eq (i2 := i2R) rfl
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have he12_ne : e1 ≠ e2 := fun heq => by
      have := hed_inj cMin.1 heq
      have := congrArg Fin.val this
      dsimp [i1L, i2L] at this; omega
    have hnot_both : ¬ (e1 = e3 ∧ e2 = e4) := by
      rintro ⟨h13, h24⟩
      apply he12_ne
      exact Prod.ext (he1_out.trans he2_out.symm) ((h13 ▸ he3_in).trans (h24 ▸ he4_in).symm)
    let FK := (E ×ˢ (Finset.univ : Finset Bool)).filter (fun eb => compOf eb = K)
    have hm1 : (e1, true) ∈ FK := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hed_mem cMin.1 i1L)).1, Finset.mem_univ _⟩,
       (hcomp_top cMin.1 i1L).trans (by
         have : (⟨cMin.1, ⟨i1L.val + 1, by omega⟩⟩ : Cell) = cMin :=
           Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [i1L]; omega)))
         rw [this]; exact hK_min)⟩
    have hm2 : (e2, false) ∈ FK := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hed_mem cMin.1 i2L)).1, Finset.mem_univ _⟩,
       (hcomp_bot cMin.1 i2L).trans (by
         have : (⟨cMin.1, ⟨i2L.val, by omega⟩⟩ : Cell) = cMin :=
           Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
         rw [this]; exact hK_min)⟩
    have hm3 : (e3, true) ∈ FK := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hed_mem cMax.1 i1R)).1, Finset.mem_univ _⟩,
       (hcomp_top cMax.1 i1R).trans (by
         have : (⟨cMax.1, ⟨i1R.val + 1, by omega⟩⟩ : Cell) = cMax :=
           Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [i1R]; omega)))
         rw [this]; exact hK_max)⟩
    have hm4 : (e4, false) ∈ FK := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hed_mem cMax.1 i2R)).1, Finset.mem_univ _⟩,
       (hcomp_bot cMax.1 i2R).trans (by
         have : (⟨cMax.1, ⟨i2R.val, by omega⟩⟩ : Cell) = cMax :=
           Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
         rw [this]; exact hK_max)⟩
    by_cases h13 : e1 = e3
    · have h24 : e2 ≠ e4 := fun h => hnot_both ⟨h13, h⟩
      have hsub : ({(e1, true), (e2, false), (e4, false)} : Finset (DirEdge × Bool)) ⊆ FK := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 :
          ({(e1, true), (e2, false), (e4, false)} : Finset (DirEdge × Bool)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h24]
        · simp
      exact hcard3 ▸ Finset.card_le_card hsub
    · have hsub : ({(e1, true), (e2, false), (e3, true)} : Finset (DirEdge × Bool)) ⊆ FK := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({(e1, true), (e2, false), (e3, true)} : Finset (DirEdge × Bool)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp
        · simp [h13]
      exact hcard3 ▸ Finset.card_le_card hsub
  have hsum_nonout : 3 * NonOut.card ≤ 2 * E.card := by
    have h1 : 3 * NonOut.card ≤ ∑ K ∈ NonOut,
        ((E ×ˢ (Finset.univ : Finset Bool)).filter (fun eb => compOf eb = K)).card := by
      have := Finset.sum_le_sum hnonout_3
      simpa [Finset.sum_const, mul_comm] using this
    have h2 : ∑ K ∈ NonOut,
        ((E ×ˢ (Finset.univ : Finset Bool)).filter (fun eb => compOf eb = K)).card ≤
        (E ×ˢ (Finset.univ : Finset Bool)).card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
      · intro K1 _ K2 _ hne
        exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
    have h3 : (E ×ˢ (Finset.univ : Finset Bool)).card = 2 * E.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    omega
  have hkOut_mem : kOut ∈ Comps := Finset.mem_image.mpr ⟨cOut, Finset.mem_univ _, rfl⟩
  have hNonOut_card : NonOut.card + 1 = Comps.card := Finset.card_erase_add_one hkOut_mem
  omega

end PlanarBound

section CrossingLemma

noncomputable def crossPairs (E : Finset DirEdge) : Finset (DirEdge × DirEdge) := by
  classical
  exact (E ×ˢ E).filter (fun ee => Crosses ee.1 ee.2 ∧ ee.1.1.1 < ee.2.1.1)

lemma linear_crossing_bound {V : Finset (ℝ × ℝ)} (hgp : GeneralPosition V)
    (hxdist : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p.1 ≠ q.1)
    {E : Finset DirEdge} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1) :
    E.card ≤ 3 * V.card + (crossPairs E).card := by
  classical
  induction hcr : (crossPairs E).card using Nat.strong_induction_on generalizing E with
  | ind c ih =>
    by_cases hc0 : c = 0
    · have hempty : crossPairs E = ∅ := Finset.card_eq_zero.mp (hcr.trans hc0)
      have hnc : ∀ e1 ∈ E, ∀ e2 ∈ E, ¬ Crosses e1 e2 := by
        intro e1 h1 e2 h2 hcr12
        have hne_x : e1.1.1 ≠ e2.1.1 :=
          hxdist e1.1 (hE e1 h1).1 e2.1 (hE e2 h2).1 hcr12.1
        rcases lt_or_gt_of_ne hne_x with hlt | hgt
        · have hmem : (e1, e2) ∈ crossPairs E := by
            unfold crossPairs
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hcr12, hlt⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
        · have hmem : (e2, e1) ∈ crossPairs E := by
            unfold crossPairs
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, crosses_symm hcr12, hgt⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      have := planar_edge_bound hgp hxdist hE hnc
      omega
    · have hne : (crossPairs E).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨⟨e1, e2⟩, hee⟩ := hne
      have he1E : e1 ∈ E := (Finset.mem_product.mp (Finset.mem_filter.mp hee).1).1
      let E' := E.erase e1
      have hsub : crossPairs E' ⊂ crossPairs E := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · unfold crossPairs at hp ⊢
          rcases Finset.mem_filter.mp hp with ⟨hprod, hcrp⟩
          rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_of_mem_erase hp1, Finset.mem_of_mem_erase hp2⟩, hcrp⟩
        · rw [← heq] at hee
          unfold crossPairs at hee
          exact (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hee).1).1).1 rfl
      have hlt_cr : (crossPairs E').card < c := hcr ▸ Finset.card_lt_card hsub
      have hih := ih (crossPairs E').card hlt_cr (fun e he => hE e (Finset.mem_of_mem_erase he)) rfl
      have her := Finset.card_erase_add_one he1E
      omega

lemma choose_mul_two (n m : ℕ) (h1 : 2 ≤ m) (h2 : m ≤ n) :
    Nat.choose n m * (m * (m - 1)) = Nat.choose (n - 2) (m - 2) * (n * (n - 1)) := by
  have hA := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
  have hB := Nat.add_one_mul_choose_eq (n - 2) (m - 2)
  have hn1 : n - 1 + 1 = n := by omega
  have hm1 : m - 1 + 1 = m := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  have hm2 : m - 2 + 1 = m - 1 := by omega
  rw [hn1, hm1] at hA
  rw [hn2, hm2] at hB
  calc Nat.choose n m * (m * (m - 1))
      = (Nat.choose n m * m) * (m - 1) := by ring
    _ = (n * Nat.choose (n - 1) (m - 1)) * (m - 1) := by rw [← hA]
    _ = n * (Nat.choose (n - 1) (m - 1) * (m - 1)) := by ring
    _ = n * ((n - 1) * Nat.choose (n - 2) (m - 2)) := by rw [← hB]
    _ = Nat.choose (n - 2) (m - 2) * (n * (n - 1)) := by ring

lemma crossing_div_c2 {n E_c cr m : ℕ} (hn9 : 9 ≤ n) (hm_ge4 : 4 ≤ m) (hm_le : m ≤ n)
    (hsum_lin : Nat.choose (n - 2) (m - 2) * E_c ≤
      Nat.choose n m * (3 * m) + Nat.choose (n - 4) (m - 4) * cr) :
    (E_c : ℝ) ≤ 3 * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) +
      (((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (cr : ℝ) := by
  have hch_id1 := choose_mul_two n m (by omega) hm_le
  have hch_id2 : Nat.choose (n - 2) (m - 2) * ((m - 2) * (m - 3)) =
      Nat.choose (n - 4) (m - 4) * ((n - 2) * (n - 3)) := by
    simpa [Nat.sub_sub] using choose_mul_two (n - 2) (m - 2) (by omega) (by omega)
  have hc2_pos : 0 < Nat.choose (n - 2) (m - 2) := Nat.choose_pos (by omega)
  have hlinR : (Nat.choose (n - 2) (m - 2) : ℝ) * (E_c : ℝ) ≤
      (Nat.choose n m : ℝ) * (3 * (m : ℝ)) +
        (Nat.choose (n - 4) (m - 4) : ℝ) * (cr : ℝ) := by
    exact_mod_cast hsum_lin
  have hr1 : (Nat.choose n m : ℝ) * (m : ℝ) =
      (Nat.choose (n - 2) (m - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) := by
    have hcast : (Nat.choose n m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) =
        (Nat.choose (n - 2) (m - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [← hm1, ← hn1]
      exact_mod_cast hch_id1
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    rw [eq_div_iff (ne_of_gt hm1_pos)]
    linarith
  have hr2 : (Nat.choose (n - 4) (m - 4) : ℝ) =
      (Nat.choose (n - 2) (m - 2) : ℝ) * (((m : ℝ) - 2) * ((m : ℝ) - 3)) /
        (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    have hcast : (Nat.choose (n - 2) (m - 2) : ℝ) * (((m : ℝ) - 2) * ((m : ℝ) - 3)) =
        (Nat.choose (n - 4) (m - 4) : ℝ) * (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
      have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
      have hm3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega)
      have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
      have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub (by omega)
      rw [← hm2, ← hm3, ← hn2, ← hn3]
      exact_mod_cast hch_id2
    have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    have hn23_pos : (0 : ℝ) < ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
      mul_pos (by linarith) (by linarith)
    rw [eq_div_iff (ne_of_gt hn23_pos)]
    linarith
  have hc2R : (0 : ℝ) < (Nat.choose (n - 2) (m - 2) : ℝ) := by exact_mod_cast hc2_pos
  have hrew : (Nat.choose n m : ℝ) * (3 * (m : ℝ)) =
      3 * ((Nat.choose n m : ℝ) * (m : ℝ)) := by ring
  rw [hrew, hr1, hr2] at hlinR
  have hfact : (Nat.choose (n - 2) (m - 2) : ℝ) * (E_c : ℝ) ≤
      (Nat.choose (n - 2) (m - 2) : ℝ) *
        (3 * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) +
          (((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (cr : ℝ)) := by
    have heq : (Nat.choose (n - 2) (m - 2) : ℝ) *
        (3 * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) +
          (((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (cr : ℝ)) =
        3 * ((Nat.choose (n - 2) (m - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1)) +
        (Nat.choose (n - 2) (m - 2) : ℝ) * (((m : ℝ) - 2) * ((m : ℝ) - 3)) /
          (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (cr : ℝ) := by ring
    linarith
  exact le_of_mul_le_mul_left hfact hc2R

lemma crossing_algebra {n E_c cr m k : ℕ} (hn9 : 9 ≤ n) (hE_pos : 0 < E_c)
    (hm_eq : m = k + 1) (hk_ge : 8 ≤ k) (hm_le : m ≤ n)
    (hk_low_nat : 4 * (n * (n - 1)) ≤ k * E_c)
    (hk_hi_nat : (k - 1) * E_c < 4 * (n * (n - 1)))
    (hsum_lin : Nat.choose (n - 2) (m - 2) * E_c ≤
      Nat.choose n m * (3 * m) + Nat.choose (n - 4) (m - 4) * cr) :
    (E_c : ℝ) ^ 3 ≤ 128 * (n : ℝ) ^ 2 * (cr : ℝ) := by
  have hm_ge4 : 4 ≤ m := by omega
  have hdiv_c2 := crossing_div_c2 hn9 hm_ge4 hm_le hsum_lin
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
  have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
  have hk_low : 4 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (k : ℝ) * (E_c : ℝ) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [← hn1]; exact_mod_cast hk_low_nat
  have hk_hi : ((k : ℝ) - 1) * (E_c : ℝ) < 4 * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [← hk1, ← hn1]; exact_mod_cast hk_hi_nat
  have hm1_eq : (m : ℝ) - 1 = (k : ℝ) := by rw [hm_eq]; push_cast; ring
  have hm2_eq : (m : ℝ) - 2 = (k : ℝ) - 1 := by rw [hm_eq]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hE_posR : (0 : ℝ) < (E_c : ℝ) := by exact_mod_cast hE_pos
  have hterm1 : 3 * ((n : ℝ) * ((n : ℝ) - 1)) / ((m : ℝ) - 1) ≤ 3 / 4 * (E_c : ℝ) := by
    rw [hm1_eq, div_le_iff₀ hk_pos]
    linarith
  have hquarter : (E_c : ℝ) / 4 ≤
      (((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (cr : ℝ) := by
    linarith
  have hnum_le : ((m : ℝ) - 2) * ((m : ℝ) - 3) ≤
      (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 := by
    have h1 : (m : ℝ) - 2 ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ) := by
      rw [hm2_eq, le_div_iff₀ hE_posR]; linarith
    have h2 : (m : ℝ) - 3 ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ) := by linarith
    rw [sq]
    exact mul_le_mul h1 h2 (by linarith) (le_trans (by linarith) h1)
  have hden_ge : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    have hdiff : ((n : ℝ) - 2) * ((n : ℝ) - 3) - (n : ℝ) * ((n : ℝ) - 1) / 2 =
        ((n : ℝ) - 9) * (n : ℝ) / 2 + 6 := by ring
    have hnn : 0 ≤ ((n : ℝ) - 9) * (n : ℝ) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
    mul_pos (by linarith) (by linarith)
  have hstep1 : (E_c : ℝ) / 4 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤
      (((m : ℝ) - 2) * ((m : ℝ) - 3)) * (cr : ℝ) := by
    have := mul_le_mul_of_nonneg_right hquarter (le_of_lt hden_pos)
    have hrhs : (((m : ℝ) - 2) * ((m : ℝ) - 3)) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) *
        (cr : ℝ) * (((n : ℝ) - 2) * ((n : ℝ) - 3)) =
        (((m : ℝ) - 2) * ((m : ℝ) - 3)) * (cr : ℝ) := by
      rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
    linarith
  have hcr_nn : (0 : ℝ) ≤ (cr : ℝ) := Nat.cast_nonneg _
  have hstep2 : (E_c : ℝ) / 4 * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
      (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (cr : ℝ) := by
    have hL : (E_c : ℝ) / 4 * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        (E_c : ℝ) / 4 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
      mul_le_mul_of_nonneg_left hden_ge (by linarith)
    have hR : (((m : ℝ) - 2) * ((m : ℝ) - 3)) * (cr : ℝ) ≤
        (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (cr : ℝ) :=
      mul_le_mul_of_nonneg_right hnum_le hcr_nn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hstep3 : (E_c : ℝ) ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) ≤
      128 * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 * (cr : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hstep2
      (show (0 : ℝ) ≤ 8 * (E_c : ℝ) ^ 2 by positivity)
    have hL : (E_c : ℝ) / 4 * ((n : ℝ) * ((n : ℝ) - 1) / 2) * (8 * (E_c : ℝ) ^ 2) =
        (E_c : ℝ) ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
    have hR : (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (cr : ℝ) *
        (8 * (E_c : ℝ) ^ 2) =
        128 * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 * (cr : ℝ) := by
      have hsq : (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (E_c : ℝ) ^ 2 =
          (4 * ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hE_posR))]
      calc (4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (cr : ℝ) * (8 * (E_c : ℝ) ^ 2)
          = ((4 * ((n : ℝ) * ((n : ℝ) - 1)) / (E_c : ℝ)) ^ 2 * (E_c : ℝ) ^ 2) * (8 * (cr : ℝ)) :=
              by ring
        _ = (4 * ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 * (8 * (cr : ℝ)) := by rw [hsq]
        _ = 128 * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 * (cr : ℝ) := by ring
    linarith
  have hstep4 : (E_c : ℝ) ^ 3 ≤ 128 * ((n : ℝ) * ((n : ℝ) - 1)) * (cr : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hn1_pos
    have hrhs : 128 * ((n : ℝ) * ((n : ℝ) - 1)) * (cr : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
        128 * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 * (cr : ℝ) := by ring
    linarith
  have hn_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
    have : (n : ℝ) ^ 2 - (n : ℝ) * ((n : ℝ) - 1) = (n : ℝ) := by ring
    linarith
  have hmul : 128 * ((n : ℝ) * ((n : ℝ) - 1)) * (cr : ℝ) ≤ 128 * (n : ℝ) ^ 2 * (cr : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by norm_num)) hcr_nn
  exact hstep4.trans hmul

lemma crossing_number_lemma {V : Finset (ℝ × ℝ)} (hgp : GeneralPosition V)
    (hxdist : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p.1 ≠ q.1)
    {E : Finset DirEdge} (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1)
    (hdense : 4 * V.card ≤ E.card) :
    (E.card : ℝ) ^ 3 ≤ 128 * (V.card : ℝ) ^ 2 * ((crossPairs E).card : ℝ) := by
  classical
  by_cases hE0 : E.card = 0
  · rw [hE0, Nat.cast_zero, zero_pow (by norm_num)]; positivity
  set n := V.card with hn_def
  set N2 := n * (n - 1) with hN2_def
  have hE_upper : 2 * E.card ≤ N2 := by
    let P2 := (V ×ˢ V).filter (fun pq => pq.1 ≠ pq.2)
    have hcardP2 : P2.card = N2 := by
      have hdiag : (V ×ˢ V).filter (fun pq => pq.1 = pq.2) = V.image (fun p => (p, p)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
      have hsum : ((V ×ˢ V).filter (fun pq => pq.1 = pq.2)).card + P2.card = (V ×ˢ V).card := by
        have hd : Disjoint ((V ×ˢ V).filter (fun pq => pq.1 = pq.2)) P2 :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hu : (V ×ˢ V).filter (fun pq => pq.1 = pq.2) ∪ P2 = V ×ˢ V := by
          ext pq; simp only [P2, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hcard_d : ((V ×ˢ V).filter (fun pq => pq.1 = pq.2)).card = n := by
        rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      rw [hcard_d, Finset.card_product, ← hn_def] at hsum
      rw [hN2_def]
      cases hn : n with
      | zero => rw [hn] at hsum; omega
      | succ k =>
        rw [hn] at hsum
        have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        simp only [Nat.add_sub_cancel]; omega
    have hdisj : Disjoint E (E.image Prod.swap) := Finset.disjoint_left.mpr (fun e h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
      have hlt1 := (hE e h1).2.2
      have hlt2 := (hE e' he').2.2
      subst heq; simp only [Prod.swap] at hlt1; linarith)
    have hsub : E ∪ E.image Prod.swap ⊆ P2 := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hE e h1).1, (hE e h1).2.1⟩,
          fun h => ne_of_lt (hE e h1).2.2 (by rw [h])⟩
      · rcases Finset.mem_image.mp h2 with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hE e' he').2.1, (hE e' he').1⟩,
          fun h => ne_of_lt (hE e' he').2.2 (by dsimp [Prod.swap] at h; rw [h])⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, hcardP2] at hle
    omega
  have hE_pos : 0 < E.card := Nat.pos_of_ne_zero hE0
  have hn9 : 9 ≤ n := by
    by_contra hlt
    have hn_le8 : n ≤ 8 := by omega
    have hprod_le : N2 ≤ n * 7 := by rw [hN2_def]; exact Nat.mul_le_mul_left n (by omega)
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hnz : n = 0 := by omega
      have hN0 : N2 = 0 := by rw [hN2_def, hnz]
      omega
    omega
  let k : ℕ := (4 * N2 + E.card - 1) / E.card
  let m : ℕ := k + 1
  have hk_ge : 8 ≤ k := by
    have h1 : 8 * E.card ≤ 4 * N2 + E.card - 1 := by omega
    exact (Nat.le_div_iff_mul_le hE_pos).mpr h1
  have hk_le : k ≤ n - 1 := by
    have h1 : 4 * N2 + E.card - 1 < n * E.card := by
      have hle4 : 4 * N2 ≤ (n - 1) * E.card := by
        calc 4 * N2 = (n - 1) * (4 * n) := by rw [hN2_def]; ring
          _ ≤ (n - 1) * E.card := Nat.mul_le_mul_left _ hdense
      have hmul : (n - 1) * E.card + E.card = n * E.card := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    have := Nat.div_lt_of_lt_mul (show 4 * N2 + E.card - 1 < E.card * n by
      rw [mul_comm E.card n]; exact h1)
    omega
  have hm_le : m ≤ n := by omega
  have hk_low_nat : 4 * N2 ≤ k * E.card := by
    have hdiv : E.card * k + (4 * N2 + E.card - 1) % E.card = 4 * N2 + E.card - 1 :=
      Nat.div_add_mod (4 * N2 + E.card - 1) E.card
    have hmod := Nat.mod_lt (4 * N2 + E.card - 1) hE_pos
    have : E.card * k = k * E.card := mul_comm _ _
    omega
  have hk_hi_nat : (k - 1) * E.card < 4 * N2 := by
    have hmul : k * E.card ≤ 4 * N2 + E.card - 1 := Nat.div_mul_le_self _ _
    have hadd : (k - 1) * E.card + E.card = k * E.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  let ES : Finset (ℝ × ℝ) → Finset DirEdge := fun S => E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  have hsum_lin : ∑ S ∈ V.powersetCard m, (ES S).card ≤
      ∑ S ∈ V.powersetCard m, (3 * m + (crossPairs (ES S)).card) := by
    refine Finset.sum_le_sum (fun S hS => ?_)
    rcases Finset.mem_powersetCard.mp hS with ⟨hSV, hScard⟩
    have hgpS : GeneralPosition S := fun p hp q hq r hr => hgp p (hSV hp) q (hSV hq) r (hSV hr)
    have hxS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 := fun p hp q hq => hxdist p (hSV hp) q (hSV hq)
    have hES : ∀ e ∈ ES S, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1.1 < e.2.1 := fun e he => by
      rcases Finset.mem_filter.mp he with ⟨heE, h1, h2⟩
      exact ⟨h1, h2, (hE e heE).2.2⟩
    simpa [hScard] using linear_crossing_bound hgpS hxS hES
  have hcnt_sub : ∀ (T : Finset (ℝ × ℝ)), T ⊆ V → T.card ≤ m →
      ((V.powersetCard m).filter (fun S => T ⊆ S)).card = Nat.choose (n - T.card) (m - T.card) := by
    intro T hTV hTm
    have hbij : ((V.powersetCard m).filter (fun S => T ⊆ S)).card =
        ((V \ T).powersetCard (m - T.card)).card := by
      refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hTS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hSV, hSc⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSV le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hTS, hSc]
      · intro S1 h1 S2 h2 heq
        have hT1 := (Finset.mem_filter.mp h1).2
        have hT2 := (Finset.mem_filter.mp h2).2
        rw [← Finset.sdiff_union_of_subset hT1, ← Finset.sdiff_union_of_subset hT2, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUVT, hUc⟩
        have hdisj : Disjoint U T := Finset.disjoint_of_subset_left hUVT Finset.sdiff_disjoint
        refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (hUVT.trans Finset.sdiff_subset) hTV, ?_⟩,
          Finset.subset_union_right⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hUc]; omega
        · exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTV]
  have hsum_E : ∑ S ∈ V.powersetCard m, (ES S).card = Nat.choose (n - 2) (m - 2) * E.card := by
    have h1 : ∑ S ∈ V.powersetCard m, (ES S).card =
        ∑ e ∈ E, ((V.powersetCard m).filter (fun S => e.1 ∈ S ∧ e.2 ∈ S)).card := by
      simp_rw [ES, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have hterm : ∀ e ∈ E, ((V.powersetCard m).filter (fun S => e.1 ∈ S ∧ e.2 ∈ S)).card =
        Nat.choose (n - 2) (m - 2) := by
      intro e he
      let T : Finset (ℝ × ℝ) := {e.1, e.2}
      have hne : e.1 ≠ e.2 := fun h => ne_of_lt (hE e he).2.2 (by rw [h])
      have hTc : T.card = 2 := by rw [Finset.card_pair hne]
      have hTV : T ⊆ V := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact (hE e he).1; exact (hE e he).2.1
      have hfilt : (V.powersetCard m).filter (fun S => e.1 ∈ S ∧ e.2 ∈ S) =
          (V.powersetCard m).filter (fun S => T ⊆ S) := by
        ext S; simp [T, Finset.insert_subset_iff]
      rw [hfilt, hcnt_sub T hTV (by omega), hTc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_cr : ∑ S ∈ V.powersetCard m, (crossPairs (ES S)).card =
      Nat.choose (n - 4) (m - 4) * (crossPairs E).card := by
    have hsub_cr : ∀ S ∈ V.powersetCard m,
        crossPairs (ES S) = (crossPairs E).filter
          (fun ee => ee.1.1 ∈ S ∧ ee.1.2 ∈ S ∧ ee.2.1 ∈ S ∧ ee.2.2 ∈ S) := by
      intro S _
      ext ⟨e1, e2⟩
      simp only [crossPairs, ES, Finset.mem_filter, Finset.mem_product]
      tauto
    have h1 : ∑ S ∈ V.powersetCard m, (crossPairs (ES S)).card =
        ∑ ee ∈ crossPairs E, ((V.powersetCard m).filter
          (fun S => ee.1.1 ∈ S ∧ ee.1.2 ∈ S ∧ ee.2.1 ∈ S ∧ ee.2.2 ∈ S)).card := by
      have hc : ∑ S ∈ V.powersetCard m, (crossPairs (ES S)).card =
          ∑ S ∈ V.powersetCard m, ((crossPairs E).filter
            (fun ee => ee.1.1 ∈ S ∧ ee.1.2 ∈ S ∧ ee.2.1 ∈ S ∧ ee.2.2 ∈ S)).card :=
        Finset.sum_congr rfl (fun S hS => by rw [hsub_cr S hS])
      rw [hc]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have hterm : ∀ ee ∈ crossPairs E, ((V.powersetCard m).filter
        (fun S => ee.1.1 ∈ S ∧ ee.1.2 ∈ S ∧ ee.2.1 ∈ S ∧ ee.2.2 ∈ S)).card =
        Nat.choose (n - 4) (m - 4) := by
      intro ee hee
      rcases Finset.mem_filter.mp hee with ⟨hprod, hcr, _⟩
      rcases Finset.mem_product.mp hprod with ⟨he1, he2⟩
      let T : Finset (ℝ × ℝ) := {ee.1.1, ee.1.2, ee.2.1, ee.2.2}
      have hne1 : ee.1.1 ≠ ee.1.2 := fun h => ne_of_lt (hE ee.1 he1).2.2 (by rw [h])
      have hne2 : ee.2.1 ≠ ee.2.2 := fun h => ne_of_lt (hE ee.2 he2).2.2 (by rw [h])
      have hTc : T.card = 4 := by
        dsimp only [T]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne2]
        · simp [hcr.2.2.1, hcr.2.2.2.1]
        · simp [hne1, hcr.1, hcr.2.1]
      have hTV : T ⊆ V := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (hE ee.1 he1).1
        · exact (hE ee.1 he1).2.1
        · exact (hE ee.2 he2).1
        · exact (hE ee.2 he2).2.1
      have hfilt : (V.powersetCard m).filter
          (fun S => ee.1.1 ∈ S ∧ ee.1.2 ∈ S ∧ ee.2.1 ∈ S ∧ ee.2.2 ∈ S) =
          (V.powersetCard m).filter (fun S => T ⊆ S) := by
        ext S; simp [T, Finset.insert_subset_iff, and_assoc]
      rw [hfilt, hcnt_sub T hTV (by omega), hTc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, hsum_E, hsum_cr, Finset.sum_const, Finset.card_powersetCard,
    smul_eq_mul] at hsum_lin
  exact crossing_algebra hn9 hE_pos rfl hk_ge hm_le hk_low_nat hk_hi_nat hsum_lin

end CrossingLemma

section DeyChains

def dualL (p : ℝ × ℝ) (x : ℝ) : ℝ := p.1 * x - p.2

def dualX (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

lemma dualL_eq_at_dualX {p q : ℝ × ℝ} (h : p.1 ≠ q.1) :
    dualL p (dualX p q) = dualL q (dualX p q) := by
  have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [dualL, dualX]
  field_simp [hd]
  ring

lemma dualL_sub_eq_cross {p q r : ℝ × ℝ} (h : p.1 < q.1) :
    (dualL r (dualX p q) - dualL p (dualX p q)) * (q.1 - p.1) = - cross p q r := by
  have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  simp only [dualL, dualX, cross]
  field_simp [hd]
  ring

noncomputable def halvingEdges (S : Finset (ℝ × ℝ)) : Finset DirEdge := by
  classical
  exact (S ×ˢ S).filter (fun pq => pq.1.1 < pq.2.1 ∧
    (S.filter (fun r => 0 < cross pq.1 pq.2 r)).card =
      (S.filter (fun r => cross pq.1 pq.2 r < 0)).card)

lemma halvingPairs_eq_two_mul_halvingEdges {S : Finset (ℝ × ℝ)}
    (hxdist : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1) :
    halvingPairs S = 2 * (halvingEdges S).card := by
  classical
  unfold halvingPairs halvingEdges
  let A := (S ×ˢ S).filter (fun pq => pq.1.1 < pq.2.1 ∧
    (S.filter (fun r => 0 < cross pq.1 pq.2 r)).card =
      (S.filter (fun r => cross pq.1 pq.2 r < 0)).card)
  let B := A.image Prod.swap
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr (fun pq h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨pq', hpq', rfl⟩
    have hlt1 := (Finset.mem_filter.mp h1).2.1
    have hlt2 := (Finset.mem_filter.mp hpq').2.1
    dsimp [Prod.swap] at hlt1; linarith)
  have hunion : A ∪ B = (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2 ∧
      (S.filter (fun r => 0 < cross pq.1 pq.2 r)).card =
        (S.filter (fun r => cross pq.1 pq.2 r < 0)).card) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Prod.swap]
    have hcr_swap : ∀ r, cross q p r = - cross p q r := fun r => by simp [cross]; ring
    have hfilt_swap : (S.filter (fun r => 0 < cross q p r)) = S.filter (fun r => cross p q r < 0) ∧
        (S.filter (fun r => cross q p r < 0)) = S.filter (fun r => 0 < cross p q r) := by
      constructor
      · ext r; simp only [Finset.mem_filter, hcr_swap]
        constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
      · ext r; simp only [Finset.mem_filter, hcr_swap]
        constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
    constructor
    · rintro (⟨⟨hp, hq⟩, hlt, hc⟩ | ⟨⟨p', q'⟩, ⟨⟨hp', hq'⟩, hlt, hc⟩, heq⟩)
      · exact ⟨⟨hp, hq⟩, fun h => ne_of_lt hlt (by rw [h]), hc⟩
      · have h1 : q' = p := congrArg Prod.fst heq
        have h2 : p' = q := congrArg Prod.snd heq
        subst h1; subst h2
        refine ⟨⟨hq', hp'⟩, fun h => ne_of_lt hlt (by rw [h]), ?_⟩
        dsimp only at hc
        rw [hfilt_swap.1, hfilt_swap.2] at hc
        exact hc.symm
    · rintro ⟨⟨hp, hq⟩, hne, hc⟩
      rcases lt_or_gt_of_ne (hxdist p hp q hq hne) with hlt | hgt
      · exact Or.inl ⟨⟨hp, hq⟩, hlt, hc⟩
      · refine Or.inr ⟨(q, p), ⟨⟨hq, hp⟩, hgt, ?_⟩, rfl⟩
        rw [hfilt_swap.1, hfilt_swap.2]; exact hc.symm
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective]
  change A.card + A.card = 2 * A.card
  omega

lemma halvingPairs_odd_eq_zero {S : Finset (ℝ × ℝ)} (hgp : GeneralPosition S)
    (hodd : Odd S.card) : halvingPairs S = 0 := by
  classical
  unfold halvingPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p, q⟩ hpq ⟨hne, hce⟩
  rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
  let S' := (S.erase p).erase q
  have hS'_card : S'.card + 2 = S.card := by
    have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
    have h1 : S'.card + 1 = (S.erase p).card := Finset.card_erase_add_one hq'
    have h2 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hp
    omega
  have hpos_eq : S.filter (fun r => 0 < cross p q r) = S'.filter (fun r => 0 < cross p q r) := by
    ext r; simp only [S', Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hcr⟩
      refine ⟨⟨fun h => ?_, fun h => ?_, hr⟩, hcr⟩
      · rw [h] at hcr; simp [cross] at hcr; linarith
      · rw [h] at hcr; simp [cross] at hcr
    · rintro ⟨⟨_, _, hr⟩, hcr⟩; exact ⟨hr, hcr⟩
  have hneg_eq : S.filter (fun r => cross p q r < 0) = S'.filter (fun r => cross p q r < 0) := by
    ext r; simp only [S', Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hcr⟩
      refine ⟨⟨fun h => ?_, fun h => ?_, hr⟩, hcr⟩
      · rw [h] at hcr; simp [cross] at hcr; linarith
      · rw [h] at hcr; simp [cross] at hcr
    · rintro ⟨⟨_, _, hr⟩, hcr⟩; exact ⟨hr, hcr⟩
  have hdisj : Disjoint (S'.filter (fun r => 0 < cross p q r))
      (S'.filter (fun r => cross p q r < 0)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
  have hunion :
      S'.filter (fun r => 0 < cross p q r) ∪ S'.filter (fun r => cross p q r < 0) = S' := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr
      have hr1 := (Finset.mem_erase.mp hr).1
      have hr2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hrS := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
      rcases lt_or_gt_of_ne (hgp p hp q hq r hrS hne (Ne.symm hr2) (Ne.symm hr1)) with hlt | hgt
      · exact Or.inr ⟨hr, hlt⟩
      · exact Or.inl ⟨hr, hgt⟩
  have hsum : (S'.filter (fun r => 0 < cross p q r)).card +
      (S'.filter (fun r => cross p q r < 0)).card = S'.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change (S.filter (fun r => 0 < cross p q r)).card =
    (S.filter (fun r => cross p q r < 0)).card at hce
  rw [hpos_eq, hneg_eq] at hce
  rcases hodd with ⟨m, hm⟩
  omega

lemma cross_inter_params {e1 e2 : DirEdge} (hcr : Crosses e1 e2) :
    ∃ (z : ℝ × ℝ) (lam mu : ℝ), 0 < lam ∧ lam < 1 ∧ 0 < mu ∧ mu < 1 ∧
      z = ((1 - lam) * e1.1.1 + lam * e1.2.1, (1 - lam) * e1.1.2 + lam * e1.2.2) ∧
      z = ((1 - mu) * e2.1.1 + mu * e2.2.1, (1 - mu) * e2.1.2 + mu * e2.2.2) := by
  let a1 := cross e1.1 e1.2 e2.1
  let a2 := cross e1.1 e1.2 e2.2
  let b1 := cross e2.1 e2.2 e1.1
  let b2 := cross e2.1 e2.2 e1.2
  have hc1 : a1 * a2 < 0 := hcr.2.2.2.2.1
  have hc2 : b1 * b2 < 0 := hcr.2.2.2.2.2
  have ha1_ne : a1 ≠ 0 := fun h => by rw [h, zero_mul] at hc1; linarith
  have hb1_ne : b1 ≠ 0 := fun h => by rw [h, zero_mul] at hc2; linarith
  have ha_ne : a1 - a2 ≠ 0 := by
    intro h0
    have : a1 = a2 := sub_eq_zero.mp h0
    have : a1 * a2 = a1 ^ 2 := by rw [this, sq]
    nlinarith [sq_nonneg a1]
  have hb_ne : b1 - b2 ≠ 0 := by
    intro h0
    have : b1 = b2 := sub_eq_zero.mp h0
    have : b1 * b2 = b1 ^ 2 := by rw [this, sq]
    nlinarith [sq_nonneg b1]
  let mu := a1 / (a1 - a2)
  let lam := b1 / (b1 - b2)
  have hmu0 : 0 < mu := by
    dsimp only [mu]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne ha1_ne with h | h
    · right; exact ⟨h, by nlinarith⟩
    · left; exact ⟨h, by nlinarith⟩
  have hmu1 : mu < 1 := by
    dsimp only [mu]
    rcases lt_or_gt_of_ne ha1_ne with h | h
    · rw [← neg_div_neg_eq]; exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
  have hlam0 : 0 < lam := by
    dsimp only [lam]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hb1_ne with h | h
    · right; exact ⟨h, by nlinarith⟩
    · left; exact ⟨h, by nlinarith⟩
  have hlam1 : lam < 1 := by
    dsimp only [lam]
    rcases lt_or_gt_of_ne hb1_ne with h | h
    · rw [← neg_div_neg_eq]; exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
  have heq_x : (1 - lam) * e1.1.1 + lam * e1.2.1 = (1 - mu) * e2.1.1 + mu * e2.2.1 := by
    dsimp only [lam, mu]
    field_simp [ha_ne, hb_ne]
    simp only [a1, a2, b1, b2, cross]; ring
  have heq_y : (1 - lam) * e1.1.2 + lam * e1.2.2 = (1 - mu) * e2.1.2 + mu * e2.2.2 := by
    dsimp only [lam, mu]
    field_simp [ha_ne, hb_ne]
    simp only [a1, a2, b1, b2, cross]; ring
  exact ⟨((1 - lam) * e1.1.1 + lam * e1.2.1, (1 - lam) * e1.1.2 + lam * e1.2.2),
    lam, mu, hlam0, hlam1, hmu0, hmu1, rfl, Prod.ext heq_x heq_y⟩

lemma card_botK_eq {S : Finset (ℝ × ℝ)} {k : ℕ} (hcard : S.card = 2 * k) (x : ℝ)
    (hinj : Set.InjOn (fun p => dualL p x) S) :
    (S.filter (fun p => (S.filter (fun q => dualL q x < dualL p x)).card < k)).card = k := by
  classical
  have hcard_img : (S.image (fun p => dualL p x)).card = 2 * k := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let emb : Fin (2 * k) ↪o ℝ := (S.image (fun p => dualL p x)).orderEmbOfFin hcard_img
  have hex : ∀ p ∈ S, ∃ i : Fin (2 * k), emb i = dualL p x := fun p hp =>
    Set.mem_range.mp
      (by rw [Finset.range_orderEmbOfFin _ hcard_img]; exact Finset.mem_image_of_mem _ hp)
  have hrank : ∀ p (hp : p ∈ S) (i : Fin (2 * k)), emb i = dualL p x →
      (S.filter (fun q => dualL q x < dualL p x)).card = i.val := by
    intro p hp i hi
    have hb : (S.filter (fun q => dualL q x < dualL p x)).card = (Finset.range i.val).card := by
      refine Finset.card_bij
        (fun q hq => (hex q (Finset.mem_filter.mp hq).1).choose.val) ?_ ?_ ?_
      · intro q hq
        have hqS := (Finset.mem_filter.mp hq).1
        have hqlt := (Finset.mem_filter.mp hq).2
        have hj := (hex q hqS).choose_spec
        rw [← hi, ← hj] at hqlt
        exact Finset.mem_range.mpr (emb.lt_iff_lt.mp hqlt)
      · intro q1 h1 q2 h2 heq
        have hj1 := (hex q1 (Finset.mem_filter.mp h1).1).choose_spec
        have hj2 := (hex q2 (Finset.mem_filter.mp h2).1).choose_spec
        exact hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
          (hj1.symm.trans ((congrArg emb (Fin.ext heq)).trans hj2))
      · intro a ha
        have halt := Finset.mem_range.mp ha
        let j : Fin (2 * k) := ⟨a, lt_trans halt i.isLt⟩
        obtain ⟨q, hqS, hqeq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hcard_img j)
        refine ⟨q, Finset.mem_filter.mpr ⟨hqS, by rw [hqeq, ← hi]; exact emb.strictMono halt⟩, ?_⟩
        have hch := (hex q hqS).choose_spec
        exact congrArg Fin.val (emb.injective (hch.trans hqeq))
    rw [hb, Finset.card_range]
  have hbij : (S.filter (fun p => (S.filter (fun q => dualL q x < dualL p x)).card < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij
      (fun p hp => (hex p (Finset.mem_filter.mp hp).1).choose.val) ?_ ?_ ?_
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hlt := (Finset.mem_filter.mp hp).2
      have hr := hrank p hpS _ (hex p hpS).choose_spec
      exact Finset.mem_range.mpr (by omega)
    · intro p1 h1 p2 h2 heq
      have hi1 := (hex p1 (Finset.mem_filter.mp h1).1).choose_spec
      have hi2 := (hex p2 (Finset.mem_filter.mp h2).1).choose_spec
      exact hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        (hi1.symm.trans ((congrArg emb (Fin.ext heq)).trans hi2))
    · intro a ha
      have halt := Finset.mem_range.mp ha
      let i : Fin (2 * k) := ⟨a, by omega⟩
      obtain ⟨p, hpS, hpeq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hcard_img i)
      have hr := hrank p hpS i hpeq.symm
      refine ⟨p, Finset.mem_filter.mpr ⟨hpS, by rw [hr]; exact halt⟩, ?_⟩
      have hch := (hex p hpS).choose_spec
      exact congrArg Fin.val (emb.injective (hch.trans hpeq))
  rw [hbij, Finset.card_range]

def stepChain {M k : ℕ} (ep : Fin M → DirEdge) (H : Finset DirEdge)
    (init : Fin k → ℝ × ℝ) : ℕ → Fin k → ℝ × ℝ
  | 0 => init
  | r + 1 => fun c =>
    let prev := stepChain ep H init r c
    if hr : r < M then
      if ep ⟨r, hr⟩ ∈ H ∧ prev = (ep ⟨r, hr⟩).2 then (ep ⟨r, hr⟩).1 else prev
    else prev

lemma dualL_eq_of_bracket {z z' : ℝ × ℝ} {a b a' b' x : ℝ}
    (hax : a < x) (hxb : x < b) (ha'x : a' < x) (hxb' : x < b')
    (h1 : dualL z a ≤ dualL z' a) (h2 : dualL z b ≤ dualL z' b)
    (h1' : dualL z' a' ≤ dualL z a') (h2' : dualL z' b' ≤ dualL z b') :
    z = z' := by
  let Δ : ℝ → ℝ := fun t => dualL z t - dualL z' t
  have hlin : ∀ u v t : ℝ, u < t → t < v →
      (v - u) * Δ t = (v - t) * Δ u + (t - u) * Δ v := fun u v t _ _ => by
    simp only [Δ, dualL]; ring
  have hΔa : Δ a ≤ 0 := by dsimp [Δ]; linarith
  have hΔb : Δ b ≤ 0 := by dsimp [Δ]; linarith
  have hΔa' : 0 ≤ Δ a' := by dsimp [Δ]; linarith
  have hΔb' : 0 ≤ Δ b' := by dsimp [Δ]; linarith
  have hle0 : (b - a) * Δ x ≤ 0 := by
    rw [hlin a b x hax hxb]
    have c1 : (b - x) * Δ a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔa
    have c2 : (x - a) * Δ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔb
    linarith
  have hge0 : 0 ≤ (b' - a') * Δ x := by
    rw [hlin a' b' x ha'x hxb']
    have c1 : 0 ≤ (b' - x) * Δ a' := mul_nonneg (by linarith) hΔa'
    have c2 : 0 ≤ (x - a') * Δ b' := mul_nonneg (by linarith) hΔb'
    linarith
  have hΔx0 : Δ x = 0 := by
    have hle : Δ x ≤ 0 := nonpos_of_mul_nonpos_right hle0 (by linarith)
    have hge : 0 ≤ Δ x := nonneg_of_mul_nonneg_right hge0 (by linarith)
    exact le_antisymm hle hge
  have hsum0 : (b - x) * Δ a + (x - a) * Δ b = 0 := by
    rw [← hlin a b x hax hxb, hΔx0, mul_zero]
  have hc1 : (b - x) * Δ a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔa
  have hc2 : (x - a) * Δ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hΔb
  have hΔa0 : Δ a = 0 :=
    (mul_eq_zero.mp (show (b - x) * Δ a = 0 by linarith)).resolve_left (by linarith)
  have hΔb0 : Δ b = 0 :=
    (mul_eq_zero.mp (show (x - a) * Δ b = 0 by linarith)).resolve_left (by linarith)
  have he1 : (z.1 - z'.1) * a - (z.2 - z'.2) = 0 := by simp only [Δ, dualL] at hΔa0; linarith
  have he2 : (z.1 - z'.1) * b - (z.2 - z'.2) = 0 := by simp only [Δ, dualL] at hΔb0; linarith
  have hmul0 : (z.1 - z'.1) * (b - a) = 0 := by linarith
  have hx0 : z.1 - z'.1 = 0 := (mul_eq_zero.mp hmul0).resolve_right (by linarith)
  have hy0 : z.2 - z'.2 = 0 := by rw [hx0, zero_mul, zero_sub, neg_eq_zero] at he1; exact he1
  exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)

lemma cross_vertex_card_le {M k : ℕ} {S : Finset (ℝ × ℝ)} {tEmb : Fin M ↪o ℝ}
    {ep : Fin M → DirEdge} {ch : Fin (M + 1) → Fin k → ℝ × ℝ} {fChain : Fin k → ℝ → ℝ}
    (hM_pos : 1 ≤ M) (hch_inj : ∀ r, Function.Injective (ch r))
    (hcross_vertex : ∀ ee ∈ crossPairs (halvingEdges S),
      ∃ (m1 m2 mstar : Fin M) (c1 c2 : Fin k) (z : ℝ × ℝ),
        ({ep m1, ep m2} : Finset DirEdge) = {ee.1, ee.2} ∧
        m1.val < mstar.val ∧ mstar.val < m2.val ∧ c1 ≠ c2 ∧
        fChain c1 (tEmb m1) = dualL z (tEmb m1) ∧ (∀ x ≠ tEmb m1, fChain c1 x < dualL z x) ∧
        fChain c2 (tEmb m2) = dualL z (tEmb m2) ∧ (∀ x ≠ tEmb m2, fChain c2 x < dualL z x) ∧
        ({ch mstar.castSucc c1, ch mstar.castSucc c2} : Finset (ℝ × ℝ)) =
          {(ep mstar).1, (ep mstar).2}) :
    (crossPairs (halvingEdges S)).card ≤ M := by
  classical
  have hmap_ex : ∀ ee ∈ crossPairs (halvingEdges S), ∃ mstar : Fin M,
      ∃ (m1 m2 : Fin M) (c1 c2 : Fin k) (z : ℝ × ℝ),
        ({ep m1, ep m2} : Finset DirEdge) = {ee.1, ee.2} ∧
        m1.val < mstar.val ∧ mstar.val < m2.val ∧ c1 ≠ c2 ∧
        fChain c1 (tEmb m1) = dualL z (tEmb m1) ∧ (∀ x ≠ tEmb m1, fChain c1 x < dualL z x) ∧
        fChain c2 (tEmb m2) = dualL z (tEmb m2) ∧ (∀ x ≠ tEmb m2, fChain c2 x < dualL z x) ∧
        ({ch mstar.castSucc c1, ch mstar.castSucc c2} : Finset (ℝ × ℝ)) =
          {(ep mstar).1, (ep mstar).2} := by
    intro ee hee
    obtain ⟨m1, m2, mstar, c1, c2, z, hrest⟩ := hcross_vertex ee hee
    exact ⟨mstar, m1, m2, c1, c2, z, hrest⟩
  let φ : DirEdge × DirEdge → Fin M := fun ee =>
    if h : ee ∈ crossPairs (halvingEdges S) then (hmap_ex ee h).choose else ⟨0, hM_pos⟩
  have hle : (crossPairs (halvingEdges S)).card ≤ (Finset.univ : Finset (Fin M)).card := by
    refine Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) ?_
    intro ee1 h1 ee2 h2 hφ
    have h1' : ee1 ∈ crossPairs (halvingEdges S) := h1
    have h2' : ee2 ∈ crossPairs (halvingEdges S) := h2
    have hφ1 : φ ee1 = (hmap_ex ee1 h1').choose := by simp only [φ, h1', dite_true]
    have hφ2 : φ ee2 = (hmap_ex ee2 h2').choose := by simp only [φ, h2', dite_true]
    set mstar := (hmap_ex ee1 h1').choose
    have hmstar_eq : (hmap_ex ee2 h2').choose = mstar := hφ2.symm.trans (hφ.symm.trans hφ1)
    obtain ⟨m1, m2, c1, c2, z, hpair1, hlt1a, hlt1b, hc12, h1eq, h1lt, h2eq, h2lt, hset1⟩ :=
      (hmap_ex ee1 h1').choose_spec
    obtain ⟨m1', m2', c1', c2', z', hpair2, hlt2a, hlt2b, hc12', h1'eq, h1'lt, h2'eq, h2'lt,
      hset2⟩ := (hmap_ex ee2 h2').choose_spec
    rw [hmstar_eq] at hlt2a hlt2b hset2
    have hch_pair_eq : ({c1', c2'} : Finset (Fin k)) = {c1, c2} := by
      have h12 : ({ch mstar.castSucc c1', ch mstar.castSucc c2'} : Finset (ℝ × ℝ)) =
          {ch mstar.castSucc c1, ch mstar.castSucc c2} := hset2.trans hset1.symm
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        have hmem : ch mstar.castSucc c ∈
            ({ch mstar.castSucc c1, ch mstar.castSucc c2} : Finset (ℝ × ℝ)) := by
          rw [← h12]
          rcases hc with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Or.inl (hch_inj mstar.castSucc h)
        · exact Or.inr (hch_inj mstar.castSucc (Finset.mem_singleton.mp h))
      · intro hc
        have hmem : ch mstar.castSucc c ∈
            ({ch mstar.castSucc c1', ch mstar.castSucc c2'} : Finset (ℝ × ℝ)) := by
          rw [h12]
          rcases hc with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Or.inl (hch_inj mstar.castSucc h)
        · exact Or.inr (hch_inj mstar.castSucc (Finset.mem_singleton.mp h))
    have hf_le_z' : ∀ c ∈ ({c1, c2} : Finset (Fin k)), ∀ x : ℝ, fChain c x ≤ dualL z' x := by
      intro c hc x
      rw [← hch_pair_eq] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · by_cases hx : x = tEmb m1'
        · rw [hx, h1'eq]
        · exact le_of_lt (h1'lt x hx)
      · rw [Finset.mem_singleton.mp hc']
        by_cases hx : x = tEmb m2'
        · rw [hx, h2'eq]
        · exact le_of_lt (h2'lt x hx)
    have hf_le_z : ∀ c ∈ ({c1', c2'} : Finset (Fin k)), ∀ x : ℝ, fChain c x ≤ dualL z x := by
      intro c hc x
      rw [hch_pair_eq] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · by_cases hx : x = tEmb m1
        · rw [hx, h1eq]
        · exact le_of_lt (h1lt x hx)
      · rw [Finset.mem_singleton.mp hc']
        by_cases hx : x = tEmb m2
        · rw [hx, h2eq]
        · exact le_of_lt (h2lt x hx)
    have hz_eq : z = z' := dualL_eq_of_bracket
      (tEmb.strictMono hlt1a) (tEmb.strictMono hlt1b)
      (tEmb.strictMono hlt2a) (tEmb.strictMono hlt2b)
      (h1eq ▸ hf_le_z' c1 (Finset.mem_insert_self _ _) (tEmb m1))
      (h2eq ▸ hf_le_z' c2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (tEmb m2))
      (h1'eq ▸ hf_le_z c1' (Finset.mem_insert_self _ _) (tEmb m1'))
      (h2'eq ▸ hf_le_z c2' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (tEmb m2'))
    subst hz_eq
    have huniq_t : ∀ (c : Fin k) (ma mb : Fin M),
        fChain c (tEmb ma) = dualL z (tEmb ma) → (∀ x ≠ tEmb ma, fChain c x < dualL z x) →
        fChain c (tEmb mb) = dualL z (tEmb mb) → ma = mb := by
      intro c ma mb _ hlt heqb
      by_contra hne
      have := hlt (tEmb mb) (fun h => hne (tEmb.injective h.symm))
      linarith
    have hm_pair_eq : ({m1, m2} : Finset (Fin M)) = {m1', m2'} := by
      have hc1_mem : c1 ∈ ({c1', c2'} : Finset (Fin k)) := by
        rw [hch_pair_eq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hc1_mem with hc1_eq | hc1_mem'
      · have hc2_eq : c2 = c2' := by
          have h2m : c2 ∈ ({c1', c2'} : Finset (Fin k)) := by
            rw [hch_pair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp h2m with h | h
          · exact False.elim (hc12 (hc1_eq.trans h.symm))
          · exact Finset.mem_singleton.mp h
        have hm1_eq : m1 = m1' := huniq_t c1 m1 m1' h1eq h1lt (hc1_eq ▸ h1'eq)
        have hm2_eq : m2 = m2' := huniq_t c2 m2 m2' h2eq h2lt (hc2_eq ▸ h2'eq)
        rw [hm1_eq, hm2_eq]
      · have hc1_eq : c1 = c2' := Finset.mem_singleton.mp hc1_mem'
        have hc2_eq : c2 = c1' := by
          have h2m : c2 ∈ ({c1', c2'} : Finset (Fin k)) := by
            rw [hch_pair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp h2m with h | h
          · exact h
          · exact False.elim (hc12 (hc1_eq.trans (Finset.mem_singleton.mp h).symm))
        have hm1_eq : m1 = m2' := huniq_t c1 m1 m2' h1eq h1lt (hc1_eq ▸ h2'eq)
        have hm2_eq : m2 = m1' := huniq_t c2 m2 m1' h2eq h2lt (hc2_eq ▸ h1'eq)
        rw [hm1_eq, hm2_eq, Finset.pair_comm]
    have hee_set : ({ee1.1, ee1.2} : Finset DirEdge) = {ee2.1, ee2.2} := by
      rw [← hpair1, ← hpair2]
      have := congrArg (Finset.image ep) hm_pair_eq
      simpa using this
    have hord1 : ee1.1.1.1 < ee1.2.1.1 := (Finset.mem_filter.mp h1').2.2
    have hord2 : ee2.1.1.1 < ee2.2.1.1 := (Finset.mem_filter.mp h2').2.2
    have hmem1 : ee1.1 ∈ ({ee2.1, ee2.2} : Finset DirEdge) := by
      rw [← hee_set]; exact Finset.mem_insert_self _ _
    have hmem2 : ee1.2 ∈ ({ee2.1, ee2.2} : Finset DirEdge) := by
      rw [← hee_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem1 with h11 | h12
    · rcases Finset.mem_insert.mp hmem2 with h21 | h22
      · exfalso; rw [h11, h21] at hord1; exact lt_irrefl _ hord1
      · exact Prod.ext h11 (Finset.mem_singleton.mp h22)
    · have h12' : ee1.1 = ee2.2 := Finset.mem_singleton.mp h12
      rcases Finset.mem_insert.mp hmem2 with h21 | h22
      · exfalso; rw [h12', h21] at hord1; linarith
      · exfalso; rw [h12', Finset.mem_singleton.mp h22] at hord1; exact lt_irrefl _ hord1
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact hle

lemma dey_crossings_le {S : Finset (ℝ × ℝ)} (hgen : GenericPos S) {k : ℕ}
    (hcard : S.card = 2 * k) (hk : 1 ≤ k) :
    (crossPairs (halvingEdges S)).card ≤ S.card * (S.card - 1) / 2 := by
  classical
  rcases hgen with ⟨hgp, hxdist, hslope⟩
  let allPairs : Finset DirEdge := (S ×ˢ S).filter (fun pq => pq.1.1 < pq.2.1)
  have hall_card : allPairs.card = S.card * (S.card - 1) / 2 := by
    let P2 := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
    have hdisj : Disjoint allPairs (allPairs.image Prod.swap) :=
      Finset.disjoint_left.mpr (fun pq h1 h2 => by
        rcases Finset.mem_image.mp h2 with ⟨pq', hpq', rfl⟩
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp hpq').2
        dsimp [Prod.swap] at hlt1
        linarith)
    have hunion : allPairs ∪ allPairs.image Prod.swap = P2 := by
      ext ⟨p, q⟩
      simp only [Finset.mem_union, allPairs, P2, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Prod.swap]
      constructor
      · rintro (⟨⟨hp, hq⟩, hlt⟩ | ⟨⟨p', q'⟩, ⟨⟨hp', hq'⟩, hlt⟩, heq⟩)
        · exact ⟨⟨hp, hq⟩, fun h => ne_of_lt hlt (by rw [h])⟩
        · have h1 : q' = p := congrArg Prod.fst heq
          have h2 : p' = q := congrArg Prod.snd heq
          subst h1; subst h2
          exact ⟨⟨hq', hp'⟩, fun h => ne_of_lt hlt (by rw [h])⟩
      · rintro ⟨⟨hp, hq⟩, hne⟩
        rcases lt_or_gt_of_ne (hxdist p hp q hq hne) with hlt | hgt
        · exact Or.inl ⟨⟨hp, hq⟩, hlt⟩
        · exact Or.inr ⟨(q, p), ⟨⟨hq, hp⟩, hgt⟩, rfl⟩
    have hP2_card : P2.card = S.card * (S.card - 1) := by
      have hdiag : (S ×ˢ S).filter (fun pq => pq.1 = pq.2) = S.image (fun p => (p, p)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
      have hsum : ((S ×ˢ S).filter (fun pq => pq.1 = pq.2)).card + P2.card = (S ×ˢ S).card := by
        have hd : Disjoint ((S ×ˢ S).filter (fun pq => pq.1 = pq.2)) P2 :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hu : (S ×ˢ S).filter (fun pq => pq.1 = pq.2) ∪ P2 = S ×ˢ S := by
          ext pq; simp only [P2, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hcard_d : ((S ×ˢ S).filter (fun pq => pq.1 = pq.2)).card = S.card := by
        rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      rw [hcard_d, Finset.card_product] at hsum
      cases h : S.card with
      | zero => omega
      | succ t =>
        rw [h] at hsum
        have : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) := by ring
        simp only [Nat.add_sub_cancel]; omega
    have h2 : 2 * allPairs.card = P2.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Prod.swap_injective]; omega
    omega
  set M := allPairs.card with hM_def
  have hM_pos : 1 ≤ M := by
    have h2 : 2 ≤ S.card := by omega
    have h1 : 1 ≤ S.card - 1 := by omega
    have hprod : 2 * 1 ≤ S.card * (S.card - 1) := Nat.mul_le_mul h2 h1
    omega
  have hdualX_inj : Set.InjOn (fun e : DirEdge => dualX e.1 e.2) allPairs := by
    intro e1 h1 e2 h2 heq
    by_contra hne
    rcases Finset.mem_filter.mp h1 with ⟨hp1, hlt1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hp2, hlt2⟩
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    exact hslope e1.1 h1a e1.2 h1b e2.1 h2a e2.2 h2b hlt1 hlt2 hne heq
  have hts_card : (allPairs.image (fun e : DirEdge => dualX e.1 e.2)).card = M :=
    Finset.card_image_of_injOn hdualX_inj
  let tEmb : Fin M ↪o ℝ :=
    (allPairs.image (fun e : DirEdge => dualX e.1 e.2)).orderEmbOfFin hts_card
  have hpair_ex : ∀ m : Fin M, ∃ e ∈ allPairs, dualX e.1 e.2 = tEmb m := fun m =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hts_card m)
  let ep : Fin M → DirEdge := fun m => (hpair_ex m).choose
  have hep_mem : ∀ m, ep m ∈ allPairs := fun m => (hpair_ex m).choose_spec.1
  have hep_t : ∀ m, dualX (ep m).1 (ep m).2 = tEmb m := fun m => (hpair_ex m).choose_spec.2
  have hep_inj : Function.Injective ep := fun m1 m2 h =>
    tEmb.injective (by rw [← hep_t, ← hep_t, h])
  have hep_surj : ∀ e ∈ allPairs, ∃ m : Fin M, ep m = e := by
    intro e he
    have ht : dualX e.1 e.2 ∈ allPairs.image (fun e : DirEdge => dualX e.1 e.2) :=
      Finset.mem_image_of_mem _ he
    obtain ⟨m, hm⟩ := Set.mem_range.mp (by
      rw [Finset.range_orderEmbOfFin _ hts_card]; exact ht)
    exact ⟨m, hdualX_inj (hep_mem m) he ((hep_t m).trans hm)⟩
  let sPt : Fin (M + 1) → ℝ := fun r =>
    if hr0 : r.val = 0 then tEmb ⟨0, by omega⟩ - 1
    else if hrM : r.val = M then tEmb ⟨M - 1, by omega⟩ + 1
    else (tEmb ⟨r.val - 1, by omega⟩ + tEmb ⟨r.val, by omega⟩) / 2
  have hsPt_gt : ∀ (r : Fin (M + 1)) (m : Fin M), m.val < r.val → tEmb m < sPt r := by
    intro r m hm
    dsimp only [sPt]
    split_ifs with hr0 hrM
    · omega
    · have := tEmb.monotone (show m ≤ ⟨M - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
      linarith
    · have h1 := tEmb.monotone (show m ≤ ⟨r.val - 1, by omega⟩ from
        Fin.le_def.mpr (by dsimp; omega))
      have h2 := tEmb.strictMono (show (⟨r.val - 1, by omega⟩ : Fin M) < ⟨r.val, by omega⟩ from
        Fin.lt_def.mpr (by dsimp; omega))
      linarith
  have hsPt_lt : ∀ (r : Fin (M + 1)) (m : Fin M), r.val ≤ m.val → sPt r < tEmb m := by
    intro r m hm
    dsimp only [sPt]
    split_ifs with hr0 hrM
    · have := tEmb.monotone (show (⟨0, by omega⟩ : Fin M) ≤ m from
        Fin.le_def.mpr (by dsimp; omega))
      linarith
    · omega
    · have h1 := tEmb.monotone (show (⟨r.val, by omega⟩ : Fin M) ≤ m from
        Fin.le_def.mpr (by dsimp; omega))
      have h2 := tEmb.strictMono (show (⟨r.val - 1, by omega⟩ : Fin M) < ⟨r.val, by omega⟩ from
        Fin.lt_def.mpr (by dsimp; omega))
      linarith
  have hdual_ne_at_s : ∀ (r : Fin (M + 1)) (p q : ℝ × ℝ), p ∈ S → q ∈ S → p ≠ q →
      dualL p (sPt r) ≠ dualL q (sPt r) := by
    intro r p q hp hq hne heq
    have hpx : p.1 ≠ q.1 := hxdist p hp q hq hne
    have hsr : sPt r = dualX p q := by
      have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpx.symm
      simp only [dualL, dualX] at heq ⊢
      field_simp [hd]
      linarith
    rcases lt_or_gt_of_ne hpx with hlt | hgt
    · obtain ⟨m, hm⟩ := hep_surj (p, q)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)
      have htm : tEmb m = sPt r := by rw [← hep_t m, hm, hsr]
      by_cases hmr : m.val < r.val
      · linarith [hsPt_gt r m hmr]
      · linarith [hsPt_lt r m (by omega)]
    · obtain ⟨m, hm⟩ := hep_surj (q, p)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hgt⟩)
      have hdx : dualX q p = dualX p q := by
        have hd1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hd2 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hgt)
        simp only [dualX]; field_simp [hd1, hd2]; ring
      have htm : tEmb m = sPt r := by rw [← hep_t m, hm, hdx, hsr]
      by_cases hmr : m.val < r.val
      · linarith [hsPt_gt r m hmr]
      · linarith [hsPt_lt r m (by omega)]
  have hdual_no_cross : ∀ (r : Fin (M + 1)) (p q : ℝ × ℝ) (x : ℝ), p ∈ S → q ∈ S →
      (∀ m : Fin M, m.val < r.val → tEmb m ≤ x) →
      (∀ m : Fin M, r.val ≤ m.val → x ≤ tEmb m) →
      dualL p (sPt r) < dualL q (sPt r) → dualL p x ≤ dualL q x := by
    intro r p q x hp hq hlo hhi hlt
    by_contra hgt
    push Not at hgt
    have hne : p ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hpx : p.1 ≠ q.1 := hxdist p hp q hq hne
    let t0 := dualX p q
    have ht0_between : (sPt r < t0 ∧ t0 < x) ∨ (x < t0 ∧ t0 < sPt r) := by
      have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpx.symm
      have h1 : (dualL q (sPt r) - dualL p (sPt r)) = (q.1 - p.1) * (sPt r - t0) := by
        simp only [dualL, t0, dualX]; field_simp [hd]; ring
      have h2 : (dualL q x - dualL p x) = (q.1 - p.1) * (x - t0) := by
        simp only [dualL, t0, dualX]; field_simp [hd]; ring
      rcases lt_or_gt_of_ne hpx with h | h
      · right; constructor <;> nlinarith
      · left; constructor <;> nlinarith
    have hex_m : ∃ m : Fin M, tEmb m = t0 := by
      rcases lt_or_gt_of_ne hpx with h | h
      · obtain ⟨m, hm⟩ := hep_surj (p, q)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h⟩)
        exact ⟨m, by rw [← hep_t m, hm]⟩
      · obtain ⟨m, hm⟩ := hep_surj (q, p)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, h⟩)
        have hdx : dualX q p = dualX p q := by
          have hd1 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
          have hd2 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt h)
          simp only [dualX]; field_simp [hd1, hd2]; ring
        exact ⟨m, by rw [← hep_t m, hm, hdx]⟩
    obtain ⟨m, hm⟩ := hex_m
    by_cases hmr : m.val < r.val
    · have h1 := hsPt_gt r m hmr
      have h2 := hlo m hmr
      rcases ht0_between with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    · have h1 := hsPt_lt r m (by omega)
      have h2 := hhi m (by omega)
      rcases ht0_between with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  let botK : Fin (M + 1) → Finset (ℝ × ℝ) := fun r =>
    S.filter (fun p => (S.filter (fun q => dualL q (sPt r) < dualL p (sPt r))).card < k)
  have hbotK_card : ∀ r : Fin (M + 1), (botK r).card = k := fun r =>
    card_botK_eq hcard (sPt r) (fun p hp q hq h => by
      by_contra hne; exact hdual_ne_at_s r p q hp hq hne h)
  have hstep_botK : ∀ m : Fin M,
      (ep m ∈ halvingEdges S →
        (ep m).2 ∈ botK m.castSucc ∧ (ep m).1 ∉ botK m.castSucc ∧
        botK m.succ = insert (ep m).1 ((botK m.castSucc).erase (ep m).2)) ∧
      (ep m ∉ halvingEdges S → botK m.succ = botK m.castSucc) := by
    intro m
    have heA := hep_mem m
    rcases Finset.mem_filter.mp heA with ⟨hprod, hpq_lt⟩
    rcases Finset.mem_product.mp hprod with ⟨hpS, hqS⟩
    have ht_eq : dualX (ep m).1 (ep m).2 = tEmb m := hep_t m
    set p := (ep m).1
    set q := (ep m).2
    have hL_lt : dualL q (sPt m.castSucc) < dualL p (sPt m.castSucc) := by
      have hs := hsPt_lt m.castSucc m (by simp)
      rw [← ht_eq] at hs
      have hd : 0 < q.1 - p.1 := sub_pos.mpr hpq_lt
      have hid : dualL p (sPt m.castSucc) - dualL q (sPt m.castSucc) =
          (q.1 - p.1) * (dualX p q - sPt m.castSucc) := by
        simp only [dualL, dualX]; field_simp [ne_of_gt hd]; ring
      nlinarith
    have hR_lt : dualL p (sPt m.succ) < dualL q (sPt m.succ) := by
      have hs := hsPt_gt m.succ m (by simp)
      rw [← ht_eq] at hs
      have hd : 0 < q.1 - p.1 := sub_pos.mpr hpq_lt
      have hid : dualL q (sPt m.succ) - dualL p (sPt m.succ) =
          (q.1 - p.1) * (sPt m.succ - dualX p q) := by
        simp only [dualL, dualX]; field_simp [ne_of_gt hd]; ring
      nlinarith
    have hsame_order : ∀ r1 ∈ S, ∀ r2 ∈ S, (r1 ≠ p ∨ r2 ≠ q) → (r1 ≠ q ∨ r2 ≠ p) →
        (dualL r1 (sPt m.castSucc) < dualL r2 (sPt m.castSucc) ↔
          dualL r1 (sPt m.succ) < dualL r2 (sPt m.succ)) := by
      intro r1 hr1 r2 hr2 hne1 hne2
      by_cases heq12 : r1 = r2
      · subst heq12; simp
      have hne_t : dualX r1 r2 ≠ tEmb m := by
        intro heqt
        rcases lt_or_gt_of_ne (hxdist r1 hr1 r2 hr2 heq12) with hlt | hgt
        · have hne_e : (r1, r2) ≠ (p, q) := fun h => by
            rcases hne1 with h1 | h2
            · exact h1 (congrArg Prod.fst h)
            · exact h2 (congrArg Prod.snd h)
          exact hslope r1 hr1 r2 hr2 p hpS q hqS hlt hpq_lt hne_e (heqt.trans ht_eq.symm)
        · have hne_e : (r2, r1) ≠ (p, q) := fun h => by
            rcases hne2 with h1 | h2
            · exact h1 (congrArg Prod.snd h)
            · exact h2 (congrArg Prod.fst h)
          have hdx : dualX r2 r1 = dualX r1 r2 := by
            have hd1 : r1.1 - r2.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
            have hd2 : r2.1 - r1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hgt)
            simp only [dualX]; field_simp [hd1, hd2]; ring
          exact hslope r2 hr2 r1 hr1 p hpS q hqS hgt hpq_lt hne_e
            (hdx.trans (heqt.trans ht_eq.symm))
      have hne_val : dualL r1 (tEmb m) ≠ dualL r2 (tEmb m) := by
        intro heqv
        apply hne_t
        have hd : r2.1 - r1.1 ≠ 0 := sub_ne_zero.mpr (hxdist r1 hr1 r2 hr2 heq12).symm
        simp only [dualL, dualX] at heqv ⊢
        field_simp [hd]; linarith
      have hL_iff : dualL r1 (sPt m.castSucc) < dualL r2 (sPt m.castSucc) ↔
          dualL r1 (tEmb m) < dualL r2 (tEmb m) := by
        constructor
        · intro hlt
          have hle := hdual_no_cross m.castSucc r1 r2 (tEmb m) hr1 hr2
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
            (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) hlt
          exact lt_of_le_of_ne hle hne_val
        · intro hlt
          rcases lt_or_gt_of_ne (hdual_ne_at_s m.castSucc r1 r2 hr1 hr2 heq12) with h | h
          · exact h
          · have hle := hdual_no_cross m.castSucc r2 r1 (tEmb m) hr2 hr1
              (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
              (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) h
            linarith
      have hR_iff : dualL r1 (sPt m.succ) < dualL r2 (sPt m.succ) ↔
          dualL r1 (tEmb m) < dualL r2 (tEmb m) := by
        constructor
        · intro hlt
          have hle := hdual_no_cross m.succ r1 r2 (tEmb m) hr1 hr2
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) hlt
          exact lt_of_le_of_ne hle hne_val
        · intro hlt
          rcases lt_or_gt_of_ne (hdual_ne_at_s m.succ r1 r2 hr1 hr2 heq12) with h | h
          · exact h
          · have hle := hdual_no_cross m.succ r2 r1 (tEmb m) hr2 hr1
              (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
              (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) h
            linarith
      exact hL_iff.trans hR_iff.symm
    have hrank_other : ∀ r ∈ S, r ≠ p → r ≠ q →
        (S.filter (fun u => dualL u (sPt m.succ) < dualL r (sPt m.succ))).card =
        (S.filter (fun u => dualL u (sPt m.castSucc) < dualL r (sPt m.castSucc))).card := by
      intro r hr hrp hrq
      congr 1; ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hlt⟩
        exact ⟨hu, (hsame_order u hu r hr (Or.inr hrq) (Or.inr hrp)).mpr hlt⟩
      · rintro ⟨hu, hlt⟩
        exact ⟨hu, (hsame_order u hu r hr (Or.inr hrq) (Or.inr hrp)).mp hlt⟩
    let below_t := S.filter (fun r => dualL r (tEmb m) < dualL p (tEmb m))
    have hq_rank_L :
        (S.filter (fun r => dualL r (sPt m.castSucc) < dualL q (sPt m.castSucc))).card =
        below_t.card := by
      congr 1; ext r
      simp only [Finset.mem_filter, below_t]
      constructor
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_⟩
        by_cases hrp : r = p
        · subst hrp; linarith
        have hle := hdual_no_cross m.castSucc r q (tEmb m) hr hqS
          (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
          (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) hlt
        have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
          rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
        rw [hqt] at hle
        refine lt_of_le_of_ne hle (fun heq => ?_)
        have hrq : r ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have hcr := dualL_sub_eq_cross (r := r) hpq_lt
        rw [ht_eq, heq, sub_self, zero_mul] at hcr
        exact hgp p hpS q hqS r hr (fun h => ne_of_lt hpq_lt (by rw [h])) (Ne.symm hrp)
          (Ne.symm hrq) (by linarith)
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_⟩
        have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
          rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
        have hrq : r ≠ q := fun h => by rw [h, hqt] at hlt; exact lt_irrefl _ hlt
        rcases lt_or_gt_of_ne (hdual_ne_at_s m.castSucc r q hr hqS hrq) with h | h
        · exact h
        · have hle := hdual_no_cross m.castSucc q r (tEmb m) hqS hr
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
            (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) h
          rw [hqt] at hle; linarith
    have hp_rank_R : (S.filter (fun r => dualL r (sPt m.succ) < dualL p (sPt m.succ))).card =
        below_t.card := by
      congr 1; ext r
      simp only [Finset.mem_filter, below_t]
      constructor
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_⟩
        by_cases hrq : r = q
        · subst hrq; linarith
        have hle := hdual_no_cross m.succ r p (tEmb m) hr hpS
          (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
          (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) hlt
        refine lt_of_le_of_ne hle (fun heq => ?_)
        have hrp : r ≠ p := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have hcr := dualL_sub_eq_cross (r := r) hpq_lt
        rw [ht_eq, heq, sub_self, zero_mul] at hcr
        exact hgp p hpS q hqS r hr (fun h => ne_of_lt hpq_lt (by rw [h])) (Ne.symm hrp)
          (Ne.symm hrq) (by linarith)
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_⟩
        have hrp : r ≠ p := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        rcases lt_or_gt_of_ne (hdual_ne_at_s m.succ r p hr hpS hrp) with h | h
        · exact h
        · have hle := hdual_no_cross m.succ p r (tEmb m) hpS hr
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
            (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) h
          linarith
    have hp_rank_L :
        (S.filter (fun r => dualL r (sPt m.castSucc) < dualL p (sPt m.castSucc))).card =
        below_t.card + 1 := by
      have hset : S.filter (fun r => dualL r (sPt m.castSucc) < dualL p (sPt m.castSucc)) =
          insert q (S.filter (fun r => dualL r (sPt m.castSucc) < dualL q (sPt m.castSucc))) := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hlt⟩
          by_cases hrq : r = q
          · exact Or.inl hrq
          · right
            refine ⟨hr, ?_⟩
            rcases lt_or_gt_of_ne (hdual_ne_at_s m.castSucc r q hr hqS hrq) with h | h
            · exact h
            · exfalso
              have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
                rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
              have hle1 := hdual_no_cross m.castSucc r p (tEmb m) hr hpS
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
                (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) hlt
              have hle2 := hdual_no_cross m.castSucc q r (tEmb m) hqS hr
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
                (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) h
              rw [hqt] at hle2
              have heq_t : dualL r (tEmb m) = dualL p (tEmb m) := le_antisymm hle1 hle2
              have hrp : r ≠ p := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
              have hcr := dualL_sub_eq_cross (r := r) hpq_lt
              rw [ht_eq, heq_t, sub_self, zero_mul] at hcr
              exact hgp p hpS q hqS r hr (fun h => ne_of_lt hpq_lt (by rw [h])) (Ne.symm hrp)
                (Ne.symm hrq) (by linarith)
        · rintro (rfl | ⟨hr, hlt⟩)
          · exact ⟨hqS, hL_lt⟩
          · exact ⟨hr, lt_trans hlt hL_lt⟩
      have hq_nmem :
          q ∉ S.filter (fun r => dualL r (sPt m.castSucc) < dualL q (sPt m.castSucc)) := by
        simp
      rw [hset, Finset.card_insert_of_notMem hq_nmem, hq_rank_L]
    have hq_rank_R : (S.filter (fun r => dualL r (sPt m.succ) < dualL q (sPt m.succ))).card =
        below_t.card + 1 := by
      have hset : S.filter (fun r => dualL r (sPt m.succ) < dualL q (sPt m.succ)) =
          insert p (S.filter (fun r => dualL r (sPt m.succ) < dualL p (sPt m.succ))) := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hr, hlt⟩
          by_cases hrp : r = p
          · exact Or.inl hrp
          · right
            refine ⟨hr, ?_⟩
            rcases lt_or_gt_of_ne (hdual_ne_at_s m.succ r p hr hpS hrp) with h | h
            · exact h
            · exfalso
              have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
                rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
              have hle1 := hdual_no_cross m.succ r q (tEmb m) hr hqS
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) hlt
              have hle2 := hdual_no_cross m.succ p r (tEmb m) hpS hr
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
                (fun m' hm' => tEmb.monotone (by simp at hm'; omega)) h
              rw [hqt] at hle1
              have heq_t : dualL r (tEmb m) = dualL p (tEmb m) := le_antisymm hle1 hle2
              have hrq : r ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
              have hcr := dualL_sub_eq_cross (r := r) hpq_lt
              rw [ht_eq, heq_t, sub_self, zero_mul] at hcr
              exact hgp p hpS q hqS r hr (fun h => ne_of_lt hpq_lt (by rw [h])) (Ne.symm hrp)
                (Ne.symm hrq) (by linarith)
        · rintro (rfl | ⟨hr, hlt⟩)
          · exact ⟨hpS, hR_lt⟩
          · exact ⟨hr, lt_trans hlt hR_lt⟩
      have hp_nmem : p ∉ S.filter (fun r => dualL r (sPt m.succ) < dualL p (sPt m.succ)) := by
        simp
      rw [hset, Finset.card_insert_of_notMem hp_nmem, hp_rank_R]
    have hhalv_iff : ep m ∈ halvingEdges S ↔ below_t.card = k - 1 := by
      have hpos_eq : S.filter (fun r => 0 < cross p q r) = below_t := by
        ext r; simp only [Finset.mem_filter, below_t]
        have hcr := dualL_sub_eq_cross (r := r) hpq_lt
        rw [ht_eq] at hcr
        have hd : 0 < q.1 - p.1 := sub_pos.mpr hpq_lt
        constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by nlinarith⟩
      have hneg_eq : S.filter (fun r => cross p q r < 0) =
          S.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m)) := by
        ext r; simp only [Finset.mem_filter]
        have hcr := dualL_sub_eq_cross (r := r) hpq_lt
        rw [ht_eq] at hcr
        have hd : 0 < q.1 - p.1 := sub_pos.mpr hpq_lt
        constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by nlinarith⟩
      have htot :
          below_t.card + (S.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m))).card + 2 =
          S.card := by
        let S' := (S.erase p).erase q
        have hne_pq : p ≠ q := fun h => ne_of_lt hpq_lt (by rw [h])
        have hS'_card : S'.card + 2 = S.card := by
          have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hne_pq.symm, hqS⟩
          have h1 : S'.card + 1 = (S.erase p).card := Finset.card_erase_add_one hq'
          have h2 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hpS
          omega
        have hb_sub : below_t = S'.filter (fun r => dualL r (tEmb m) < dualL p (tEmb m)) := by
          ext r; simp only [below_t, S', Finset.mem_filter, Finset.mem_erase]
          have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
            rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
          constructor
          · rintro ⟨hr, hlt⟩
            exact ⟨⟨fun h => by rw [h, hqt] at hlt; exact lt_irrefl _ hlt,
              fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hr⟩, hlt⟩
          · rintro ⟨⟨_, _, hr⟩, hlt⟩; exact ⟨hr, hlt⟩
        have ha_sub : S.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m)) =
            S'.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m)) := by
          ext r; simp only [S', Finset.mem_filter, Finset.mem_erase]
          have hqt : dualL q (tEmb m) = dualL p (tEmb m) := by
            rw [← ht_eq]; exact (dualL_eq_at_dualX (ne_of_lt hpq_lt)).symm
          constructor
          · rintro ⟨hr, hlt⟩
            exact ⟨⟨fun h => by rw [h, hqt] at hlt; exact lt_irrefl _ hlt,
              fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hr⟩, hlt⟩
          · rintro ⟨⟨_, _, hr⟩, hlt⟩; exact ⟨hr, hlt⟩
        have hd : Disjoint (S'.filter (fun r => dualL r (tEmb m) < dualL p (tEmb m)))
            (S'.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m))) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
        have hu : S'.filter (fun r => dualL r (tEmb m) < dualL p (tEmb m)) ∪
            S'.filter (fun r => dualL p (tEmb m) < dualL r (tEmb m)) = S' := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hr
            have hrq := (Finset.mem_erase.mp hr).1
            have hrp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hrS := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
            have hne_val : dualL r (tEmb m) ≠ dualL p (tEmb m) := fun heq => by
              have hcr := dualL_sub_eq_cross (r := r) hpq_lt
              rw [ht_eq, heq, sub_self, zero_mul] at hcr
              exact hgp p hpS q hqS r hrS hne_pq (Ne.symm hrp) (Ne.symm hrq) (by linarith)
            rcases lt_or_gt_of_ne hne_val with h | h
            · exact Or.inl ⟨hr, h⟩
            · exact Or.inr ⟨hr, h⟩
        rw [hb_sub, ha_sub, ← Finset.card_union_of_disjoint hd, hu]
        exact hS'_card
      unfold halvingEdges
      simp only [Finset.mem_filter, Finset.mem_product]
      change ((p ∈ S ∧ q ∈ S) ∧ p.1 < q.1 ∧
        (S.filter (fun r => 0 < cross p q r)).card =
          (S.filter (fun r => cross p q r < 0)).card) ↔ below_t.card = k - 1
      simp only [hpS, hqS, hpq_lt, true_and]
      rw [hpos_eq, hneg_eq]
      omega
    constructor
    · intro hhalv
      have hbc : below_t.card = k - 1 := hhalv_iff.mp hhalv
      refine ⟨Finset.mem_filter.mpr ⟨hqS, by rw [hq_rank_L]; omega⟩, fun hp_in => by
        have hlt := (Finset.mem_filter.mp hp_in).2
        rw [hp_rank_L] at hlt; omega, ?_⟩
      ext r
      simp only [botK, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
      by_cases hrp : r = p
      · subst hrp
        constructor
        · intro _; exact Or.inl rfl
        · intro _; exact ⟨hpS, by rw [hp_rank_R]; omega⟩
      · by_cases hrq : r = q
        · subst hrq
          constructor
          · rintro ⟨_, hlt⟩; rw [hq_rank_R] at hlt; omega
          · rintro (h1 | ⟨h2, _⟩); exact False.elim (hrp h1); exact False.elim (h2 rfl)
        · constructor
          · rintro ⟨hrS, hlt⟩
            exact Or.inr ⟨hrq, hrS, (hrank_other r hrS hrp hrq) ▸ hlt⟩
          · rintro (h1 | ⟨_, hrS, hlt⟩)
            · exact False.elim (hrp h1)
            · exact ⟨hrS, (hrank_other r hrS hrp hrq).symm ▸ hlt⟩
    · intro hnhalv
      have hbc : below_t.card ≠ k - 1 := fun h => hnhalv (hhalv_iff.mpr h)
      ext r
      simp only [botK, Finset.mem_filter]
      by_cases hrp : r = p
      · subst hrp
        constructor
        · rintro ⟨_, hlt⟩; rw [hp_rank_R] at hlt; exact ⟨hpS, by rw [hp_rank_L]; omega⟩
        · rintro ⟨_, hlt⟩; rw [hp_rank_L] at hlt; exact ⟨hpS, by rw [hp_rank_R]; omega⟩
      · by_cases hrq : r = q
        · subst hrq
          constructor
          · rintro ⟨_, hlt⟩; rw [hq_rank_R] at hlt; exact ⟨hqS, by rw [hq_rank_L]; omega⟩
          · rintro ⟨_, hlt⟩; rw [hq_rank_L] at hlt; exact ⟨hqS, by rw [hq_rank_R]; omega⟩
        · constructor
          · rintro ⟨hrS, hlt⟩; exact ⟨hrS, (hrank_other r hrS hrp hrq) ▸ hlt⟩
          · rintro ⟨hrS, hlt⟩; exact ⟨hrS, (hrank_other r hrS hrp hrq).symm ▸ hlt⟩
  let e0 : Fin k ≃ botK 0 := ((botK 0).equivFin.trans (finCongr (hbotK_card 0))).symm
  let ch : Fin (M + 1) → Fin k → ℝ × ℝ := fun r =>
    stepChain ep (halvingEdges S) (fun c => (e0 c).1) r.val
  have hch0 : ∀ c : Fin k, ch 0 c = (e0 c).1 := fun _ => rfl
  have hch_succ : ∀ (m : Fin M) (c : Fin k), ch m.succ c =
      if ep m ∈ halvingEdges S ∧ ch m.castSucc c = (ep m).2 then (ep m).1
      else ch m.castSucc c := by
    intro m c
    simp only [ch, Fin.val_succ, stepChain, m.isLt, dite_true, Fin.eta, Fin.val_castSucc]
  have hch_bij : ∀ r : Fin (M + 1),
      (∀ c, ch r c ∈ botK r) ∧ Function.Injective (ch r) ∧
      (∀ p ∈ botK r, ∃ c, ch r c = p) := by
    intro r
    induction r using Fin.induction with
    | zero =>
      refine ⟨fun c => by rw [hch0]; exact (e0 c).2,
        fun c1 c2 h => by rw [hch0, hch0] at h; exact e0.injective (Subtype.ext h),
        fun p hp => ⟨e0.symm ⟨p, hp⟩, by
          rw [hch0]; exact congrArg Subtype.val (e0.apply_symm_apply ⟨p, hp⟩)⟩⟩
    | succ m ih =>
      rcases ih with ⟨hmem, hinj, hsurj⟩
      by_cases hhalv : ep m ∈ halvingEdges S
      · obtain ⟨hq_in, hp_not, hbot_eq⟩ := (hstep_botK m).1 hhalv
        obtain ⟨cm, hcm⟩ := hsurj (ep m).2 hq_in
        have hstep_ch : ∀ c, ch m.succ c = if c = cm then (ep m).1 else ch m.castSucc c := by
          intro c
          rw [hch_succ]
          by_cases hcc : c = cm
          · subst hcc; simp [hhalv, hcm]
          · have hne : ch m.castSucc c ≠ (ep m).2 := fun h => hcc (hinj (h.trans hcm.symm))
            simp [hcc, hne]
        refine ⟨fun c => ?_, fun c1 c2 heq => ?_, fun p hp => ?_⟩
        · rw [hstep_ch c, hbot_eq]
          split_ifs with hcc
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => hcc (hinj (h.trans hcm.symm)), hmem c⟩)
        · rw [hstep_ch c1, hstep_ch c2] at heq
          split_ifs at heq with h1 h2 h2
          · exact h1.trans h2.symm
          · exfalso; exact hp_not (heq ▸ hmem c2)
          · exfalso; exact hp_not (heq.symm ▸ hmem c1)
          · exact hinj heq
        · rw [hbot_eq] at hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨cm, by rw [hstep_ch cm]; simp⟩
          · obtain ⟨c, hc⟩ := hsurj p (Finset.mem_erase.mp hp').2
            have hne : c ≠ cm := fun h => (Finset.mem_erase.mp hp').1 (hc.symm.trans (h ▸ hcm))
            exact ⟨c, by rw [hstep_ch c]; simp only [hne, ite_false, hc]⟩
      · have hbot_eq := (hstep_botK m).2 hhalv
        have hstep_ch : ∀ c, ch m.succ c = ch m.castSucc c := fun c => by
          rw [hch_succ]; simp [hhalv]
        refine ⟨fun c => by rw [hstep_ch c, hbot_eq]; exact hmem c,
          fun c1 c2 h => by rw [hstep_ch, hstep_ch] at h; exact hinj h,
          fun p hp => by
            rw [hbot_eq] at hp
            obtain ⟨c, hc⟩ := hsurj p hp
            exact ⟨c, by rw [hstep_ch, hc]⟩⟩
  have hch_step : ∀ (c : Fin k) (m : Fin M),
      ch m.succ c = ch m.castSucc c ∨
        (ep m ∈ halvingEdges S ∧ ch m.castSucc c = (ep m).2 ∧ ch m.succ c = (ep m).1) := by
    intro c m
    rw [hch_succ]
    by_cases h : ep m ∈ halvingEdges S ∧ ch m.castSucc c = (ep m).2
    · right; simp [h]
    · left; simp [h]
  let idxOf : ℝ → Fin (M + 1) := fun x =>
    ⟨(Finset.univ.filter (fun m : Fin M => tEmb m ≤ x)).card,
     Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  have hidx_bounds : ∀ x : ℝ,
      (∀ m : Fin M, m.val < (idxOf x).val → tEmb m ≤ x) ∧
      (∀ m : Fin M, (idxOf x).val ≤ m.val → x < tEmb m) := by
    intro x
    let F := Finset.univ.filter (fun m : Fin M => tEmb m ≤ x)
    have hF_prefix : ∀ m : Fin M, m ∈ F ↔ m.val < F.card := by
      intro m
      constructor
      · intro hm
        have htm : tEmb m ≤ x := (Finset.mem_filter.mp hm).2
        have hsub : Finset.univ.filter (fun j : Fin M => j.val ≤ m.val) ⊆ F := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (tEmb.monotone (Finset.mem_filter.mp hj).2).trans htm⟩
        have hcard_le := Finset.card_le_card hsub
        have hle_eq : (Finset.univ.filter (fun j : Fin M => j.val ≤ m.val)).card = m.val + 1 := by
          have hb : (Finset.univ.filter (fun j : Fin M => j.val ≤ m.val)).card =
              (Finset.range (m.val + 1)).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro a ha
              have halt := Finset.mem_range.mp ha
              exact ⟨⟨a, by have := m.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
          rw [hb, Finset.card_range]
        omega
      · intro hlt
        by_contra hnm
        have hgt : x < tEmb m := lt_of_not_ge
          (fun h => hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hsub : F ⊆ Finset.univ.filter (fun j : Fin M => j.val < m.val) := fun j hj => by
          have htj := (Finset.mem_filter.mp hj).2
          have hlt_t : tEmb j < tEmb m := lt_of_le_of_lt htj hgt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tEmb.lt_iff_lt.mp hlt_t⟩
        have hcard_le := Finset.card_le_card hsub
        have hlt_eq : (Finset.univ.filter (fun j : Fin M => j.val < m.val)).card = m.val := by
          have hb : (Finset.univ.filter (fun j : Fin M => j.val < m.val)).card =
              (Finset.range m.val).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j1 _ j2 _ h; exact Fin.ext h
            · intro a ha
              have halt := Finset.mem_range.mp ha
              exact ⟨⟨a, by have := m.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩, rfl⟩
          rw [hb, Finset.card_range]
        omega
    have hidx_val : (idxOf x).val = F.card := rfl
    refine ⟨fun m hm => (Finset.mem_filter.mp ((hF_prefix m).mpr (by omega))).2,
      fun m hm => lt_of_not_ge (fun hle => by
        have := (hF_prefix m).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        omega)⟩
  let fChain : Fin k → ℝ → ℝ := fun c x => dualL (ch (idxOf x) c) x
  have hconcave : ∀ (c : Fin k) (r1 r2 : Fin (M + 1)) (x : ℝ),
      (∀ m : Fin M, m.val < r1.val → tEmb m ≤ x) →
      (∀ m : Fin M, r1.val ≤ m.val → x ≤ tEmb m) →
      dualL (ch r1 c) x ≤ dualL (ch r2 c) x := by
    intro c r1 r2 x hlo hhi
    have hstep_L : ∀ (m : Fin M) (y : ℝ), y ≤ tEmb m →
        dualL (ch m.castSucc c) y ≤ dualL (ch m.succ c) y := by
      intro m y hy
      rcases hch_step c m with heq | ⟨_, hq, hp⟩
      · rw [heq]
      · rw [hq, hp]
        have hlt : (ep m).1.1 < (ep m).2.1 := (Finset.mem_filter.mp (hep_mem m)).2
        have ht : dualX (ep m).1 (ep m).2 = tEmb m := hep_t m
        have hid : dualL (ep m).1 y - dualL (ep m).2 y =
            ((ep m).2.1 - (ep m).1.1) * (tEmb m - y) := by
          rw [← ht]; simp only [dualL, dualX]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
        nlinarith [sub_pos.mpr hlt]
    have hstep_R : ∀ (m : Fin M) (y : ℝ), tEmb m ≤ y →
        dualL (ch m.succ c) y ≤ dualL (ch m.castSucc c) y := by
      intro m y hy
      rcases hch_step c m with heq | ⟨_, hq, hp⟩
      · rw [heq]
      · rw [hq, hp]
        have hlt : (ep m).1.1 < (ep m).2.1 := (Finset.mem_filter.mp (hep_mem m)).2
        have ht : dualX (ep m).1 (ep m).2 = tEmb m := hep_t m
        have hid : dualL (ep m).2 y - dualL (ep m).1 y =
            ((ep m).2.1 - (ep m).1.1) * (y - tEmb m) := by
          rw [← ht]; simp only [dualL, dualX]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
        nlinarith [sub_pos.mpr hlt]
    by_cases hle : r1.val ≤ r2.val
    · have hrec : ∀ d : ℕ, ∀ (r : Fin (M + 1)), r1.val ≤ r.val → r.val = r1.val + d →
          dualL (ch r1 c) x ≤ dualL (ch r c) x := by
        intro d
        induction d with
        | zero => intro r _ hd; rw [show r = r1 from Fin.ext (by omega)]
        | succ d ih =>
          intro r _ hd
          let m : Fin M := ⟨r1.val + d, by have := r.isLt; omega⟩
          have hr_eq : m.succ = r := Fin.ext (by simp [m]; omega)
          have hprev := ih m.castSucc (by simp [m]) (by simp [m])
          have hxt : x ≤ tEmb m := hhi m (by simp [m])
          rw [← hr_eq]
          exact hprev.trans (hstep_L m x hxt)
      exact hrec (r2.val - r1.val) r2 hle (by omega)
    · have hrec : ∀ d : ℕ, ∀ (r : Fin (M + 1)), r.val ≤ r1.val → r1.val = r.val + d →
          dualL (ch r1 c) x ≤ dualL (ch r c) x := by
        intro d
        induction d with
        | zero => intro r _ hd; rw [show r = r1 from Fin.ext (by omega)]
        | succ d ih =>
          intro r _ hd
          let m : Fin M := ⟨r.val, by have := r1.isLt; omega⟩
          have hr_eq : m.castSucc = r := Fin.ext rfl
          have hprev := ih m.succ (by simp [m]; omega) (by simp [m]; omega)
          have htx : tEmb m ≤ x := hlo m (by simp [m]; omega)
          rw [← hr_eq]
          exact hprev.trans (hstep_R m x htx)
      exact hrec (r1.val - r2.val) r2 (by omega) (by omega)
  have hfChain_le : ∀ (c : Fin k) (r : Fin (M + 1)) (x : ℝ), fChain c x ≤ dualL (ch r c) x :=
    fun c r x => hconcave c (idxOf x) r x (hidx_bounds x).1
      (fun m hm => le_of_lt ((hidx_bounds x).2 m hm))
  have hfChain_at_t : ∀ (c : Fin k) (m : Fin M),
      fChain c (tEmb m) = dualL (ch m.castSucc c) (tEmb m) ∧
      fChain c (tEmb m) = dualL (ch m.succ c) (tEmb m) := by
    intro c m
    have h1 := hfChain_le c m.castSucc (tEmb m)
    have h2 := hfChain_le c m.succ (tEmb m)
    have h3 : dualL (ch m.castSucc c) (tEmb m) ≤ fChain c (tEmb m) :=
      hconcave c m.castSucc (idxOf (tEmb m)) (tEmb m)
        (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
        (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm'))
    have h4 : dualL (ch m.succ c) (tEmb m) ≤ fChain c (tEmb m) :=
      hconcave c m.succ (idxOf (tEmb m)) (tEmb m)
        (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
        (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
    exact ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩
  have hhalv_chain : ∀ (m : Fin M), ep m ∈ halvingEdges S →
      ∃ c : Fin k, ch m.castSucc c = (ep m).2 ∧ ch m.succ c = (ep m).1 := by
    intro m hm
    obtain ⟨hq_in, _, _⟩ := (hstep_botK m).1 hm
    obtain ⟨c, hc⟩ := (hch_bij m.castSucc).2.2 (ep m).2 hq_in
    refine ⟨c, hc, ?_⟩
    rw [hch_succ]
    simp [hm, hc]
  have hsupport : ∀ (m : Fin M) (c : Fin k) (lam : ℝ),
      ch m.castSucc c = (ep m).2 → ch m.succ c = (ep m).1 → 0 < lam → lam < 1 →
      let z : ℝ × ℝ := ((1 - lam) * (ep m).1.1 + lam * (ep m).2.1,
        (1 - lam) * (ep m).1.2 + lam * (ep m).2.2)
      fChain c (tEmb m) = dualL z (tEmb m) ∧ ∀ x : ℝ, x ≠ tEmb m → fChain c x < dualL z x := by
    intro m c lam hq hp hlam0 hlam1 z
    have hlt : (ep m).1.1 < (ep m).2.1 := (Finset.mem_filter.mp (hep_mem m)).2
    have hteq : dualL (ep m).1 (tEmb m) = dualL (ep m).2 (tEmb m) := by
      rw [← hep_t m]; exact dualL_eq_at_dualX (ne_of_lt hlt)
    have hdz : ∀ x : ℝ, dualL z x = (1 - lam) * dualL (ep m).1 x + lam * dualL (ep m).2 x := by
      intro x; simp only [dualL, z]; ring
    constructor
    · rw [(hfChain_at_t c m).2, hp, hdz, hteq]; ring
    · intro x hne
      rcases lt_or_gt_of_ne hne with hxl | hxr
      · have h1 : fChain c x ≤ dualL (ep m).2 x := hq ▸ hfChain_le c m.castSucc x
        have h2 : dualL (ep m).2 x < dualL z x := by
          rw [hdz]
          have hdiff : dualL (ep m).1 x - dualL (ep m).2 x =
              ((ep m).2.1 - (ep m).1.1) * (tEmb m - x) := by
            rw [← hep_t m]; simp only [dualL, dualX]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          have hpos : 0 < dualL (ep m).1 x - dualL (ep m).2 x := by
            rw [hdiff]; exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hxl)
          have hmul : 0 < (1 - lam) * (dualL (ep m).1 x - dualL (ep m).2 x) :=
            mul_pos (by linarith) hpos
          linarith
        linarith
      · have h1 : fChain c x ≤ dualL (ep m).1 x := hp ▸ hfChain_le c m.succ x
        have h2 : dualL (ep m).1 x < dualL z x := by
          rw [hdz]
          have hdiff : dualL (ep m).2 x - dualL (ep m).1 x =
              ((ep m).2.1 - (ep m).1.1) * (x - tEmb m) := by
            rw [← hep_t m]; simp only [dualL, dualX]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
          have hpos : 0 < dualL (ep m).2 x - dualL (ep m).1 x := by
            rw [hdiff]; exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hxr)
          have hmul : 0 < lam * (dualL (ep m).2 x - dualL (ep m).1 x) :=
            mul_pos hlam0 hpos
          linarith
        linarith
  have hcross_vertex : ∀ ee ∈ crossPairs (halvingEdges S),
      ∃ (m1 m2 mstar : Fin M) (c1 c2 : Fin k) (z : ℝ × ℝ),
        ({ep m1, ep m2} : Finset DirEdge) = {ee.1, ee.2} ∧
        m1.val < mstar.val ∧ mstar.val < m2.val ∧ c1 ≠ c2 ∧
        fChain c1 (tEmb m1) = dualL z (tEmb m1) ∧ (∀ x ≠ tEmb m1, fChain c1 x < dualL z x) ∧
        fChain c2 (tEmb m2) = dualL z (tEmb m2) ∧ (∀ x ≠ tEmb m2, fChain c2 x < dualL z x) ∧
        ({ch mstar.castSucc c1, ch mstar.castSucc c2} : Finset (ℝ × ℝ)) =
          {(ep mstar).1, (ep mstar).2} := by
    intro ee hee
    rcases Finset.mem_filter.mp hee with ⟨hprod, hcr, _⟩
    rcases Finset.mem_product.mp hprod with ⟨he1, he2⟩
    have he1A : ee.1 ∈ allPairs := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he1).1, (Finset.mem_filter.mp he1).2.1⟩
    have he2A : ee.2 ∈ allPairs := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he2).1, (Finset.mem_filter.mp he2).2.1⟩
    obtain ⟨ma, hma⟩ := hep_surj ee.1 he1A
    obtain ⟨mb, hmb⟩ := hep_surj ee.2 he2A
    have hm_ne : ma ≠ mb := fun h => hcr.1 (congrArg Prod.fst (hma.symm.trans (h ▸ hmb)))
    obtain ⟨z, lam, mu, hl0, hl1, hm0, hm1, hz1, hz2⟩ := cross_inter_params hcr
    obtain ⟨ca, hcaL, hcaR⟩ := hhalv_chain ma (hma.symm ▸ he1)
    obtain ⟨cb, hcbL, hcbR⟩ := hhalv_chain mb (hmb.symm ▸ he2)
    have hsup_a := hsupport ma ca lam hcaL hcaR hl0 hl1
    have hsup_b := hsupport mb cb mu hcbL hcbR hm0 hm1
    rw [hma, ← hz1] at hsup_a
    rw [hmb, ← hz2] at hsup_b
    have horder : ∃ (m1 m2 : Fin M) (c1 c2 : Fin k),
        ({ep m1, ep m2} : Finset DirEdge) = {ee.1, ee.2} ∧ m1.val < m2.val ∧
        fChain c1 (tEmb m1) = dualL z (tEmb m1) ∧ (∀ x ≠ tEmb m1, fChain c1 x < dualL z x) ∧
        fChain c2 (tEmb m2) = dualL z (tEmb m2) ∧ (∀ x ≠ tEmb m2, fChain c2 x < dualL z x) := by
      rcases lt_or_gt_of_ne (fun h => hm_ne (Fin.ext h)) with hlt | hgt
      · exact ⟨ma, mb, ca, cb, by rw [hma, hmb], hlt, hsup_a.1, hsup_a.2, hsup_b.1, hsup_b.2⟩
      · exact ⟨mb, ma, cb, ca, by rw [hma, hmb, Finset.pair_comm], hgt,
          hsup_b.1, hsup_b.2, hsup_a.1, hsup_a.2⟩
    obtain ⟨m1, m2, c1, c2, hpair_eq, hm12, hs1_eq, hs1_lt, hs2_eq, hs2_lt⟩ := horder
    have hc_ne : c1 ≠ c2 := fun h => by
      have := hs1_lt (tEmb m2) (ne_of_gt (tEmb.strictMono hm12))
      rw [h, hs2_eq] at this; exact lt_irrefl _ this
    have hgt1 : fChain c2 (tEmb m1) < fChain c1 (tEmb m1) := by
      rw [hs1_eq]; exact hs2_lt (tEmb m1) (ne_of_lt (tEmb.strictMono hm12))
    have hlt2 : fChain c1 (tEmb m2) < fChain c2 (tEmb m2) := by
      rw [hs2_eq]; exact hs1_lt (tEmb m2) (ne_of_gt (tEmb.strictMono hm12))
    let Tset : Finset (Fin M) :=
      Finset.univ.filter (fun m => m1.val ≤ m.val ∧ m.val ≤ m2.val ∧
        fChain c1 (tEmb m) ≤ fChain c2 (tEmb m))
    have hT_ne : Tset.Nonempty := ⟨m2, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_of_lt hm12, le_rfl, le_of_lt hlt2⟩⟩
    obtain ⟨mstar, hmstar_mem, hmstar_min⟩ := Finset.exists_min_image Tset (fun m => m.val) hT_ne
    rcases (Finset.mem_filter.mp hmstar_mem).2 with ⟨hge1, hle2, hle_val⟩
    have hm1_lt_star : m1.val < mstar.val := by
      refine lt_of_le_of_ne hge1 (fun heq => ?_)
      have hm_eq : m1 = mstar := Fin.ext heq
      rw [← hm_eq] at hle_val; linarith
    let mprev : Fin M := ⟨mstar.val - 1, by have := mstar.isLt; omega⟩
    have hmprev_succ : mprev.succ = mstar.castSucc := Fin.ext (by simp [mprev]; omega)
    have hprev_gt : fChain c2 (tEmb mprev) < fChain c1 (tEmb mprev) := by
      by_contra hle_p
      push Not at hle_p
      have hmp_mem : mprev ∈ Tset := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp [mprev]; omega, by dsimp [mprev]; omega, hle_p⟩
      have := hmstar_min mprev hmp_mem
      dsimp [mprev] at this; omega
    have hflip_eq : fChain c1 (tEmb mstar) = fChain c2 (tEmb mstar) := by
      refine le_antisymm hle_val ?_
      have h1 : dualL (ch mstar.castSucc c2) (tEmb mprev) <
          dualL (ch mstar.castSucc c1) (tEmb mprev) := by
        rw [← hmprev_succ, ← (hfChain_at_t c2 mprev).2, ← (hfChain_at_t c1 mprev).2]
        exact hprev_gt
      have hp1 : ch mstar.castSucc c1 ∈ S :=
        (Finset.mem_filter.mp ((hch_bij mstar.castSucc).1 c1)).1
      have hp2 : ch mstar.castSucc c2 ∈ S :=
        (Finset.mem_filter.mp ((hch_bij mstar.castSucc).1 c2)).1
      have hne_p : ch mstar.castSucc c2 ≠ ch mstar.castSucc c1 :=
        fun h => hc_ne ((hch_bij mstar.castSucc).2.1 h).symm
      have hs_lt : dualL (ch mstar.castSucc c2) (sPt mstar.castSucc) <
          dualL (ch mstar.castSucc c1) (sPt mstar.castSucc) := by
        rcases lt_or_gt_of_ne (hdual_ne_at_s mstar.castSucc _ _ hp2 hp1 hne_p) with h | h
        · exact h
        · have := hdual_no_cross mstar.castSucc _ _ (tEmb mprev) hp1 hp2
            (fun m' hm' => tEmb.monotone (Fin.le_def.mpr (by
              simp only [Fin.val_castSucc] at hm'; dsimp only [mprev]; omega)))
            (fun m' hm' => tEmb.monotone (Fin.le_def.mpr (by
              simp only [Fin.val_castSucc] at hm'; dsimp only [mprev]; omega))) h
          linarith
      have hle_m := hdual_no_cross mstar.castSucc _ _ (tEmb mstar) hp2 hp1
        (fun m' hm' => tEmb.monotone (by simp at hm'; omega))
        (fun m' hm' => tEmb.monotone (by simp at hm'; exact hm')) hs_lt
      rw [← (hfChain_at_t c1 mstar).1, ← (hfChain_at_t c2 mstar).1] at hle_m
      exact hle_m
    have hstar_lt_m2 : mstar.val < m2.val := by
      refine lt_of_le_of_ne hle2 (fun heq => ?_)
      have : mstar = m2 := Fin.ext heq
      rw [this] at hflip_eq; linarith
    have hset_eq : ({ch mstar.castSucc c1, ch mstar.castSucc c2} : Finset (ℝ × ℝ)) =
        {(ep mstar).1, (ep mstar).2} := by
      let p1 := ch mstar.castSucc c1
      let p2 := ch mstar.castSucc c2
      have hp1S : p1 ∈ S := (Finset.mem_filter.mp ((hch_bij mstar.castSucc).1 c1)).1
      have hp2S : p2 ∈ S := (Finset.mem_filter.mp ((hch_bij mstar.castSucc).1 c2)).1
      have hne12 : p1 ≠ p2 := fun h => hc_ne ((hch_bij mstar.castSucc).2.1 h)
      have heq_t : dualL p1 (tEmb mstar) = dualL p2 (tEmb mstar) := by
        rw [← (hfChain_at_t c1 mstar).1, ← (hfChain_at_t c2 mstar).1]; exact hflip_eq
      have hdx_eq : dualX p1 p2 = tEmb mstar := by
        have hd : p2.1 - p1.1 ≠ 0 := sub_ne_zero.mpr (hxdist p1 hp1S p2 hp2S hne12).symm
        simp only [dualL, dualX] at heq_t ⊢
        field_simp [hd]; linarith
      rcases lt_or_gt_of_ne (hxdist p1 hp1S p2 hp2S hne12) with hlt | hgt
      · have hmemA : (p1, p2) ∈ allPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1S, hp2S⟩, hlt⟩
        have heq_e : (p1, p2) = ep mstar :=
          hdualX_inj hmemA (hep_mem mstar) (hdx_eq.trans (hep_t mstar).symm)
        rw [← heq_e]
      · have hmemA : (p2, p1) ∈ allPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2S, hp1S⟩, hgt⟩
        have hdx2 : dualX p2 p1 = dualX p1 p2 := by
          have hd1 : p1.1 - p2.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
          have hd2 : p2.1 - p1.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hgt)
          simp only [dualX]; field_simp [hd1, hd2]; ring
        have heq_e : (p2, p1) = ep mstar :=
          hdualX_inj hmemA (hep_mem mstar) (hdx2.trans (hdx_eq.trans (hep_t mstar).symm))
        rw [← heq_e, Finset.pair_comm]
    exact ⟨m1, m2, mstar, c1, c2, z, hpair_eq, hm1_lt_star, hstar_lt_m2, hc_ne,
      hs1_eq, hs1_lt, hs2_eq, hs2_lt, hset_eq⟩
  have hcr_le_M : (crossPairs (halvingEdges S)).card ≤ M :=
    cross_vertex_card_le hM_pos (fun r => (hch_bij r).2.1) hcross_vertex
  exact hcr_le_M.trans (le_of_eq hall_card)

lemma halving_bound_generic (S : Finset (ℝ × ℝ)) (hgen : GenericPos S) :
    (halvingPairs S : ℝ) ≤ 8 * (S.card : ℝ) ^ ((4 : ℝ) / 3) := by
  by_cases hodd : Odd S.card
  · rw [halvingPairs_odd_eq_zero hgen.1 hodd, Nat.cast_zero]
    positivity
  · rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, hk_eq⟩
    have hcard : S.card = 2 * k := by omega
    by_cases hk0 : k = 0
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      have hhp0 : halvingPairs S = 0 := by rw [hS0]; unfold halvingPairs; simp
      rw [hhp0, Nat.cast_zero]
      positivity
    have hk1 : 1 ≤ k := by omega
    set n := S.card with hn_def
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hhp_eq : halvingPairs S = 2 * (halvingEdges S).card :=
      halvingPairs_eq_two_mul_halvingEdges hgen.2.1
    by_cases hsparse : (halvingEdges S).card < 4 * n
    · have h1 : (halvingPairs S : ℝ) ≤ 8 * (n : ℝ) := by
        have : halvingPairs S ≤ 8 * n := by omega
        exact_mod_cast this
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      linarith
    · push Not at hsparse
      have hH_valid : ∀ e ∈ halvingEdges S, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1.1 < e.2.1 := fun e he => by
        unfold halvingEdges at he
        rcases Finset.mem_filter.mp he with ⟨hprod, hlt, _⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ⟨h1, h2, hlt⟩
      have hcr_lb := crossing_number_lemma hgen.1 hgen.2.1 hH_valid hsparse
      have hcr_ub_nat := dey_crossings_le hgen hcard hk1
      rw [← hn_def] at hcr_ub_nat
      have hcr_ub : ((crossPairs (halvingEdges S)).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have hnat : 2 * (crossPairs (halvingEdges S)).card ≤ n * n := by
          have : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
          have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          omega
        have hR : (2 : ℝ) * ((crossPairs (halvingEdges S)).card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          exact_mod_cast hnat
        nlinarith
      have hcube : ((halvingEdges S).card : ℝ) ^ 3 ≤ (4 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by
        have hrhs : (4 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = 64 * (n : ℝ) ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((4 : ℝ) / 3)) 3,
            ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hrhs]
        nlinarith [sq_nonneg (n : ℝ)]
      have hle_H : ((halvingEdges S).card : ℝ) ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 3) := by
        by_contra hgt
        push Not at hgt
        have hpos : 0 ≤ 4 * (n : ℝ) ^ ((4 : ℝ) / 3) := by positivity
        have hlt_c : (4 * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 < ((halvingEdges S).card : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hgt hpos (by norm_num)
        linarith
      rw [hhp_eq, Nat.cast_mul, Nat.cast_ofNat]
      linarith

end DeyChains

end

end Wave13Cg0014

theorem BR.solution : Boundless.Problems.Zip.PlanarHalvingLines.Upper := by
  refine ⟨8, fun S hgp => ?_⟩
  obtain ⟨S', hcard, hhp, hgen⟩ := Wave13Cg0014.exists_generic_equiv S hgp
  rw [← hhp, ← hcard]
  exact Wave13Cg0014.halving_bound_generic S' hgen
