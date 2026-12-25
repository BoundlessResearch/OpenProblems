import Boundless.Problems.Curated.UnitDiskAverageDegree
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

namespace UnitDiskAverageDegreeUpper

open Finset Real Classical
open Boundless.Problems.Curated.UnitDiskAverageDegree

private def sqdist (u v : ℝ × ℝ) : ℝ :=
  (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

private noncomputable def edist (u v : ℝ × ℝ) : ℝ :=
  Real.sqrt (sqdist u v)

private lemma sqdist_nonneg (u v : ℝ × ℝ) : 0 ≤ sqdist u v := by
  unfold sqdist
  positivity

private lemma sqdist_comm (u v : ℝ × ℝ) : sqdist u v = sqdist v u := by
  unfold sqdist
  ring

private lemma edist_nonneg (u v : ℝ × ℝ) : 0 ≤ edist u v :=
  Real.sqrt_nonneg _

private lemma edist_sq (u v : ℝ × ℝ) : edist u v ^ 2 = sqdist u v :=
  Real.sq_sqrt (sqdist_nonneg u v)

private lemma edist_le_one_of_sqdist {u v : ℝ × ℝ} (h : sqdist u v ≤ 1) : edist u v ≤ 1 := by
  unfold edist
  rw [Real.sqrt_le_one]
  exact h

private lemma clique_card_le_of_diam_le_one {V : Finset (ℝ × ℝ)} {k : ℕ}
    (hV : CliqueBound V k) (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hdiam : ∀ a b, P a → P b → sqdist a b ≤ 1) :
    (V.filter P).card ≤ k := by
  apply hV (V.filter P) (Finset.filter_subset P V)
  intro u hu v hv hne
  exact ⟨hne, hdiam u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩

private lemma card_filter_or {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred (fun x => P x ∨ Q x)] :
    (s.filter (fun x => P x ∨ Q x)).card ≤ (s.filter P).card + (s.filter Q).card := by
  have hsub : s.filter (fun x => P x ∨ Q x) ⊆ s.filter P ∪ s.filter Q := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxs, hp | hq⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, hq⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma card_filter_or4 {α : Type*} (s : Finset α) (P1 P2 P3 P4 : α → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] [DecidablePred P4]
    [DecidablePred (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x)] :
    (s.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x)).card ≤
    (s.filter P1).card + (s.filter P2).card + (s.filter P3).card + (s.filter P4).card := by
  have hsub : s.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x) ⊆
      ((s.filter P1 ∪ s.filter P2) ∪ s.filter P3) ∪ s.filter P4 := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxs, h1 | h2 | h3 | h4⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; left; exact ⟨hxs, h1⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; right; exact ⟨hxs, h2⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; right; exact ⟨hxs, h3⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; right; exact ⟨hxs, h4⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((s.filter P1 ∪ s.filter P2) ∪ s.filter P3) (s.filter P4)
  have h3 := Finset.card_union_le (s.filter P1 ∪ s.filter P2) (s.filter P3)
  have h4 := Finset.card_union_le (s.filter P1) (s.filter P2)
  omega

private lemma card_filter_or5 {α : Type*} (s : Finset α) (P1 P2 P3 P4 P5 : α → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3] [DecidablePred P4] [DecidablePred P5]
    [DecidablePred (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x)] :
    (s.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x)).card ≤
    (s.filter P1).card + (s.filter P2).card + (s.filter P3).card +
    (s.filter P4).card + (s.filter P5).card := by
  have hsub : s.filter (fun x => P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x) ⊆
      (((s.filter P1 ∪ s.filter P2) ∪ s.filter P3) ∪ s.filter P4) ∪ s.filter P5 := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxs, h1 | h2 | h3 | h4 | h5⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; left; left; exact ⟨hxs, h1⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; left; right; exact ⟨hxs, h2⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; left; right; exact ⟨hxs, h3⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; left; right; exact ⟨hxs, h4⟩
    · simp only [Finset.mem_union, Finset.mem_filter]; right; exact ⟨hxs, h5⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (((s.filter P1 ∪ s.filter P2) ∪ s.filter P3) ∪ s.filter P4) (s.filter P5)
  have h3 := Finset.card_union_le ((s.filter P1 ∪ s.filter P2) ∪ s.filter P3) (s.filter P4)
  have h4 := Finset.card_union_le (s.filter P1 ∪ s.filter P2) (s.filter P3)
  have h5 := Finset.card_union_le (s.filter P1) (s.filter P2)
  omega

private lemma dot_le_one_of_cone {p q a b c : ℝ × ℝ} {ex ey α β : ℝ}
    (hunit : ex ^ 2 + ey ^ 2 = 1)
    (hqa : sqdist q a ≤ 1) (hpb : sqdist p b ≤ 1) (hpc : sqdist p c ≤ 1)
    (hba : sqdist b a = 1) (hca : sqdist c a = 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hex : ex = α * (b.1 - a.1) + β * (c.1 - a.1))
    (hey : ey = α * (b.2 - a.2) + β * (c.2 - a.2)) :
    (q.1 - p.1) * ex + (q.2 - p.2) * ey ≤ 1 := by
  unfold sqdist at hqa hpb hpc hba hca
  have h1 : 0 ≤ (p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2) := by
    have hid : (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2 =
        ((p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2) + ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) -
        2 * ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) := by ring
    nlinarith only [hid, hpb, hba, sq_nonneg (p.1 - a.1), sq_nonneg (p.2 - a.2)]
  have h2 : 0 ≤ (p.1 - a.1) * (c.1 - a.1) + (p.2 - a.2) * (c.2 - a.2) := by
    have hid : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 =
        ((p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2) + ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) -
        2 * ((p.1 - a.1) * (c.1 - a.1) + (p.2 - a.2) * (c.2 - a.2)) := by ring
    nlinarith only [hid, hpc, hca, sq_nonneg (p.1 - a.1), sq_nonneg (p.2 - a.2)]
  have h3 : 0 ≤ (p.1 - a.1) * ex + (p.2 - a.2) * ey := by
    rw [hex, hey]
    have hid : (p.1 - a.1) * (α * (b.1 - a.1) + β * (c.1 - a.1)) +
        (p.2 - a.2) * (α * (b.2 - a.2) + β * (c.2 - a.2)) =
        α * ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) +
        β * ((p.1 - a.1) * (c.1 - a.1) + (p.2 - a.2) * (c.2 - a.2)) := by ring
    rw [hid]
    nlinarith only [hα, hβ, h1, h2]
  have h4 : (q.1 - a.1) * ex + (q.2 - a.2) * ey ≤ 1 := by
    have hid : ((q.1 - a.1) ^ 2 + (q.2 - a.2) ^ 2) * (ex ^ 2 + ey ^ 2) -
        ((q.1 - a.1) * ex + (q.2 - a.2) * ey) ^ 2 =
        ((q.1 - a.1) * ey - (q.2 - a.2) * ex) ^ 2 := by ring
    have hcs : ((q.1 - a.1) * ex + (q.2 - a.2) * ey) ^ 2 ≤ 1 := by
      nlinarith only [hid, hunit, hqa, sq_nonneg ((q.1 - a.1) * ey - (q.2 - a.2) * ex)]
    nlinarith only [hcs]
  linarith

private lemma reuleaux_std_diam {p q : ℝ × ℝ}
    (hpA : sqdist p (0, 0) ≤ 1) (hpB : sqdist p (1, 0) ≤ 1)
    (hpC : sqdist p (1 / 2, Real.sqrt 3 / 2) ≤ 1)
    (hqA : sqdist q (0, 0) ≤ 1) (hqB : sqdist q (1, 0) ≤ 1)
    (hqC : sqdist q (1 / 2, Real.sqrt 3 / 2) ≤ 1) :
    sqdist p q ≤ 1 := by
  by_cases hpq : p = q
  · subst hpq
    simp [sqdist]
  have hpos : 0 < sqdist p q := by
    unfold sqdist
    by_contra hle
    push Not at hle
    have h1 : p.1 - q.1 = 0 := by nlinarith only [hle, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 - q.2 = 0 := by nlinarith only [hle, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    apply hpq
    ext <;> linarith
  set r := Real.sqrt (sqdist p q)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = sqdist p q := Real.sq_sqrt (le_of_lt hpos)
  set s3 := Real.sqrt 3
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hA : sqdist (1, 0) (0, 0) = 1 := by unfold sqdist; norm_num
  have hB : sqdist (1 / 2, s3 / 2) (0, 0) = 1 := by unfold sqdist; nlinarith only [hs3_sq]
  have hC : sqdist (1 / 2, s3 / 2) (1, 0) = 1 := by unfold sqdist; nlinarith only [hs3_sq]
  have hdir : ∀ (p' q' : ℝ × ℝ),
      sqdist p' (0, 0) ≤ 1 → sqdist p' (1, 0) ≤ 1 → sqdist p' (1 / 2, s3 / 2) ≤ 1 →
      sqdist q' (0, 0) ≤ 1 → sqdist q' (1, 0) ≤ 1 → sqdist q' (1 / 2, s3 / 2) ≤ 1 →
      sqdist p' q' = r ^ 2 → 0 ≤ q'.2 - p'.2 → r ≤ 1 := by
    intro p' q' hp'A hp'B hp'C hq'A hq'B hq'C hd' hdy
    set ex := (q'.1 - p'.1) / r
    set ey := (q'.2 - p'.2) / r
    have hunit : ex ^ 2 + ey ^ 2 = 1 := by
      dsimp only [ex, ey]
      have : (q'.1 - p'.1) ^ 2 + (q'.2 - p'.2) ^ 2 = r ^ 2 := by unfold sqdist at hd'; linarith
      field_simp
      linarith
    have hdot_eq : (q'.1 - p'.1) * ex + (q'.2 - p'.2) * ey = r := by
      dsimp only [ex, ey]
      have : (q'.1 - p'.1) ^ 2 + (q'.2 - p'.2) ^ 2 = r ^ 2 := by unfold sqdist at hd'; linarith
      field_simp
      linarith
    have hey_nn : 0 ≤ ey := div_nonneg hdy (le_of_lt hr_pos)
    by_cases h1 : ey ≤ s3 * ex
    · have hle := dot_le_one_of_cone (a := (0, 0)) (b := (1, 0)) (c := (1 / 2, s3 / 2))
        (α := ex - ey / s3) (β := 2 * ey / s3) hunit hq'A hp'B hp'C hA hB
        (by have : ey / s3 ≤ ex := (div_le_iff₀ hs3_pos).mpr (by linarith); linarith)
        (by positivity)
        (by field_simp; ring)
        (by field_simp; ring)
      linarith
    · by_cases h2 : ey ≤ -s3 * ex
      · have hle := dot_le_one_of_cone (a := (1, 0)) (b := (0, 0)) (c := (1 / 2, s3 / 2))
          (α := -ex - ey / s3) (β := 2 * ey / s3) hunit hq'B hp'A hp'C
          (by rw [sqdist_comm]; exact hA) hC
          (by have : ey / s3 ≤ -ex := (div_le_iff₀ hs3_pos).mpr (by linarith); linarith)
          (by positivity)
          (by field_simp; ring)
          (by field_simp; ring)
        linarith
      · have hle := dot_le_one_of_cone (a := (1 / 2, s3 / 2)) (b := (0, 0)) (c := (1, 0))
          (α := ey / s3 + ex) (β := ey / s3 - ex) (ex := -ex) (ey := -ey)
          (by nlinarith only [hunit]) hp'C hq'A hq'B
          (by rw [sqdist_comm]; exact hB) (by rw [sqdist_comm]; exact hC)
          (by have : -ex < ey / s3 := (lt_div_iff₀ hs3_pos).mpr (by linarith); linarith)
          (by have : ex < ey / s3 := (lt_div_iff₀ hs3_pos).mpr (by linarith); linarith)
          (by field_simp; ring)
          (by field_simp; ring)
        have hneg : (p'.1 - q'.1) * (-ex) + (p'.2 - q'.2) * (-ey) = r := by linarith
        linarith
  have hr_le : r ≤ 1 := by
    rcases le_or_gt p.2 q.2 with h | h
    · exact hdir p q hpA hpB hpC hqA hqB hqC hr_sq.symm (by linarith)
    · exact hdir q p hqA hqB hqC hpA hpB hpC (by rw [sqdist_comm, hr_sq]) (by linarith)
  nlinarith only [hr_pos, hr_le, hr_sq]

private noncomputable def reuleaux (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {z | sqdist z c ≤ 1 ∧
       sqdist z (c.1 + Real.cos θ, c.2 + Real.sin θ) ≤ 1 ∧
       sqdist z (c.1 + Real.cos (θ + Real.pi / 3), c.2 + Real.sin (θ + Real.pi / 3)) ≤ 1}

private lemma reuleaux_center_mem (c : ℝ × ℝ) (θ : ℝ) : c ∈ reuleaux c θ := by
  refine ⟨by simp [sqdist], ?_, ?_⟩
  · unfold sqdist
    have hsc := Real.sin_sq_add_cos_sq θ
    have hid : (c.1 - (c.1 + Real.cos θ)) ^ 2 + (c.2 - (c.2 + Real.sin θ)) ^ 2 =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    linarith [hid, hsc]
  · unfold sqdist
    have hsc := Real.sin_sq_add_cos_sq (θ + Real.pi / 3)
    have hid : (c.1 - (c.1 + Real.cos (θ + Real.pi / 3))) ^ 2 +
        (c.2 - (c.2 + Real.sin (θ + Real.pi / 3))) ^ 2 =
        Real.sin (θ + Real.pi / 3) ^ 2 + Real.cos (θ + Real.pi / 3) ^ 2 := by ring
    linarith [hid, hsc]

private lemma reuleaux_diam_le_one (c : ℝ × ℝ) (θ : ℝ) {p q : ℝ × ℝ}
    (hp : p ∈ reuleaux c θ) (hq : q ∈ reuleaux c θ) : sqdist p q ≤ 1 := by
  let rot : ℝ × ℝ → ℝ × ℝ := fun z =>
    ((z.1 - c.1) * Real.cos θ + (z.2 - c.2) * Real.sin θ,
     -(z.1 - c.1) * Real.sin θ + (z.2 - c.2) * Real.cos θ)
  have hsc := Real.sin_sq_add_cos_sq θ
  have hrot_dist : ∀ x y : ℝ × ℝ, sqdist (rot x) (rot y) = sqdist x y := by
    intro x y
    unfold sqdist rot
    have hid :
        ((x.1 - c.1) * Real.cos θ + (x.2 - c.2) * Real.sin θ -
          ((y.1 - c.1) * Real.cos θ + (y.2 - c.2) * Real.sin θ)) ^ 2 +
        (-(x.1 - c.1) * Real.sin θ + (x.2 - c.2) * Real.cos θ -
          (-(y.1 - c.1) * Real.sin θ + (y.2 - c.2) * Real.cos θ)) ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
    rw [hid, hsc, one_mul]
  have hrot_c : rot c = (0, 0) := by simp [rot]
  have hrot_1 : rot (c.1 + Real.cos θ, c.2 + Real.sin θ) = (1, 0) := by
    ext
    · simp only [rot, add_sub_cancel_left]
      have hid : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ =
          Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      rw [hid, hsc]
    · simp only [rot, add_sub_cancel_left]; ring
  have hrot_2 :
      rot (c.1 + Real.cos (θ + Real.pi / 3), c.2 + Real.sin (θ + Real.pi / 3)) =
      (1 / 2, Real.sqrt 3 / 2) := by
    ext
    · simp only [rot, add_sub_cancel_left]
      rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hid :
          (Real.cos θ * (1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) * Real.cos θ +
          (Real.sin θ * (1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) * Real.sin θ =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (1 / 2) := by ring
      rw [hid, hsc, one_mul]
    · simp only [rot, add_sub_cancel_left]
      rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hid :
          -(Real.cos θ * (1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) * Real.sin θ +
          (Real.sin θ * (1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) * Real.cos θ =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (Real.sqrt 3 / 2) := by ring
      rw [hid, hsc, one_mul]
  rw [← hrot_dist p q]
  refine reuleaux_std_diam ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hrot_c, hrot_dist]; exact hp.1
  · rw [← hrot_1, hrot_dist]; exact hp.2.1
  · rw [← hrot_2, hrot_dist]; exact hp.2.2
  · rw [← hrot_c, hrot_dist]; exact hq.1
  · rw [← hrot_1, hrot_dist]; exact hq.2.1
  · rw [← hrot_2, hrot_dist]; exact hq.2.2

private lemma refl_reuleaux (c : ℝ × ℝ) (θ : ℝ) (z : ℝ × ℝ) :
    (z.1, -z.2) ∈ reuleaux (c.1, -c.2) (-θ - Real.pi / 3) ↔ z ∈ reuleaux c θ := by
  have hc1 : Real.cos (-θ - Real.pi / 3) = Real.cos (θ + Real.pi / 3) := by
    have : -θ - Real.pi / 3 = -(θ + Real.pi / 3) := by ring
    rw [this, Real.cos_neg]
  have hs1 : Real.sin (-θ - Real.pi / 3) = -Real.sin (θ + Real.pi / 3) := by
    have : -θ - Real.pi / 3 = -(θ + Real.pi / 3) := by ring
    rw [this, Real.sin_neg]
  have hc2 : Real.cos (-θ - Real.pi / 3 + Real.pi / 3) = Real.cos θ := by
    have : -θ - Real.pi / 3 + Real.pi / 3 = -θ := by ring
    rw [this, Real.cos_neg]
  have hs2 : Real.sin (-θ - Real.pi / 3 + Real.pi / 3) = -Real.sin θ := by
    have : -θ - Real.pi / 3 + Real.pi / 3 = -θ := by ring
    rw [this, Real.sin_neg]
  simp only [reuleaux, Set.mem_ofPred_eq, sqdist, hc1, hs1, hc2, hs2]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma trans_reuleaux_u (d θ : ℝ) (p : ℝ × ℝ) :
    p ∈ reuleaux (-d / 2, 0) θ ↔ (p.1 + d / 2, p.2) ∈ reuleaux (0, 0) θ := by
  simp only [reuleaux, Set.mem_ofPred_eq, sqdist]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma flipx_reuleaux_v (d θ : ℝ) (p : ℝ × ℝ) :
    (-p.1 + d / 2, p.2) ∈ reuleaux (0, 0) θ ↔
    p ∈ reuleaux (d / 2, 0) (2 * Real.pi / 3 - θ) := by
  have hc1 : Real.cos (2 * Real.pi / 3 - θ) = -Real.cos (θ + Real.pi / 3) := by
    have : 2 * Real.pi / 3 - θ = Real.pi - (θ + Real.pi / 3) := by ring
    rw [this, Real.cos_pi_sub]
  have hs1 : Real.sin (2 * Real.pi / 3 - θ) = Real.sin (θ + Real.pi / 3) := by
    have : 2 * Real.pi / 3 - θ = Real.pi - (θ + Real.pi / 3) := by ring
    rw [this, Real.sin_pi_sub]
  have hc2 : Real.cos (2 * Real.pi / 3 - θ + Real.pi / 3) = -Real.cos θ := by
    have : 2 * Real.pi / 3 - θ + Real.pi / 3 = Real.pi - θ := by ring
    rw [this, Real.cos_pi_sub]
  have hs2 : Real.sin (2 * Real.pi / 3 - θ + Real.pi / 3) = Real.sin θ := by
    have : 2 * Real.pi / 3 - θ + Real.pi / 3 = Real.pi - θ := by ring
    rw [this, Real.sin_pi_sub]
  simp only [reuleaux, Set.mem_ofPred_eq, sqdist, hc1, hs1, hc2, hs2]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma sin_pi_div_six_mul_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r / 2 ≤ Real.sin (Real.pi / 6 * r) := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := strictConcaveOn_sin_Icc.concaveOn
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_refl 0, le_of_lt Real.pi_pos⟩
  have h6mem : Real.pi / 6 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := hconc.2 h0mem h6mem (by linarith : 0 ≤ 1 - r) hr0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_six] at h
  have : r * (Real.pi / 6) = Real.pi / 6 * r := mul_comm _ _
  rw [this] at h
  linarith

private lemma cos_ge_half_of_abs_le {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ : |φ| ≤ Real.pi / 2 - Real.pi / 6 * r) :
    r / 2 ≤ Real.cos φ := by
  have h1 : r / 2 ≤ Real.sin (Real.pi / 6 * r) := sin_pi_div_six_mul_ge hr0 hr1
  have h2 : Real.sin (Real.pi / 6 * r) = Real.cos (Real.pi / 2 - Real.pi / 6 * r) := by
    rw [Real.cos_pi_div_two_sub]
  have h3 : Real.cos (Real.pi / 2 - Real.pi / 6 * r) ≤ Real.cos |φ| := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hφ
    · exact ⟨abs_nonneg φ, by nlinarith only [hφ, hr0, Real.pi_pos]⟩
    · exact ⟨by nlinarith only [hr1, Real.pi_pos], by nlinarith only [hr0, Real.pi_pos]⟩
  rw [Real.cos_abs] at h3
  linarith

private lemma exists_angle_polar (dx dy : ℝ) :
    ∃ α : ℝ, dx = Real.sqrt (dx ^ 2 + dy ^ 2) * Real.cos α ∧
      dy = Real.sqrt (dx ^ 2 + dy ^ 2) * Real.sin α := by
  let z : ℂ := ⟨dx, dy⟩
  refine ⟨z.arg, ?_, ?_⟩
  · by_cases hz : z = 0
    · have hx : dx = 0 := congr_arg Complex.re hz
      have hy : dy = 0 := congr_arg Complex.im hz
      simp [hx, hy]
    · have hnorm : ‖z‖ = Real.sqrt (dx ^ 2 + dy ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [z, sq]
      have hre : z.re = dx := rfl
      have := Complex.norm_mul_cos_arg z
      rw [hnorm, hre] at this
      exact this.symm
  · by_cases hz : z = 0
    · have hx : dx = 0 := congr_arg Complex.re hz
      have hy : dy = 0 := congr_arg Complex.im hz
      simp [hx, hy]
    · have hnorm : ‖z‖ = Real.sqrt (dx ^ 2 + dy ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [z, sq]
      have him : z.im = dy := rfl
      have := Complex.norm_mul_sin_arg z
      rw [hnorm, him] at this
      exact this.symm

private lemma count_reuleaux_hits (v u : ℝ × ℝ) (huv : sqdist u v ≤ 1) (M : ℕ) (hM : 1 ≤ M) :
    ((M : ℝ) * (2 - edist u v) / 6 - 1) ≤
      ((Finset.univ.filter (fun j : Fin M =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M : ℝ)))).card : ℝ) := by
  obtain ⟨α, hdx, hdy⟩ := exists_angle_polar (u.1 - v.1) (u.2 - v.2)
  set r := edist u v
  have hr_eq : r = Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := rfl
  have hr0 : 0 ≤ r := edist_nonneg u v
  have hr1 : r ≤ 1 := edist_le_one_of_sqdist huv
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set A : ℝ := α - (Real.pi / 2 - Real.pi / 6 * r)
  set B : ℝ := α + (Real.pi / 2 - Real.pi / 6 * r) - Real.pi / 3
  have hBA : B - A = Real.pi / 3 * (2 - r) := by dsimp only [A, B]; ring
  set lo : ℤ := ⌈(M : ℝ) * A / (2 * Real.pi)⌉
  set hi : ℤ := ⌊(M : ℝ) * B / (2 * Real.pi)⌋
  have hhi_sub_lo : hi - lo < (M : ℤ) := by
    have h1 : (hi : ℝ) ≤ (M : ℝ) * B / (2 * Real.pi) := Int.floor_le _
    have h2 : (M : ℝ) * A / (2 * Real.pi) ≤ (lo : ℝ) := Int.le_ceil _
    have hdiff : (hi : ℝ) - (lo : ℝ) ≤ (M : ℝ) * (B - A) / (2 * Real.pi) := by
      have : (M : ℝ) * B / (2 * Real.pi) - (M : ℝ) * A / (2 * Real.pi) =
          (M : ℝ) * (B - A) / (2 * Real.pi) := by ring
      linarith
    have hlt : (M : ℝ) * (B - A) / (2 * Real.pi) < (M : ℝ) := by
      rw [hBA]
      have : (M : ℝ) * (Real.pi / 3 * (2 - r)) / (2 * Real.pi) = (M : ℝ) * (2 - r) / 6 := by
        field_simp
        ring
      rw [this]
      nlinarith only [hr0, hMpos]
    have hreal : ((hi - lo : ℤ) : ℝ) < (M : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  set Zset := Finset.Icc lo hi
  have hM_int_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
  have hmem_reul : ∀ z ∈ Zset,
      u ∈ reuleaux v (2 * Real.pi * ((z % (M : ℤ)).toNat : ℝ) / (M : ℝ)) := by
    intro z hz
    rcases Finset.mem_Icc.mp hz with ⟨hz1, hz2⟩
    have hlo_le : (M : ℝ) * A / (2 * Real.pi) ≤ (z : ℝ) :=
      le_trans (Int.le_ceil _) (by exact_mod_cast hz1)
    have hhi_ge : (z : ℝ) ≤ (M : ℝ) * B / (2 * Real.pi) :=
      le_trans (by exact_mod_cast hz2) (Int.floor_le _)
    set θ := 2 * Real.pi * (z : ℝ) / (M : ℝ)
    have hθ_ge : A ≤ θ := by
      dsimp only [θ]
      have h1 : (M : ℝ) * A ≤ (z : ℝ) * (2 * Real.pi) := (div_le_iff₀ (by positivity)).mp hlo_le
      rw [le_div_iff₀ hMpos]
      linarith
    have hθ_le : θ ≤ B := by
      dsimp only [θ]
      have h1 : (z : ℝ) * (2 * Real.pi) ≤ (M : ℝ) * B := (le_div_iff₀ (by positivity)).mp hhi_ge
      rw [div_le_iff₀ hMpos]
      linarith
    set q : ℤ := z / (M : ℤ)
    set rem : ℤ := z % (M : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (ne_of_gt hM_int_pos)
    have hdiv_mod : (M : ℤ) * q + rem = z := Int.mul_ediv_add_emod z (M : ℤ)
    have hrem_real : ((rem.toNat : ℕ) : ℝ) = (rem : ℝ) := by
      have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      exact_mod_cast this
    set θ' := 2 * Real.pi * ((rem.toNat : ℕ) : ℝ) / (M : ℝ)
    have hshift : θ = θ' + (q : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, θ']
      rw [hrem_real]
      have hzr : (z : ℝ) = (M : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv_mod.symm
      rw [hzr]
      field_simp
      ring
    have hcos1 : Real.cos θ' = Real.cos θ := by
      rw [hshift, Real.cos_add_int_mul_two_pi]
    have hsin1 : Real.sin θ' = Real.sin θ := by
      rw [hshift, Real.sin_add_int_mul_two_pi]
    have hcos2 : Real.cos (θ' + Real.pi / 3) = Real.cos (θ + Real.pi / 3) := by
      have : θ + Real.pi / 3 = (θ' + Real.pi / 3) + (q : ℝ) * (2 * Real.pi) := by linarith
      rw [this, Real.cos_add_int_mul_two_pi]
    have hsin2 : Real.sin (θ' + Real.pi / 3) = Real.sin (θ + Real.pi / 3) := by
      have : θ + Real.pi / 3 = (θ' + Real.pi / 3) + (q : ℝ) * (2 * Real.pi) := by linarith
      rw [this, Real.sin_add_int_mul_two_pi]
    refine ⟨huv, ?_, ?_⟩
    · rw [hcos1, hsin1]
      unfold sqdist
      have hsc := Real.sin_sq_add_cos_sq θ
      have hsub1 : u.1 - (v.1 + Real.cos θ) = (u.1 - v.1) - Real.cos θ := by ring
      have hsub2 : u.2 - (v.2 + Real.sin θ) = (u.2 - v.2) - Real.sin θ := by ring
      have hdx' : u.1 - v.1 = r * Real.cos α := by rw [hr_eq]; exact hdx
      have hdy' : u.2 - v.2 = r * Real.sin α := by rw [hr_eq]; exact hdy
      rw [hsub1, hsub2, hdx', hdy']
      have hdot : Real.cos α * Real.cos θ + Real.sin α * Real.sin θ = Real.cos (α - θ) :=
        (Real.cos_sub α θ).symm
      have hcos_lb : r / 2 ≤ Real.cos (α - θ) := by
        apply cos_ge_half_of_abs_le hr0 hr1
        rw [abs_le]
        constructor <;> dsimp only [A, B] at hθ_ge hθ_le <;> linarith
      have hexp :
          (r * Real.cos α - Real.cos θ) ^ 2 + (r * Real.sin α - Real.sin θ) ^ 2 =
          r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) + (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
          2 * r * (Real.cos α * Real.cos θ + Real.sin α * Real.sin θ) := by ring
      rw [hexp, Real.sin_sq_add_cos_sq α, hsc, hdot]
      nlinarith only [hr0, hcos_lb]
    · change sqdist u (v.1 + Real.cos (θ' + Real.pi / 3),
        v.2 + Real.sin (θ' + Real.pi / 3)) ≤ 1
      rw [hcos2, hsin2]
      unfold sqdist
      have hsc := Real.sin_sq_add_cos_sq (θ + Real.pi / 3)
      have hsub1 : u.1 - (v.1 + Real.cos (θ + Real.pi / 3)) =
          (u.1 - v.1) - Real.cos (θ + Real.pi / 3) := by ring
      have hsub2 : u.2 - (v.2 + Real.sin (θ + Real.pi / 3)) =
          (u.2 - v.2) - Real.sin (θ + Real.pi / 3) := by ring
      have hdx' : u.1 - v.1 = r * Real.cos α := by rw [hr_eq]; exact hdx
      have hdy' : u.2 - v.2 = r * Real.sin α := by rw [hr_eq]; exact hdy
      rw [hsub1, hsub2, hdx', hdy']
      have hdot : Real.cos α * Real.cos (θ + Real.pi / 3) +
          Real.sin α * Real.sin (θ + Real.pi / 3) = Real.cos (α - (θ + Real.pi / 3)) :=
        (Real.cos_sub α (θ + Real.pi / 3)).symm
      have hcos_lb : r / 2 ≤ Real.cos (α - (θ + Real.pi / 3)) := by
        apply cos_ge_half_of_abs_le hr0 hr1
        rw [abs_le]
        constructor <;> dsimp only [A, B] at hθ_ge hθ_le <;> linarith
      have hexp :
          (r * Real.cos α - Real.cos (θ + Real.pi / 3)) ^ 2 +
          (r * Real.sin α - Real.sin (θ + Real.pi / 3)) ^ 2 =
          r ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) +
          (Real.sin (θ + Real.pi / 3) ^ 2 + Real.cos (θ + Real.pi / 3) ^ 2) -
          2 * r * (Real.cos α * Real.cos (θ + Real.pi / 3) +
            Real.sin α * Real.sin (θ + Real.pi / 3)) := by ring
      rw [hexp, Real.sin_sq_add_cos_sq α, hsc, hdot]
      nlinarith only [hr0, hcos_lb]
  let f : ℤ → Fin M := fun z =>
    ⟨(z % (M : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos z hM_int_pos
      have h2 := Int.emod_nonneg z (ne_of_gt hM_int_pos)
      omega⟩
  have hcard_le : Zset.card ≤
      (Finset.univ.filter (fun j : Fin M =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M : ℝ)))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_reul z hz⟩
    · intro z₁ hz₁ z₂ hz₂ hfeq
      have hmod : z₁ % (M : ℤ) = z₂ % (M : ℤ) := by
        have hval : (z₁ % (M : ℤ)).toNat = (z₂ % (M : ℤ)).toNat := congr_arg Fin.val hfeq
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg z₁ (ne_of_gt hM_int_pos))
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg z₂ (ne_of_gt hM_int_pos))
        omega
      rcases Finset.mem_Icc.mp hz₁ with ⟨ha1, hb1⟩
      rcases Finset.mem_Icc.mp hz₂ with ⟨ha2, hb2⟩
      have hdm1 : (M : ℤ) * (z₁ / (M : ℤ)) + z₁ % (M : ℤ) = z₁ :=
        Int.mul_ediv_add_emod z₁ (M : ℤ)
      have hdm2 : (M : ℤ) * (z₂ / (M : ℤ)) + z₂ % (M : ℤ) = z₂ :=
        Int.mul_ediv_add_emod z₂ (M : ℤ)
      set t : ℤ := z₁ / (M : ℤ) - z₂ / (M : ℤ)
      have ht : z₁ - z₂ = (M : ℤ) * t := by dsimp only [t]; linarith
      have hlt1 : z₁ - z₂ < (M : ℤ) := by omega
      have hgt1 : -(M : ℤ) < z₁ - z₂ := by omega
      have ht0 : t = 0 := by nlinarith only [ht, hlt1, hgt1, hM_int_pos]
      rw [ht0, mul_zero] at ht
      omega
  have hZcard : (M : ℝ) * (2 - r) / 6 - 1 ≤ (Zset.card : ℝ) := by
    have h1 : (hi : ℝ) > (M : ℝ) * B / (2 * Real.pi) - 1 := Int.sub_one_lt_floor _
    have h2 : (lo : ℝ) < (M : ℝ) * A / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hdiff : (M : ℝ) * (2 - r) / 6 - 1 ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      have : (M : ℝ) * B / (2 * Real.pi) - (M : ℝ) * A / (2 * Real.pi) =
          (M : ℝ) * (2 - r) / 6 := by
        rw [← sub_div, ← mul_sub, hBA]
        field_simp
        ring
      linarith
    by_cases hle : lo ≤ hi
    · have hcard_eq : (Zset.card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
        have hnat : (Zset.card : ℤ) = hi + 1 - lo := by
          dsimp only [Zset]
          rw [Int.card_Icc]
          exact Int.toNat_of_nonneg (by omega)
        have hreal : (Zset.card : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal
        linarith
      linarith
    · have hlt : (hi : ℝ) - (lo : ℝ) + 1 ≤ 0 := by
        have : hi + 1 ≤ lo := by omega
        have : (hi : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast this
        linarith
      have hnn : (0 : ℝ) ≤ (Zset.card : ℝ) := Nat.cast_nonneg _
      linarith
  exact le_trans hZcard (by exact_mod_cast hcard_le)

private lemma radius12_bound {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k) (v : ℝ × ℝ) :
    ∑ u ∈ V.filter (fun u => sqdist u v ≤ 1), (2 - edist u v) ≤ 6 * (k : ℝ) := by
  set D := V.filter (fun u => sqdist u v ≤ 1)
  by_contra hgt
  push Not at hgt
  set gap : ℝ := (∑ u ∈ D, (2 - edist u v)) - 6 * (k : ℝ)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((6 * (D.card : ℝ)) / gap)
  set M' := max 1 M
  have hM1 : 1 ≤ M' := le_max_left 1 M
  have hM'_gt : 6 * (D.card : ℝ) / gap < (M' : ℝ) :=
    lt_of_lt_of_le hM_gt (by exact_mod_cast le_max_right 1 M)
  have hsum_lb :
      (M' : ℝ) * (∑ u ∈ D, (2 - edist u v)) / 6 - (D.card : ℝ) ≤
      ∑ u ∈ D, ((Finset.univ.filter (fun j : Fin M' =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card : ℝ) := by
    have hlhs : (M' : ℝ) * (∑ u ∈ D, (2 - edist u v)) / 6 - (D.card : ℝ) =
        ∑ u ∈ D, ((M' : ℝ) * (2 - edist u v) / 6 - 1) := by
      symm
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hlhs]
    refine Finset.sum_le_sum fun u hu => ?_
    exact count_reuleaux_hits v u (Finset.mem_filter.mp hu).2 M' hM1
  have hswap :
      ∑ u ∈ D, ((Finset.univ.filter (fun j : Fin M' =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card : ℝ) =
      ∑ j : Fin M', ((D.filter (fun u =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card : ℝ) := by
    have hnat :
        ∑ u ∈ D, (Finset.univ.filter (fun j : Fin M' =>
          u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card =
        ∑ j : Fin M', (D.filter (fun u =>
          u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hsum_ub :
      ∑ j : Fin M', ((D.filter (fun u =>
        u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card : ℝ) ≤
      (M' : ℝ) * (k : ℝ) := by
    calc
      ∑ j : Fin M', ((D.filter (fun u =>
          u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))).card : ℝ)
          ≤ ∑ _j : Fin M', (k : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsub : D.filter (fun u => u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ))) ⊆
            V.filter (fun u => u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ))) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ V)
        have hle1 := Finset.card_le_card hsub
        have hle2 := clique_card_le_of_diam_le_one hV
          (fun u => u ∈ reuleaux v (2 * Real.pi * (j.val : ℝ) / (M' : ℝ)))
          (fun a b ha hb => reuleaux_diam_le_one v _ ha hb)
        exact_mod_cast le_trans hle1 hle2
      _ = (M' : ℝ) * (k : ℝ) := by simp
  have hcomb : (M' : ℝ) * (∑ u ∈ D, (2 - edist u v)) / 6 - (D.card : ℝ) ≤ (M' : ℝ) * (k : ℝ) :=
    le_trans hsum_lb (hswap ▸ hsum_ub)
  have hmul : 6 * (D.card : ℝ) < (M' : ℝ) * gap := (div_lt_iff₀ hgap).mp hM'_gt
  dsimp only [gap] at hmul
  linarith

private lemma radius12_deg_bound {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k) (v : ℝ × ℝ) :
    ∑ u ∈ V.filter (fun u => Adj u v), (2 - edist u v) ≤ 6 * (k : ℝ) := by
  have hsub : V.filter (fun u => Adj u v) ⊆ V.filter (fun u => sqdist u v ≤ 1) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huV, _, hsq⟩
    exact Finset.mem_filter.mpr ⟨huV, hsq⟩
  have hle : ∑ u ∈ V.filter (fun u => Adj u v), (2 - edist u v) ≤
      ∑ u ∈ V.filter (fun u => sqdist u v ≤ 1), (2 - edist u v) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => ?_
    have h1 := edist_le_one_of_sqdist (Finset.mem_filter.mp hu).2
    linarith
  exact le_trans hle (radius12_bound hV v)

private lemma deg_close_bound {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k) (v : ℝ × ℝ) :
    (degree V v : ℝ) + ((V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)).card : ℝ) / 2 ≤
      6 * (k : ℝ) := by
  set N := V.filter (fun u => Adj u v)
  set Nc := V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)
  have hNc_eq : Nc = N.filter (fun u => sqdist u v ≤ 1 / 4) := by
    ext u
    simp [Nc, N, and_assoc]
  have h1 : (N.card : ℝ) + (Nc.card : ℝ) / 2 ≤ ∑ u ∈ N, (2 - edist u v) := by
    have hlhs : (N.card : ℝ) + (Nc.card : ℝ) / 2 =
        ∑ u ∈ N, (1 + if sqdist u v ≤ 1 / 4 then (1 / 2 : ℝ) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
        ← hNc_eq, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hlhs]
    refine Finset.sum_le_sum fun u hu => ?_
    have hsq : sqdist u v ≤ 1 := (Finset.mem_filter.mp hu).2.2
    have hed : edist u v ≤ 1 := edist_le_one_of_sqdist hsq
    split_ifs with hc
    · have hed2 : edist u v ≤ 1 / 2 := by
        unfold edist
        have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
        exact Real.sqrt_le_sqrt hc
      linarith
    · linarith
  have hdeg : (degree V v : ℝ) = (N.card : ℝ) := rfl
  rw [hdeg]
  exact le_trans h1 (radius12_deg_bound hV v)

private lemma ruv_top_diam {d h : ℝ} (hd0 : 1 / 2 ≤ d)
    (hh_pos : 0 < h) (hh_sq : h ^ 2 = 1 - (1 + d) ^ 2 / 4)
    {p q : ℝ × ℝ}
    (hp_y : 0 ≤ p.2) (hp_u : sqdist p (-d / 2, 0) ≤ 1) (hp_v : sqdist p (d / 2, 0) ≤ 1)
    (hp_w4 : sqdist p (-1 / 2, h) ≤ 1) (hp_w4p : sqdist p (1 / 2, h) ≤ 1)
    (hq_y : 0 ≤ q.2) (hq_u : sqdist q (-d / 2, 0) ≤ 1) (hq_v : sqdist q (d / 2, 0) ≤ 1)
    (hq_w4 : sqdist q (-1 / 2, h) ≤ 1) (hq_w4p : sqdist q (1 / 2, h) ≤ 1) :
    sqdist p q ≤ 1 := by
  by_cases hpq : p = q
  · subst hpq; simp [sqdist]
  have hpos : 0 < sqdist p q := by
    unfold sqdist
    by_contra hle
    push Not at hle
    have h1 : p.1 - q.1 = 0 := by nlinarith only [hle, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 - q.2 = 0 := by nlinarith only [hle, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    apply hpq; ext <;> linarith
  set r := Real.sqrt (sqdist p q)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = sqdist p q := Real.sq_sqrt (le_of_lt hpos)
  have hu_w4p : sqdist (1 / 2, h) (-d / 2, 0) = 1 := by
    unfold sqdist
    have hid : (1 / 2 - -d / 2) ^ 2 + (h - 0) ^ 2 = (1 + d) ^ 2 / 4 + h ^ 2 := by ring
    linarith [hid, hh_sq]
  have hv_w4 : sqdist (-1 / 2, h) (d / 2, 0) = 1 := by
    unfold sqdist
    have hid : (-1 / 2 - d / 2) ^ 2 + (h - 0) ^ 2 = (1 + d) ^ 2 / 4 + h ^ 2 := by ring
    linarith [hid, hh_sq]
  have hw4_w4p : sqdist (1 / 2, h) (-1 / 2, h) = 1 := by unfold sqdist; norm_num
  have hdp_pos : 0 < (1 + d) / 2 := by linarith
  have hdir : ∀ (p' q' : ℝ × ℝ),
      0 ≤ p'.2 → sqdist p' (-d / 2, 0) ≤ 1 → sqdist p' (d / 2, 0) ≤ 1 →
      sqdist p' (-1 / 2, h) ≤ 1 → sqdist p' (1 / 2, h) ≤ 1 →
      0 ≤ q'.2 → sqdist q' (-d / 2, 0) ≤ 1 → sqdist q' (d / 2, 0) ≤ 1 →
      sqdist q' (-1 / 2, h) ≤ 1 → sqdist q' (1 / 2, h) ≤ 1 →
      sqdist p' q' = r ^ 2 → 0 ≤ q'.2 - p'.2 → r ≤ 1 := by
    intro p' q' hp'y _ _ hp'w4 hp'w4p _ hq'u hq'v hq'w4 hq'w4p hd' hdy
    set ex := (q'.1 - p'.1) / r
    set ey := (q'.2 - p'.2) / r
    have hunit : ex ^ 2 + ey ^ 2 = 1 := by
      dsimp only [ex, ey]
      have : (q'.1 - p'.1) ^ 2 + (q'.2 - p'.2) ^ 2 = r ^ 2 := by unfold sqdist at hd'; linarith
      field_simp; linarith
    have hdot_eq : (q'.1 - p'.1) * ex + (q'.2 - p'.2) * ey = r := by
      dsimp only [ex, ey]
      have : (q'.1 - p'.1) ^ 2 + (q'.2 - p'.2) ^ 2 = r ^ 2 := by unfold sqdist at hd'; linarith
      field_simp; linarith
    have hey_nn : 0 ≤ ey := div_nonneg hdy (le_of_lt hr_pos)
    by_cases hright : 0 ≤ ex
    · by_cases hsteep : h * ex ≤ ((1 + d) / 2) * ey
      · have hα : 0 ≤ ex / ((1 + d) / 2) := div_nonneg hright (le_of_lt hdp_pos)
        have hβ : 0 ≤ ey - h * (ex / ((1 + d) / 2)) := by
          have : h * (ex / ((1 + d) / 2)) = h * ex / ((1 + d) / 2) := by ring
          rw [this]
          have : h * ex / ((1 + d) / 2) ≤ ey := (div_le_iff₀ hdp_pos).mpr (by linarith)
          linarith
        have hp_w4p_dot :
            0 ≤ (p'.1 - (-d / 2)) * (1 / 2 - (-d / 2)) + (p'.2 - 0) * (h - 0) := by
          unfold sqdist at hp'w4p hu_w4p
          have hid : (p'.1 - 1 / 2) ^ 2 + (p'.2 - h) ^ 2 =
              (p'.1 - (-d / 2)) ^ 2 + p'.2 ^ 2 + ((1 / 2 - (-d / 2)) ^ 2 + (h - 0) ^ 2) -
              2 * ((p'.1 - (-d / 2)) * (1 / 2 - (-d / 2)) + (p'.2 - 0) * (h - 0)) := by ring
          nlinarith only [hid, hp'w4p, hu_w4p, sq_nonneg (p'.1 - (-d / 2)), sq_nonneg p'.2]
        have hp_dot : 0 ≤ (p'.1 - (-d / 2)) * ex + (p'.2 - 0) * ey := by
          have hdecomp :
              (p'.1 - (-d / 2)) * ex + (p'.2 - 0) * ey =
              (ex / ((1 + d) / 2)) *
                ((p'.1 - (-d / 2)) * (1 / 2 - (-d / 2)) + (p'.2 - 0) * (h - 0)) +
              (ey - h * (ex / ((1 + d) / 2))) * p'.2 := by
            field_simp; ring
          rw [hdecomp]
          nlinarith only [hα, hβ, hp_w4p_dot, hp'y]
        have hq_dot : (q'.1 - (-d / 2)) * ex + (q'.2 - 0) * ey ≤ 1 := by
          unfold sqdist at hq'u
          have hid : ((q'.1 - (-d / 2)) ^ 2 + (q'.2 - 0) ^ 2) * (ex ^ 2 + ey ^ 2) -
              ((q'.1 - (-d / 2)) * ex + (q'.2 - 0) * ey) ^ 2 =
              ((q'.1 - (-d / 2)) * ey - (q'.2 - 0) * ex) ^ 2 := by ring
          have hcs : ((q'.1 - (-d / 2)) * ex + (q'.2 - 0) * ey) ^ 2 ≤ 1 := by
            nlinarith only [hid, hunit, hq'u, sq_nonneg ((q'.1 - (-d / 2)) * ey - (q'.2 - 0) * ex)]
          nlinarith only [hcs]
        linarith
      · have hle := dot_le_one_of_cone (a := (1 / 2, h)) (b := (-1 / 2, h)) (c := (-d / 2, 0))
          (ex := -ex) (ey := -ey) (α := ex - ((1 + d) / 2) * (ey / h)) (β := ey / h)
          (by nlinarith only [hunit]) hp'w4p hq'w4 hq'u
          (by rw [sqdist_comm]; exact hw4_w4p) (by rw [sqdist_comm]; exact hu_w4p)
          (by
            have : ((1 + d) / 2) * (ey / h) = ((1 + d) / 2) * ey / h := by ring
            rw [this]
            have : ((1 + d) / 2) * ey / h < ex := (div_lt_iff₀ hh_pos).mpr (by linarith)
            linarith)
          (div_nonneg hey_nn (le_of_lt hh_pos))
          (by field_simp; ring)
          (by field_simp; ring)
        have hneg : (p'.1 - q'.1) * (-ex) + (p'.2 - q'.2) * (-ey) = r := by linarith
        linarith
    · by_cases hsteep : h * (-ex) ≤ ((1 + d) / 2) * ey
      · have hα : 0 ≤ (-ex) / ((1 + d) / 2) := div_nonneg (by linarith) (le_of_lt hdp_pos)
        have hβ : 0 ≤ ey - h * ((-ex) / ((1 + d) / 2)) := by
          have : h * ((-ex) / ((1 + d) / 2)) = h * (-ex) / ((1 + d) / 2) := by ring
          rw [this]
          have : h * (-ex) / ((1 + d) / 2) ≤ ey := (div_le_iff₀ hdp_pos).mpr (by linarith)
          linarith
        have hp_w4_dot :
            0 ≤ (p'.1 - d / 2) * (-1 / 2 - d / 2) + (p'.2 - 0) * (h - 0) := by
          unfold sqdist at hp'w4 hv_w4
          have hid : (p'.1 - (-1 / 2)) ^ 2 + (p'.2 - h) ^ 2 =
              (p'.1 - d / 2) ^ 2 + p'.2 ^ 2 + ((-1 / 2 - d / 2) ^ 2 + (h - 0) ^ 2) -
              2 * ((p'.1 - d / 2) * (-1 / 2 - d / 2) + (p'.2 - 0) * (h - 0)) := by ring
          nlinarith only [hid, hp'w4, hv_w4, sq_nonneg (p'.1 - d / 2), sq_nonneg p'.2]
        have hp_dot : 0 ≤ (p'.1 - d / 2) * ex + (p'.2 - 0) * ey := by
          have hdecomp :
              (p'.1 - d / 2) * ex + (p'.2 - 0) * ey =
              ((-ex) / ((1 + d) / 2)) *
                ((p'.1 - d / 2) * (-1 / 2 - d / 2) + (p'.2 - 0) * (h - 0)) +
              (ey - h * ((-ex) / ((1 + d) / 2))) * p'.2 := by
            field_simp; ring
          rw [hdecomp]
          nlinarith only [hα, hβ, hp_w4_dot, hp'y]
        have hq_dot : (q'.1 - d / 2) * ex + (q'.2 - 0) * ey ≤ 1 := by
          unfold sqdist at hq'v
          have hid : ((q'.1 - d / 2) ^ 2 + (q'.2 - 0) ^ 2) * (ex ^ 2 + ey ^ 2) -
              ((q'.1 - d / 2) * ex + (q'.2 - 0) * ey) ^ 2 =
              ((q'.1 - d / 2) * ey - (q'.2 - 0) * ex) ^ 2 := by ring
          have hcs : ((q'.1 - d / 2) * ex + (q'.2 - 0) * ey) ^ 2 ≤ 1 := by
            nlinarith only [hid, hunit, hq'v, sq_nonneg ((q'.1 - d / 2) * ey - (q'.2 - 0) * ex)]
          nlinarith only [hcs]
        linarith
      · have hle := dot_le_one_of_cone (a := (-1 / 2, h)) (b := (1 / 2, h)) (c := (d / 2, 0))
          (ex := -ex) (ey := -ey) (α := (-ex) - ((1 + d) / 2) * (ey / h)) (β := ey / h)
          (by nlinarith only [hunit]) hp'w4 hq'w4p hq'v
          hw4_w4p (by rw [sqdist_comm]; exact hv_w4)
          (by
            have : ((1 + d) / 2) * (ey / h) = ((1 + d) / 2) * ey / h := by ring
            rw [this]
            have : ((1 + d) / 2) * ey / h < -ex := (div_lt_iff₀ hh_pos).mpr (by linarith)
            linarith)
          (div_nonneg hey_nn (le_of_lt hh_pos))
          (by field_simp; ring)
          (by field_simp; ring)
        have hneg : (p'.1 - q'.1) * (-ex) + (p'.2 - q'.2) * (-ey) = r := by linarith
        linarith
  have hr_le : r ≤ 1 := by
    rcases le_or_gt p.2 q.2 with h | h
    · exact hdir p q hp_y hp_u hp_v hp_w4 hp_w4p hq_y hq_u hq_v hq_w4 hq_w4p
        hr_sq.symm (by linarith)
    · exact hdir q p hq_y hq_u hq_v hq_w4 hq_w4p hp_y hp_u hp_v hp_w4 hp_w4p
        (by rw [sqdist_comm, hr_sq]) (by linarith)
  nlinarith only [hr_pos, hr_le, hr_sq]

private lemma cover_five_reuleaux {x y : ℝ} (hsq : x ^ 2 + y ^ 2 ≤ 1) (hy : 0 ≤ y)
    (hnot : ¬ (0 < x ∧ 2 * y < x ^ 2 + y ^ 2)) :
    (x, y) ∈ reuleaux (0, 0) (Real.pi / 6) ∨
    (x, y) ∈ reuleaux (0, 0) (Real.pi / 2) ∨
    (x, y) ∈ reuleaux (0, 0) (5 * Real.pi / 6) := by
  have hc1 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hs1 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hc2 : Real.cos (Real.pi / 6 + Real.pi / 3) = 0 := by
    have : Real.pi / 6 + Real.pi / 3 = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have hs2 : Real.sin (Real.pi / 6 + Real.pi / 3) = 1 := by
    have : Real.pi / 6 + Real.pi / 3 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  have hc3 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hs3 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hc4 : Real.cos (Real.pi / 2 + Real.pi / 3) = -Real.sqrt 3 / 2 := by
    have : Real.pi / 2 + Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hs4 : Real.sin (Real.pi / 2 + Real.pi / 3) = 1 / 2 := by
    have : Real.pi / 2 + Real.pi / 3 = Real.pi - Real.pi / 6 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hc5 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
    have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hs5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hc6 : Real.cos (5 * Real.pi / 6 + Real.pi / 3) = -Real.sqrt 3 / 2 := by
    have : 5 * Real.pi / 6 + Real.pi / 3 = Real.pi / 6 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_six]
    ring
  have hs6 : Real.sin (5 * Real.pi / 6 + Real.pi / 3) = -1 / 2 := by
    have : 5 * Real.pi / 6 + Real.pi / 3 = Real.pi / 6 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_six]
    ring
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hy1 : y ≤ 1 := by nlinarith only [hsq, sq_nonneg x]
  by_cases hx : 0 < x
  · left
    have hx1 : x ≤ 1 := by nlinarith only [hsq, sq_nonneg y]
    have h2y : x ^ 2 + y ^ 2 ≤ 2 * y := by
      by_contra hlt
      exact hnot ⟨hx, by linarith⟩
    refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
    · simp only [sqdist, zero_add, hc1, hs1]
      nlinarith only [hs3_sq, hs3_ge1, hx, hx1, hy, hy1]
    · simp only [sqdist, zero_add, hc2, hs2]
      nlinarith only [h2y]
  · push Not at hx
    have hxm1 : -1 ≤ x := by nlinarith only [hsq, sq_nonneg y]
    by_cases hy2 : x ^ 2 + y ^ 2 ≤ 2 * y
    · right; left
      refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
      · simp only [sqdist, zero_add, hc3, hs3]
        nlinarith only [hy2]
      · simp only [sqdist, zero_add, hc4, hs4]
        nlinarith only [hs3_sq, hs3_ge1, hx, hxm1, hy, hy1]
    · right; right
      have h1 : 2 * y < x ^ 2 + y ^ 2 := by linarith
      have hy_lt : y < 1 / 2 := by linarith
      have h3 : (x ^ 2 + y ^ 2 + y) ^ 2 ≤ 3 * x ^ 2 := by
        have hsq_r : (x ^ 2 + y ^ 2 + y) ^ 2 =
            (x ^ 2 + y ^ 2) ^ 2 + 2 * y * (x ^ 2 + y ^ 2) + y ^ 2 := by ring
        have hr_le : (x ^ 2 + y ^ 2) ^ 2 ≤ x ^ 2 + y ^ 2 := by
          nlinarith only [hsq, sq_nonneg x, sq_nonneg y]
        have hr_y : 2 * y * (x ^ 2 + y ^ 2) ≤ (x ^ 2 + y ^ 2) ^ 2 := by
          nlinarith only [h1, hy, sq_nonneg x, sq_nonneg y]
        have hr_3 : 3 * (x ^ 2 + y ^ 2) - 3 * y ^ 2 = 3 * x ^ 2 := by ring
        have hy_small : 4 * y ^ 2 ≤ 2 * y := by nlinarith only [hy, hy_lt]
        nlinarith only [hsq_r, hr_le, hr_y, hr_3, hy_small, h1, hsq, hy]
      have hxs : x ^ 2 + y ^ 2 + y ≤ Real.sqrt 3 * (-x) := by
        have hprod_nn : 0 ≤ Real.sqrt 3 * (-x) := by nlinarith only [hs3_pos, hx]
        nlinarith only [h3, hs3_sq, hprod_nn, sq_nonneg x, sq_nonneg y, hy]
      refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
      · simp only [sqdist, zero_add, hc5, hs5]
        nlinarith only [hs3_sq, hxs, hy]
      · simp only [sqdist, zero_add, hc6, hs6]
        nlinarith only [hs3_sq, hxs, hy]

private lemma cover_four_reuleaux {x y : ℝ} (hsq : x ^ 2 + y ^ 2 ≤ 1) (hy : 0 ≤ y)
    (hnot : ¬ (0 < x ∧ Real.sqrt 3 * y < x ^ 2 + y ^ 2 + x)) :
    (x, y) ∈ reuleaux (0, 0) (Real.pi / 3) ∨
    (x, y) ∈ reuleaux (0, 0) (2 * Real.pi / 3) := by
  have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hs1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hc2 : Real.cos (Real.pi / 3 + Real.pi / 3) = -1 / 2 := by
    have : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs2 : Real.sin (Real.pi / 3 + Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hs3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc4 : Real.cos (2 * Real.pi / 3 + Real.pi / 3) = -1 := by
    have : 2 * Real.pi / 3 + Real.pi / 3 = Real.pi := by ring
    rw [this, Real.cos_pi]
  have hs4 : Real.sin (2 * Real.pi / 3 + Real.pi / 3) = 0 := by
    have : 2 * Real.pi / 3 + Real.pi / 3 = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hx : 0 < x
  · left
    have hcond : x ^ 2 + y ^ 2 + x ≤ Real.sqrt 3 * y := by
      by_contra hlt
      exact hnot ⟨hx, by linarith⟩
    refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
    · simp only [sqdist, zero_add, hc1, hs1]
      nlinarith only [hs3_sq, hcond, hx]
    · simp only [sqdist, zero_add, hc2, hs2]
      nlinarith only [hs3_sq, hcond]
  · push Not at hx
    by_cases hmid : x ^ 2 + y ^ 2 ≤ x + Real.sqrt 3 * y
    · left
      refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
      · simp only [sqdist, zero_add, hc1, hs1]
        nlinarith only [hs3_sq, hmid]
      · simp only [sqdist, zero_add, hc2, hs2]
        nlinarith only [hs3_sq, hmid, hx]
    · right
      have h1 : x + Real.sqrt 3 * y < x ^ 2 + y ^ 2 := by linarith
      set u := -x
      have hu : 0 ≤ u := by dsimp only [u]; linarith
      set r := Real.sqrt (u ^ 2 + y ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = u ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by dsimp only [u]; linarith)
      have h2u : x ^ 2 + y ^ 2 ≤ -2 * x := by
        have ht : Real.sqrt 3 * y < r ^ 2 + u := by dsimp only [u]; linarith
        have hsy_nn : 0 ≤ Real.sqrt 3 * y := mul_nonneg (le_of_lt hs3_pos) hy
        have hsq3 : 3 * y ^ 2 ≤ (r ^ 2 + u) ^ 2 := by
          have : (Real.sqrt 3 * y) ^ 2 ≤ (r ^ 2 + u) ^ 2 := by nlinarith only [ht, hsy_nn]
          nlinarith only [this, hs3_sq]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
        have hr4 : r ^ 4 ≤ r ^ 2 := by nlinarith only [hr2, sq_nonneg r]
        have hcomp : 9 / 4 * r ^ 2 ≤ (2 * u + r ^ 2 / 2) ^ 2 := by
          nlinarith only [hsq3, hr_sq, hr4]
        have hlin : 3 / 2 * r ≤ 2 * u + r ^ 2 / 2 := by
          nlinarith only [hcomp, hr0, hu]
        have h2u' : r ^ 2 ≤ 2 * u := by nlinarith only [hlin, hr0, hr1]
        dsimp only [u] at h2u'
        linarith
      have hmy : x ^ 2 + y ^ 2 ≤ -x + Real.sqrt 3 * y := by
        have hsum : r ^ 2 ≤ (u + y) ^ 2 := by nlinarith only [hr_sq, hu, hy]
        have hr_le_uy : r ≤ u + y := by nlinarith only [hsum, hr0, hu, hy]
        have hr2_le_r : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
        have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
        have huy : u ^ 2 + y ^ 2 ≤ u + y := by linarith
        dsimp only [u] at huy
        nlinarith only [huy, hs3_ge1, hy]
      refine ⟨by simp [sqdist]; linarith, ?_, ?_⟩
      · simp only [sqdist, zero_add, hc3, hs3]
        nlinarith only [hs3_sq, hmy]
      · simp only [sqdist, zero_add, hc4, hs4]
        nlinarith only [h2u]

private lemma lp5_case_5a {d x y : ℝ} (hd1 : d ≤ 1)
    (hy : 0 ≤ y) (hdu : (x + d / 2) ^ 2 + y ^ 2 ≤ 1) (hdv : (x - d / 2) ^ 2 + y ^ 2 ≤ 1)
    (h1 : 0 < x + d / 2) (h2 : 2 * y < (x + d / 2) ^ 2 + y ^ 2)
    (h3 : 0 < d / 2 - x) (h4 : 2 * y < (d / 2 - x) ^ 2 + y ^ 2) :
    Real.sqrt ((x + d / 2) ^ 2 + y ^ 2) + Real.sqrt ((x - d / 2) ^ 2 + y ^ 2) ≤ 28 / 27 := by
  have hsym : ∀ (a b : ℝ), 0 < a → a ≤ b → a + b = d →
      a ^ 2 + y ^ 2 ≤ 1 → b ^ 2 + y ^ 2 ≤ 1 →
      2 * y < a ^ 2 + y ^ 2 → 2 * y < b ^ 2 + y ^ 2 →
      Real.sqrt (a ^ 2 + y ^ 2) + Real.sqrt (b ^ 2 + y ^ 2) ≤ 28 / 27 := by
    intro a b ha hab hs ha1 _ hya _
    have ha_le : a ≤ 1 / 2 := by linarith
    have hy1 : y ≤ 1 := by nlinarith only [ha1, sq_nonneg a]
    have hy_lt : y < 27 / 200 := by
      have hq : 0 < y ^ 2 - 2 * y + 1 / 4 := by nlinarith only [hya, ha, ha_le]
      have hfac : (y - 27 / 200) * (y - 373 / 200) = y ^ 2 - 2 * y + 10071 / 40000 := by ring
      have hpos : 0 < (y - 27 / 200) * (y - 373 / 200) := by linarith
      nlinarith only [hpos, hy1]
    have hya_lin : y ≤ 60 / 221 * a := by
      have hstep1 : 2 * y - y ^ 2 < a ^ 2 := by linarith
      have hstep2 : 373 / 200 * y ≤ 2 * y - y ^ 2 := by nlinarith only [hy, hy_lt]
      have hstep3 : 373 / 200 * y ≤ 1 / 2 * a := by nlinarith only [hstep1, hstep2, ha, ha_le]
      linarith
    have hyb_lin : y ≤ 60 / 221 * b := by linarith
    have hsq1 : Real.sqrt (a ^ 2 + y ^ 2) ≤ a + 2 / 15 * y := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith only [hy, hya_lin]
    have hsq2 : Real.sqrt (b ^ 2 + y ^ 2) ≤ b + 2 / 15 * y := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith only [hy, hyb_lin]
    linarith
  rcases le_or_gt x 0 with hx | hx
  · have h := hsym (x + d / 2) (d / 2 - x) h1 (by linarith) (by ring) hdu
      (by linarith) h2 h4
    have heq : (x - d / 2) ^ 2 + y ^ 2 = (d / 2 - x) ^ 2 + y ^ 2 := by ring
    rwa [heq]
  · have h := hsym (d / 2 - x) (x + d / 2) h3 (by linarith) (by ring)
      (by linarith) hdu h4 h2
    have heq : (x - d / 2) ^ 2 + y ^ 2 = (d / 2 - x) ^ 2 + y ^ 2 := by ring
    rw [heq]
    linarith

private lemma lp5_case_5b {d x y : ℝ} (hd0 : 74 / 100 ≤ d) (hd1 : d ≤ 1)
    (hy : 0 ≤ y) (hdu : (x + d / 2) ^ 2 + y ^ 2 ≤ 1)
    (h1 : 0 < x + d / 2) (h2 : 2 * y < (x + d / 2) ^ 2 + y ^ 2) :
    Real.sqrt ((x + d / 2) ^ 2 + y ^ 2) + Real.sqrt ((x - d / 2) ^ 2 + y ^ 2) ≤ 41 / 27 := by
  set a := x + d / 2
  set t := Real.sqrt (a ^ 2 + y ^ 2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hdu
  have ht_sq : t ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha_sq : 3 / 4 * t ^ 2 ≤ a ^ 2 := by
    have h4y : 4 * y ^ 2 ≤ t ^ 4 := by nlinarith only [h2, hy, ht_sq]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2, sq_nonneg t]
    nlinarith only [h4y, ht4, ht_sq]
  have ha_ge : Real.sqrt 3 / 2 * t ≤ a := by
    have hsq_le : (Real.sqrt 3 / 2 * t) ^ 2 ≤ a ^ 2 := by nlinarith only [ha_sq, hs3_sq]
    nlinarith only [hsq_le, h1, hs3_pos, ht0]
  have hdv_le : (x - d / 2) ^ 2 + y ^ 2 ≤ t ^ 2 - Real.sqrt 3 * d * t + d ^ 2 := by
    have hexp : (x - d / 2) ^ 2 + y ^ 2 = a ^ 2 + y ^ 2 - 2 * d * a + d ^ 2 := by
      dsimp only [a]; ring
    rw [hexp, ← ht_sq]
    nlinarith only [ha_ge, hd0]
  have hs3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    have : (1732 / 1000 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith only [this, hs3_sq, hs3_pos]
  have hs3_ub : Real.sqrt 3 < 2 := by
    have : (3 : ℝ) < 2 ^ 2 := by norm_num
    nlinarith only [this, hs3_sq, hs3_pos]
  have hquad : d ^ 2 - Real.sqrt 3 * d ≤ (41 / 27) ^ 2 - 82 / 27 := by
    have hq1 : d ^ 2 - (1732 / 1000) * d ≤ (41 / 27) ^ 2 - 82 / 27 := by
      have hmul : 0 ≤ (d - 74 / 100) * (1 - d) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hmul, hd0, hd1]
    nlinarith only [hq1, hs3_lb, hd0]
  have hsqrt_le : Real.sqrt ((x - d / 2) ^ 2 + y ^ 2) ≤ 41 / 27 - t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hcoef : 0 ≤ 82 / 27 - Real.sqrt 3 * d := by nlinarith only [hs3_ub, hs3_pos, hd0, hd1]
    have htm : (82 / 27 - Real.sqrt 3 * d) * t ≤ 82 / 27 - Real.sqrt 3 * d := by
      nlinarith only [hcoef, ht1]
    nlinarith only [hdv_le, hquad, htm]
  linarith

private lemma not_four_lower_bound {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y)
    (hsq : a ^ 2 + y ^ 2 ≤ 1) (hnot : Real.sqrt 3 * y < a ^ 2 + y ^ 2 + a) :
    Real.sqrt (a ^ 2 + y ^ 2) / 2 ≤ a := by
  set t := Real.sqrt (a ^ 2 + y ^ 2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hsq
  have ht_sq : t ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 3 * y ^ 2 ≤ (t ^ 2 + a) ^ 2 := by
    have hsy_nn : 0 ≤ Real.sqrt 3 * y := mul_nonneg (le_of_lt hs3_pos) hy
    have hle : Real.sqrt 3 * y ≤ t ^ 2 + a := by linarith
    have : (Real.sqrt 3 * y) ^ 2 ≤ (t ^ 2 + a) ^ 2 := by nlinarith only [hle, hsy_nn]
    nlinarith only [this, hs3_sq]
  have h2 : 9 / 4 * t ^ 2 ≤ (2 * a + t ^ 2 / 2) ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2, sq_nonneg t]
    nlinarith only [h1, ht_sq, ht4]
  have h3 : 3 / 2 * t ≤ 2 * a + t ^ 2 / 2 := by nlinarith only [h2, ht0, ha]
  nlinarith only [h3, ht0, ht1]

private lemma lp4_case_4b {d x y B : ℝ} (hd0 : 1 / 2 ≤ d) (hd1 : d ≤ 3 / 4)
    (hy : 0 ≤ y) (hdv : (x - d / 2) ^ 2 + y ^ 2 ≤ 1)
    (hav : 0 < d / 2 - x) (hnotv : Real.sqrt 3 * y < (d / 2 - x) ^ 2 + y ^ 2 + (d / 2 - x))
    (hB1 : 1 ≤ B) (hB : 1 - d + d ^ 2 ≤ (B - 1) ^ 2) :
    Real.sqrt ((x + d / 2) ^ 2 + y ^ 2) + Real.sqrt ((x - d / 2) ^ 2 + y ^ 2) ≤ B := by
  set av := d / 2 - x
  set tv := Real.sqrt (av ^ 2 + y ^ 2)
  have hdv_eq : (x - d / 2) ^ 2 + y ^ 2 = av ^ 2 + y ^ 2 := by dsimp only [av]; ring
  rw [hdv_eq] at hdv ⊢
  have htv0 : 0 ≤ tv := Real.sqrt_nonneg _
  have htv1 : tv ≤ 1 := Real.sqrt_le_one.mpr hdv
  have htv_sq : tv ^ 2 = av ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hav_ge : tv / 2 ≤ av := not_four_lower_bound hav hy hdv hnotv
  have hdu_le : (x + d / 2) ^ 2 + y ^ 2 ≤ tv ^ 2 - d * tv + d ^ 2 := by
    have : (x + d / 2) ^ 2 + y ^ 2 = av ^ 2 + y ^ 2 - 2 * d * av + d ^ 2 := by
      dsimp only [av]; ring
    rw [this, ← htv_sq]
    nlinarith only [hav_ge, hd0]
  have hsqrt_le : Real.sqrt ((x + d / 2) ^ 2 + y ^ 2) ≤ B - tv := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have htm : (2 * B - d) * tv ≤ 2 * B - d := by nlinarith only [hB1, hd1, htv1]
    nlinarith only [hdu_le, hB, htm]
  linarith

private lemma lp4_w4_holds {d h x y : ℝ} (hd0 : 1 / 2 ≤ d) (hd1 : d ≤ 3 / 4)
    (hh_pos : 0 < h) (hh_sq : h ^ 2 = 1 - (1 + d) ^ 2 / 4)
    (hy : 0 ≤ y) (hdu : (x + d / 2) ^ 2 + y ^ 2 ≤ 1) (hdv : (x - d / 2) ^ 2 + y ^ 2 ≤ 1)
    (hav : 0 < d / 2 - x) (hnotv : Real.sqrt 3 * y < (d / 2 - x) ^ 2 + y ^ 2 + (d / 2 - x)) :
    (x + 1 / 2) ^ 2 + (y - h) ^ 2 ≤ 1 := by
  have hh_lb : 48 / 100 < h := by nlinarith only [hh_pos, hh_sq, hd0, hd1]
  have hh_ub : h < 67 / 100 := by nlinarith only [hh_pos, hh_sq, hd0, hd1]
  have hy_ub : y ≤ 1 := by nlinarith only [hdu, sq_nonneg (x + d / 2)]
  by_cases hx : x ≤ 0
  · have hx_lb : -3 / 4 ≤ x := by
      have : (x - d / 2) ^ 2 ≤ 1 := by nlinarith only [hdv, sq_nonneg y]
      nlinarith only [this, hd0]
    have hx_sq : (x + 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hx, hx_lb]
    have hy_sq : (y - h) ^ 2 ≤ (67 / 100) ^ 2 := by nlinarith only [hy, hy_ub, hh_lb, hh_ub]
    linarith
  · push Not at hx
    have hav_le : d / 2 - x ≤ 3 / 8 := by linarith
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
      have : (1732 / 1000 : ℝ) ^ 2 < 3 := by norm_num
      nlinarith only [this, hs3_sq, hs3_pos]
    have hy_lt : y < 4 / 10 := by
      have ha_ub : (d / 2 - x) ^ 2 + (d / 2 - x) ≤ 33 / 64 := by
        nlinarith only [hav, hav_le]
      have hq : 0 < y ^ 2 - (1732 / 1000) * y + 33 / 64 := by
        nlinarith only [hnotv, ha_ub, hs3_lb, hy]
      have hfac : (y - 4 / 10) * (y - 1332 / 1000) = y ^ 2 - (1732 / 1000) * y + 5328 / 10000 :=
        by ring
      have hpos : 0 < (y - 4 / 10) * (y - 1332 / 1000) := by linarith
      nlinarith only [hpos, hy_ub]
    have hx_sq : (x + 1 / 2) ^ 2 ≤ ((1 + d) / 2) ^ 2 := by nlinarith only [hx, hav, hd0]
    have hy_sq : (y - h) ^ 2 ≤ h ^ 2 := by nlinarith only [hy, hy_lt, hh_lb]
    nlinarith only [hx_sq, hy_sq, hh_sq]

private lemma lp4_case_4c {d h x y : ℝ} (hd0 : 1 / 2 ≤ d) (hd1 : d ≤ 3 / 4)
    (hh_pos : 0 < h) (hh_sq : h ^ 2 = 1 - (1 + d) ^ 2 / 4)
    (hy : 0 ≤ y) (hdv : (x - d / 2) ^ 2 + y ^ 2 ≤ 1)
    (hav : 0 < d / 2 - x) (hw4p : 1 < (x - 1 / 2) ^ 2 + (y - h) ^ 2) :
    (x + d / 2) ^ 2 + y ^ 2 ≤ 1 - d := by
  by_cases hx : x ≤ -1 / 2
  · have hid : (x + d / 2) ^ 2 + y ^ 2 = (x - d / 2) ^ 2 + y ^ 2 + 2 * d * x := by ring
    nlinarith only [hid, hdv, hd0, hx]
  · push Not at hx
    have hid : ((x - 1 / 2) ^ 2 + (y - h) ^ 2) - ((x - d / 2) ^ 2 + y ^ 2) =
        (d - 1) * (x + 1 / 2) + 2 * h * (h - y) := by
      have : ((x - 1 / 2) ^ 2 + (y - h) ^ 2) - ((x - d / 2) ^ 2 + y ^ 2) -
          ((d - 1) * (x + 1 / 2) + 2 * h * (h - y)) =
          (1 - (1 + d) ^ 2 / 4) - h ^ 2 := by ring
      linarith [this, hh_sq]
    have hy_lt : y < h := by nlinarith only [hid, hw4p, hdv, hd1, hx, hh_pos]
    have hy_sq : (y - h) ^ 2 ≤ h ^ 2 := by nlinarith only [hy, hy_lt]
    have hsq_x : ((1 + d) / 2) ^ 2 < (1 / 2 - x) ^ 2 := by nlinarith only [hw4p, hy_sq, hh_sq]
    have hx_lt : x < -d / 2 := by nlinarith only [hsq_x, hd0, hd1, hav]
    have hx_sq : (x + d / 2) ^ 2 ≤ ((1 - d) / 2) ^ 2 := by nlinarith only [hx, hx_lt]
    have hy2 : y ^ 2 ≤ h ^ 2 := by nlinarith only [hy, hy_lt]
    nlinarith only [hx_sq, hy2, hh_sq]

private lemma ad2v_bound_lp5 {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k)
    {u v : ℝ × ℝ} {d : ℝ} (hd0 : 74 / 100 ≤ d) (hd1 : d ≤ 1)
    (toLoc : ℝ × ℝ → ℝ × ℝ)
    (hloc_dist : ∀ a b : ℝ × ℝ, sqdist (toLoc a) (toLoc b) = sqdist a b)
    (hloc_u : toLoc u = (-d / 2, 0)) (hloc_v : toLoc v = (d / 2, 0))
    (hloc_du : ∀ z, sqdist z u = ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2)
    (hloc_dv : ∀ z, sqdist z v = ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2) :
    ((degree V u : ℝ) + (degree V v : ℝ)) / 2 ≤ 5675 / 1000 * (k : ℝ) := by
  have hr12_u := radius12_deg_bound hV u
  have hr12_v := radius12_deg_bound hV v
  have hreul_card : ∀ (c : ℝ × ℝ) (θ : ℝ),
      ((V.filter (fun z => toLoc z ∈ reuleaux c θ)).card : ℝ) ≤ (k : ℝ) := by
    intro c θ
    exact_mod_cast clique_card_le_of_diam_le_one hV (fun z => toLoc z ∈ reuleaux c θ)
      (fun a b ha hb => by rw [← hloc_dist a b]; exact reuleaux_diam_le_one c θ ha hb)
  set a : ℝ := 13 / 40
  set b : ℝ := 27 / 40
  let Su : ℝ × ℝ → Prop := fun z =>
    z ∈ reuleaux (-d / 2, 0) (Real.pi / 6) ∨
    z ∈ reuleaux (-d / 2, 0) (Real.pi / 2) ∨
    z ∈ reuleaux (-d / 2, 0) (5 * Real.pi / 6) ∨
    z ∈ reuleaux (-d / 2, 0) (-Real.pi / 2) ∨
    z ∈ reuleaux (-d / 2, 0) (-5 * Real.pi / 6)
  let Sv : ℝ × ℝ → Prop := fun z =>
    z ∈ reuleaux (d / 2, 0) (Real.pi / 2) ∨
    z ∈ reuleaux (d / 2, 0) (Real.pi / 6) ∨
    z ∈ reuleaux (d / 2, 0) (-Real.pi / 6) ∨
    z ∈ reuleaux (d / 2, 0) (-5 * Real.pi / 6) ∨
    z ∈ reuleaux (d / 2, 0) (-Real.pi / 2)
  have hSu_card : ((V.filter (fun z => Su (toLoc z))).card : ℝ) ≤ 5 * (k : ℝ) := by
    have hnat : ((V.filter (fun z => Su (toLoc z))).card : ℝ) ≤
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 6))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 2))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (5 * Real.pi / 6))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-Real.pi / 2))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-5 * Real.pi / 6))).card : ℝ) := by
      exact_mod_cast card_filter_or5 V
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 6))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 2))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (5 * Real.pi / 6))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-Real.pi / 2))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-5 * Real.pi / 6))
    linarith [hreul_card (-d / 2, 0) (Real.pi / 6), hreul_card (-d / 2, 0) (Real.pi / 2),
      hreul_card (-d / 2, 0) (5 * Real.pi / 6), hreul_card (-d / 2, 0) (-Real.pi / 2),
      hreul_card (-d / 2, 0) (-5 * Real.pi / 6)]
  have hSv_card : ((V.filter (fun z => Sv (toLoc z))).card : ℝ) ≤ 5 * (k : ℝ) := by
    have hnat : ((V.filter (fun z => Sv (toLoc z))).card : ℝ) ≤
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 2))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 6))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 6))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-5 * Real.pi / 6))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 2))).card : ℝ) := by
      exact_mod_cast card_filter_or5 V
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 2))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 6))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 6))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-5 * Real.pi / 6))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 2))
    linarith [hreul_card (d / 2, 0) (Real.pi / 2), hreul_card (d / 2, 0) (Real.pi / 6),
      hreul_card (d / 2, 0) (-Real.pi / 6), hreul_card (d / 2, 0) (-5 * Real.pi / 6),
      hreul_card (d / 2, 0) (-Real.pi / 2)]
  have hnotSu : ∀ z : ℝ × ℝ, sqdist z u ≤ 1 → ¬ Su (toLoc z) →
      0 < (toLoc z).1 + d / 2 ∧ 2 * |(toLoc z).2| < sqdist z u := by
    intro z hzu hnot
    rw [hloc_du z] at hzu ⊢
    set x := (toLoc z).1
    set y := (toLoc z).2
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      by_contra hc
      have hcov := cover_five_reuleaux hzu hy hc
      apply hnot
      rcases hcov with h1 | h2 | h3
      · left; exact (trans_reuleaux_u d (Real.pi / 6) (x, y)).mpr h1
      · right; left; exact (trans_reuleaux_u d (Real.pi / 2) (x, y)).mpr h2
      · right; right; left; exact (trans_reuleaux_u d (5 * Real.pi / 6) (x, y)).mpr h3
    · rw [abs_of_neg hy]
      by_contra hc
      have hsq' : (x + d / 2) ^ 2 + (-y) ^ 2 ≤ 1 := by nlinarith only [hzu]
      have hc' : ¬ (0 < x + d / 2 ∧ 2 * (-y) < (x + d / 2) ^ 2 + (-y) ^ 2) := by
        intro h; apply hc; exact ⟨h.1, by nlinarith only [h.2]⟩
      have hcov := cover_five_reuleaux hsq' (by linarith) hc'
      apply hnot
      rcases hcov with h1 | h2 | h3
      · right; right; right; left
        have h1' := (refl_reuleaux (0, 0) (Real.pi / 6) (x + d / 2, -y)).mpr h1
        have hang : -(Real.pi / 6) - Real.pi / 3 = -Real.pi / 2 := by ring
        rw [hang] at h1'
        have h1'' : (x + d / 2, y) ∈ reuleaux (0, 0) (-Real.pi / 2) := by simpa using h1'
        exact (trans_reuleaux_u d (-Real.pi / 2) (x, y)).mpr h1''
      · right; right; right; right
        have h2' := (refl_reuleaux (0, 0) (Real.pi / 2) (x + d / 2, -y)).mpr h2
        have hang : -(Real.pi / 2) - Real.pi / 3 = -5 * Real.pi / 6 := by ring
        rw [hang] at h2'
        have h2'' : (x + d / 2, y) ∈ reuleaux (0, 0) (-5 * Real.pi / 6) := by simpa using h2'
        exact (trans_reuleaux_u d (-5 * Real.pi / 6) (x, y)).mpr h2''
      · right; right; left
        have h3' := (refl_reuleaux (0, 0) (5 * Real.pi / 6) (x + d / 2, -y)).mpr h3
        have hang : -(5 * Real.pi / 6) - Real.pi / 3 = 5 * Real.pi / 6 - 2 * Real.pi := by ring
        have hper : ∀ (p : ℝ × ℝ), p ∈ reuleaux (0, 0) (5 * Real.pi / 6 - 2 * Real.pi) →
            p ∈ reuleaux (0, 0) (5 * Real.pi / 6) := by
          intro p hp
          have hcos1 : Real.cos (5 * Real.pi / 6 - 2 * Real.pi) = Real.cos (5 * Real.pi / 6) :=
            Real.cos_sub_two_pi _
          have hsin1 : Real.sin (5 * Real.pi / 6 - 2 * Real.pi) = Real.sin (5 * Real.pi / 6) :=
            Real.sin_sub_two_pi _
          have hcos2 : Real.cos (5 * Real.pi / 6 - 2 * Real.pi + Real.pi / 3) =
              Real.cos (5 * Real.pi / 6 + Real.pi / 3) := by
            have : 5 * Real.pi / 6 - 2 * Real.pi + Real.pi / 3 =
                (5 * Real.pi / 6 + Real.pi / 3) - 2 * Real.pi := by ring
            rw [this, Real.cos_sub_two_pi]
          have hsin2 : Real.sin (5 * Real.pi / 6 - 2 * Real.pi + Real.pi / 3) =
              Real.sin (5 * Real.pi / 6 + Real.pi / 3) := by
            have : 5 * Real.pi / 6 - 2 * Real.pi + Real.pi / 3 =
                (5 * Real.pi / 6 + Real.pi / 3) - 2 * Real.pi := by ring
            rw [this, Real.sin_sub_two_pi]
          simp only [reuleaux, Set.mem_ofPred_eq, hcos1, hsin1, hcos2, hsin2] at hp ⊢
          exact hp
        rw [hang] at h3'
        have h3'' : (x + d / 2, y) ∈ reuleaux (0, 0) (5 * Real.pi / 6) := by
          simpa using hper _ h3'
        exact (trans_reuleaux_u d (5 * Real.pi / 6) (x, y)).mpr h3''
  have hnotSv : ∀ z : ℝ × ℝ, sqdist z v ≤ 1 → ¬ Sv (toLoc z) →
      0 < d / 2 - (toLoc z).1 ∧ 2 * |(toLoc z).2| < sqdist z v := by
    intro z hzv hnot
    rw [hloc_dv z] at hzv ⊢
    set x := (toLoc z).1
    set y := (toLoc z).2
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      by_contra hc
      have hsq' : (-x + d / 2) ^ 2 + y ^ 2 ≤ 1 := by nlinarith only [hzv]
      have hc' : ¬ (0 < -x + d / 2 ∧ 2 * y < (-x + d / 2) ^ 2 + y ^ 2) := by
        intro h; apply hc; exact ⟨by linarith, by nlinarith only [h.2]⟩
      have hcov := cover_five_reuleaux hsq' hy hc'
      apply hnot
      rcases hcov with h1 | h2 | h3
      · left
        have h1' := (flipx_reuleaux_v d (Real.pi / 6) (x, y)).mp h1
        have : 2 * Real.pi / 3 - Real.pi / 6 = Real.pi / 2 := by ring
        rwa [this] at h1'
      · right; left
        have h2' := (flipx_reuleaux_v d (Real.pi / 2) (x, y)).mp h2
        have : 2 * Real.pi / 3 - Real.pi / 2 = Real.pi / 6 := by ring
        rwa [this] at h2'
      · right; right; left
        have h3' := (flipx_reuleaux_v d (5 * Real.pi / 6) (x, y)).mp h3
        have : 2 * Real.pi / 3 - 5 * Real.pi / 6 = -Real.pi / 6 := by ring
        rwa [this] at h3'
    · rw [abs_of_neg hy]
      by_contra hc
      have hsq' : (-x + d / 2) ^ 2 + (-y) ^ 2 ≤ 1 := by nlinarith only [hzv]
      have hc' : ¬ (0 < -x + d / 2 ∧ 2 * (-y) < (-x + d / 2) ^ 2 + (-y) ^ 2) := by
        intro h; apply hc; exact ⟨by linarith, by nlinarith only [h.2]⟩
      have hcov := cover_five_reuleaux hsq' (by linarith) hc'
      apply hnot
      rcases hcov with h1 | h2 | h3
      · right; right; right; left
        have h1a := (flipx_reuleaux_v d (Real.pi / 6) (x, -y)).mp h1
        have h1b := (refl_reuleaux (d / 2, 0) (Real.pi / 2) (x, -y)).mpr (by
          have : 2 * Real.pi / 3 - Real.pi / 6 = Real.pi / 2 := by ring
          rwa [this] at h1a)
        have : -(Real.pi / 2) - Real.pi / 3 = -5 * Real.pi / 6 := by ring
        rw [this] at h1b
        simpa using h1b
      · right; right; right; right
        have h2a := (flipx_reuleaux_v d (Real.pi / 2) (x, -y)).mp h2
        have h2b := (refl_reuleaux (d / 2, 0) (Real.pi / 6) (x, -y)).mpr (by
          have : 2 * Real.pi / 3 - Real.pi / 2 = Real.pi / 6 := by ring
          rwa [this] at h2a)
        have : -(Real.pi / 6) - Real.pi / 3 = -Real.pi / 2 := by ring
        rw [this] at h2b
        simpa using h2b
      · right; right; left
        have h3a := (flipx_reuleaux_v d (5 * Real.pi / 6) (x, -y)).mp h3
        have h3b := (refl_reuleaux (d / 2, 0) (-Real.pi / 6) (x, -y)).mpr (by
          have : 2 * Real.pi / 3 - 5 * Real.pi / 6 = -Real.pi / 6 := by ring
          rwa [this] at h3a)
        have : -(-Real.pi / 6) - Real.pi / 3 = -Real.pi / 6 := by ring
        rw [this] at h3b
        simpa using h3b
  have hpt : ∀ z ∈ V,
      (if Adj z u then (1 : ℝ) else 0) + (if Adj z v then (1 : ℝ) else 0) ≤
      a * ((if Su (toLoc z) then (1 : ℝ) else 0) + (if Sv (toLoc z) then (1 : ℝ) else 0)) +
      b * ((if Adj z u then 2 - edist z u else 0) + (if Adj z v then 2 - edist z v else 0)) := by
    intro z _
    by_cases hu : Adj z u <;> by_cases hv : Adj z v
    · simp only [hu, hv, ite_true]
      have hdu_le : sqdist z u ≤ 1 := hu.2
      have hdv_le : sqdist z v ≤ 1 := hv.2
      have hedu_le := edist_le_one_of_sqdist hdu_le
      have hedv_le := edist_le_one_of_sqdist hdv_le
      by_cases hsu : Su (toLoc z) <;> by_cases hsv : Sv (toLoc z)
      · simp only [hsu, hsv, ite_true]; dsimp only [a, b]; linarith
      · simp only [hsu, hsv, ite_true, ite_false, add_zero]
        obtain ⟨h1, h2⟩ := hnotSv z hdv_le hsv
        have hdv_fl : (-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          rw [hloc_dv z] at hdv_le; nlinarith only [hdv_le, sq_abs (toLoc z).2]
        have h2_fl : 2 * |(toLoc z).2| < (-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 := by
          rw [hloc_dv z] at h2; nlinarith only [h2, sq_abs (toLoc z).2]
        have h5b := lp5_case_5b (x := -(toLoc z).1) hd0 hd1 (abs_nonneg (toLoc z).2) hdv_fl
          (by linarith) h2_fl
        have hedu_eq : edist z u =
            Real.sqrt ((-(toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_du z, sq_abs]; congr 1; ring
        have hedv_eq : edist z v =
            Real.sqrt ((-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_dv z, sq_abs]; congr 1; ring
        rw [hedu_eq, hedv_eq]
        dsimp only [a, b]
        linarith
      · simp only [hsu, hsv, ite_true, ite_false, zero_add]
        obtain ⟨h1, h2⟩ := hnotSu z hdu_le hsu
        have hdu_abs : ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          rw [hloc_du z] at hdu_le; nlinarith only [hdu_le, sq_abs (toLoc z).2]
        have h2_abs : 2 * |(toLoc z).2| < ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 := by
          rw [hloc_du z] at h2; nlinarith only [h2, sq_abs (toLoc z).2]
        have h5b := lp5_case_5b hd0 hd1 (abs_nonneg (toLoc z).2) hdu_abs h1 h2_abs
        have hedu_eq : edist z u =
            Real.sqrt (((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_du z, sq_abs]
        have hedv_eq : edist z v =
            Real.sqrt (((toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_dv z, sq_abs]
        rw [hedu_eq, hedv_eq]
        dsimp only [a, b]
        linarith
      · simp only [hsu, hsv, ite_false, add_zero]
        obtain ⟨h1, h2⟩ := hnotSu z hdu_le hsu
        obtain ⟨h3, h4⟩ := hnotSv z hdv_le hsv
        have hdu_abs : ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          rw [hloc_du z] at hdu_le; nlinarith only [hdu_le, sq_abs (toLoc z).2]
        have hdv_abs : ((toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          rw [hloc_dv z] at hdv_le; nlinarith only [hdv_le, sq_abs (toLoc z).2]
        have h2_abs : 2 * |(toLoc z).2| < ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 := by
          rw [hloc_du z] at h2; nlinarith only [h2, sq_abs (toLoc z).2]
        have h4_abs : 2 * |(toLoc z).2| < (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 := by
          rw [hloc_dv z] at h4; nlinarith only [h4, sq_abs (toLoc z).2]
        have h5a := lp5_case_5a hd1 (abs_nonneg (toLoc z).2) hdu_abs hdv_abs h1 h2_abs h3 h4_abs
        have hedu_eq : edist z u =
            Real.sqrt (((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_du z, sq_abs]
        have hedv_eq : edist z v =
            Real.sqrt (((toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
          unfold edist; rw [hloc_dv z, sq_abs]
        rw [hedu_eq, hedv_eq]
        dsimp only [a, b]
        linarith
    · simp only [hu, hv, ite_true, ite_false, add_zero]
      have hdu_le : sqdist z u ≤ 1 := hu.2
      have hedu_le := edist_le_one_of_sqdist hdu_le
      by_cases hzv : z = v
      · subst hzv
        have hsv : Sv (toLoc z) := by
          rw [hloc_v]; left; exact reuleaux_center_mem _ _
        simp only [hsv, ite_true]
        have hnn : 0 ≤ if Su (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        dsimp only [a, b]
        linarith
      · have hsu : Su (toLoc z) := by
          by_contra hnot
          obtain ⟨h1, h2⟩ := hnotSu z hdu_le hnot
          have hdv_le : sqdist z v ≤ 1 := by
            rw [hloc_du z] at hdu_le h2
            rw [hloc_dv z]
            set X := (toLoc z).1 + d / 2
            set Y := |(toLoc z).2|
            have hY_sq : Y ^ 2 = (toLoc z).2 ^ 2 := sq_abs _
            have hY_nn : 0 ≤ Y := abs_nonneg _
            have hX1 : X ^ 2 + Y ^ 2 ≤ 1 := by linarith
            have h2Y : 2 * Y < X ^ 2 + Y ^ 2 := by linarith
            have hY_lt : Y < 1 / 2 := by linarith
            have hY_le_X2 : 3 / 2 * Y ≤ X ^ 2 := by nlinarith only [h2Y, hY_nn, hY_lt]
            have hX_le1 : X ≤ 1 := by nlinarith only [hX1, sq_nonneg Y]
            have hY_le_X : Y ≤ X := by nlinarith only [hY_le_X2, h1, hX_le1, hY_nn]
            have hdv_eq : ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2 = (X - d) ^ 2 + Y ^ 2 := by
              dsimp only [X]; linarith
            rw [hdv_eq]
            by_cases hXd : X ≤ d
            · have hstep : (X - d) ^ 2 + Y ^ 2 ≤ (X - d) ^ 2 + X ^ 2 := by
                nlinarith only [hY_nn, hY_le_X]
              have hstep2 : (X - d) ^ 2 + X ^ 2 ≤ d ^ 2 := by nlinarith only [h1, hXd]
              nlinarith only [hstep, hstep2, hd0, hd1]
            · nlinarith only [hXd, hd0, hX1]
          exact hv ⟨hzv, hdv_le⟩
        simp only [hsu, ite_true]
        have hnn : 0 ≤ if Sv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        dsimp only [a, b]
        linarith
    · simp only [hu, hv, ite_true, ite_false, zero_add]
      have hdv_le : sqdist z v ≤ 1 := hv.2
      have hedv_le := edist_le_one_of_sqdist hdv_le
      by_cases hzu : z = u
      · subst hzu
        have hsu : Su (toLoc z) := by
          rw [hloc_u]; left; exact reuleaux_center_mem _ _
        simp only [hsu, ite_true]
        have hnn : 0 ≤ if Sv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        dsimp only [a, b]
        linarith
      · have hsv : Sv (toLoc z) := by
          by_contra hnot
          obtain ⟨h1, h2⟩ := hnotSv z hdv_le hnot
          have hdu_le : sqdist z u ≤ 1 := by
            rw [hloc_dv z] at hdv_le h2
            rw [hloc_du z]
            set X := d / 2 - (toLoc z).1
            set Y := |(toLoc z).2|
            have hY_sq : Y ^ 2 = (toLoc z).2 ^ 2 := sq_abs _
            have hY_nn : 0 ≤ Y := abs_nonneg _
            have hX_eq : X ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by dsimp only [X]; ring
            have hX1 : X ^ 2 + Y ^ 2 ≤ 1 := by linarith
            have h2Y : 2 * Y < X ^ 2 + Y ^ 2 := by linarith
            have hY_lt : Y < 1 / 2 := by linarith
            have hY_le_X2 : 3 / 2 * Y ≤ X ^ 2 := by nlinarith only [h2Y, hY_nn, hY_lt]
            have hX_le1 : X ≤ 1 := by nlinarith only [hX1, sq_nonneg Y]
            have hY_le_X : Y ≤ X := by nlinarith only [hY_le_X2, h1, hX_le1, hY_nn]
            have hdu_eq : ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2 = (X - d) ^ 2 + Y ^ 2 := by
              dsimp only [X]; linarith
            rw [hdu_eq]
            by_cases hXd : X ≤ d
            · have hstep : (X - d) ^ 2 + Y ^ 2 ≤ (X - d) ^ 2 + X ^ 2 := by
                nlinarith only [hY_nn, hY_le_X]
              have hstep2 : (X - d) ^ 2 + X ^ 2 ≤ d ^ 2 := by nlinarith only [h1, hXd]
              nlinarith only [hstep, hstep2, hd0, hd1]
            · nlinarith only [hXd, hd0, hX1]
          exact hu ⟨hzu, hdu_le⟩
        simp only [hsv, ite_true]
        have hnn : 0 ≤ if Su (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        dsimp only [a, b]
        linarith
    · simp only [hu, hv, ite_false, add_zero]
      have h1 : 0 ≤ if Su (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ if Sv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      dsimp only [a, b]
      linarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdu_card : ((V.filter (fun z => Adj z u)).card : ℝ) = (degree V u : ℝ) := rfl
  have hdv_card : ((V.filter (fun z => Adj z v)).card : ℝ) = (degree V v : ℝ) := rfl
  have hfe1 : ∑ z ∈ V, (if Adj z u then (1 : ℝ) else 0) = (degree V u : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdu_card]
  have hfe2 : ∑ z ∈ V, (if Adj z v then (1 : ℝ) else 0) = (degree V v : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hdv_card]
  have hfe3 : ∑ z ∈ V, (if Su (toLoc z) then (1 : ℝ) else 0) =
      ((V.filter (fun z => Su (toLoc z))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfe4 : ∑ z ∈ V, (if Sv (toLoc z) then (1 : ℝ) else 0) =
      ((V.filter (fun z => Sv (toLoc z))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfe5 : ∑ z ∈ V, (if Adj z u then 2 - edist z u else 0) =
      ∑ z ∈ V.filter (fun z => Adj z u), (2 - edist z u) := by
    rw [Finset.sum_filter]
  have hfe6 : ∑ z ∈ V, (if Adj z v then 2 - edist z v else 0) =
      ∑ z ∈ V.filter (fun z => Adj z v), (2 - edist z v) := by
    rw [Finset.sum_filter]
  rw [hfe1, hfe2, hfe3, hfe4, hfe5, hfe6] at hsum
  dsimp only [a, b] at hsum
  linarith

private lemma lp4_run {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k)
    {u v : ℝ × ℝ} {d h : ℝ} (hd_lo : 1 / 2 ≤ d) (hd75 : d ≤ 3 / 4)
    (hh_pos : 0 < h) (hh_sq : h ^ 2 = 1 - (1 + d) ^ 2 / 4)
    (toLoc : ℝ × ℝ → ℝ × ℝ)
    (hloc_dist : ∀ a b : ℝ × ℝ, sqdist (toLoc a) (toLoc b) = sqdist a b)
    (hloc_u : toLoc u = (-d / 2, 0)) (hloc_v : toLoc v = (d / 2, 0))
    (hloc_du : ∀ z, sqdist z u = ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2)
    (hloc_dv : ∀ z, sqdist z v = ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2)
    (Ru Rv Ruv : ℝ × ℝ → Prop)
    [DecidablePred (fun z => Ru (toLoc z))]
    [DecidablePred (fun z => Rv (toLoc z))]
    [DecidablePred (fun z => Ruv (toLoc z))]
    (hRu_center : Ru (-d / 2, 0)) (hRv_center : Rv (d / 2, 0))
    (hRuv_iff : ∀ p : ℝ × ℝ, sqdist p (-d / 2, 0) ≤ 1 → sqdist p (d / 2, 0) ≤ 1 →
      ((p.1 + 1 / 2) ^ 2 + (|p.2| - h) ^ 2 ≤ 1 ∧ (p.1 - 1 / 2) ^ 2 + (|p.2| - h) ^ 2 ≤ 1) →
      Ruv p)
    (hRu_card : ((V.filter (fun z => Ru (toLoc z))).card : ℝ) ≤ 4 * (k : ℝ))
    (hRv_card : ((V.filter (fun z => Rv (toLoc z))).card : ℝ) ≤ 4 * (k : ℝ))
    (hRuv_card : ((V.filter (fun z => Ruv (toLoc z))).card : ℝ) ≤ 2 * (k : ℝ))
    (hnotRu : ∀ z : ℝ × ℝ, sqdist z u ≤ 1 → ¬ Ru (toLoc z) →
      0 < (toLoc z).1 + d / 2 ∧
      Real.sqrt 3 * |(toLoc z).2| < sqdist z u + ((toLoc z).1 + d / 2))
    (hnotRv : ∀ z : ℝ × ℝ, sqdist z v ≤ 1 → ¬ Rv (toLoc z) →
      0 < d / 2 - (toLoc z).1 ∧
      Real.sqrt 3 * |(toLoc z).2| < sqdist z v + (d / 2 - (toLoc z).1))
    (a1 a2 b : ℝ) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb_pos : 0 < b)
    (hsum1 : 1 ≤ a1 + b) (hval : 4 * a1 + 2 * a2 + 6 * b ≤ 5675 / 1000)
    (hB4a : 2 * d ≤ 4 - 2 * (1 - a2) / b)
    (hB4b : 1 - d + d ^ 2 ≤ (4 - (2 - a1 - 2 * a2) / b - 1) ^ 2)
    (hB4b1 : 1 ≤ 4 - (2 - a1 - 2 * a2) / b)
    (hB4c : 1 - d ≤ (3 - (2 - a1) / b) ^ 2)
    (hB4c0 : 0 ≤ 3 - (2 - a1) / b) :
    ((degree V u : ℝ) + (degree V v : ℝ)) / 2 ≤ 5675 / 1000 * (k : ℝ) := by
  have hr12_u := radius12_deg_bound hV u
  have hr12_v := radius12_deg_bound hV v
  have hpt : ∀ z ∈ V,
      ((if Adj z u then (1 : ℝ) else 0) + (if Adj z v then (1 : ℝ) else 0)) / 2 ≤
      a1 * ((if Ru (toLoc z) then (1 : ℝ) else 0) +
        (if Rv (toLoc z) then (1 : ℝ) else 0)) / 2 +
      a2 * (if Ruv (toLoc z) then (1 : ℝ) else 0) +
      b * ((if Adj z u then 2 - edist z u else 0) +
        (if Adj z v then 2 - edist z v else 0)) / 2 := by
    intro z _
    by_cases hu : Adj z u <;> by_cases hv : Adj z v
    · simp only [hu, hv, ite_true]
      have hdu_le : sqdist z u ≤ 1 := hu.2
      have hdv_le : sqdist z v ≤ 1 := hv.2
      have hedu_le := edist_le_one_of_sqdist hdu_le
      have hedv_le := edist_le_one_of_sqdist hdv_le
      have hdu_abs : ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
        rw [hloc_du z] at hdu_le; rwa [sq_abs]
      have hdv_abs : ((toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
        rw [hloc_dv z] at hdv_le; rwa [sq_abs]
      have hedu_abs : edist z u =
          Real.sqrt (((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
        unfold edist; rw [hloc_du z, sq_abs]
      have hedv_abs : edist z v =
          Real.sqrt (((toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
        unfold edist; rw [hloc_dv z, sq_abs]
      by_cases hru : Ru (toLoc z) <;> by_cases hrv : Rv (toLoc z)
      · simp only [hru, hrv, ite_true]
        have hnn : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith only [ha2, hb_pos, hsum1, hedu_le, hedv_le, hnn]
      · simp only [hru, hrv, ite_true, ite_false, add_zero]
        obtain ⟨hav, hnotv⟩ := hnotRv z hdv_le hrv
        rw [hloc_dv z] at hnotv
        have hnotv' : Real.sqrt 3 * |(toLoc z).2| <
            (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 + (d / 2 - (toLoc z).1) := by
          rw [sq_abs]; linarith
        by_cases hruv : Ruv (toLoc z)
        · simp only [hruv, ite_true, mul_one]
          have h4b := lp4_case_4b hd_lo hd75 (abs_nonneg _) hdv_abs hav hnotv' hB4b1 hB4b
          have hdiv : (2 - a1 - 2 * a2) / b ≤ 4 - (edist z u + edist z v) := by
            rw [hedu_abs, hedv_abs]; linarith
          have hmul := (div_le_iff₀ hb_pos).mp hdiv
          linarith
        · simp only [hruv, ite_false, mul_zero, add_zero]
          have hw4 := lp4_w4_holds hd_lo hd75 hh_pos hh_sq (abs_nonneg _) hdu_abs hdv_abs
            hav hnotv'
          have hw4p : 1 < ((toLoc z).1 - 1 / 2) ^ 2 + (|(toLoc z).2| - h) ^ 2 := by
            by_contra hle; push Not at hle
            apply hruv
            refine hRuv_iff (toLoc z) ?_ ?_ ⟨hw4, hle⟩
            · rw [← hloc_u, hloc_dist]; exact hdu_le
            · rw [← hloc_v, hloc_dist]; exact hdv_le
          have h4c := lp4_case_4c hd_lo hd75 hh_pos hh_sq (abs_nonneg _) hdv_abs hav hw4p
          have hedu_c : edist z u ≤ 3 - (2 - a1) / b := by
            rw [hedu_abs, Real.sqrt_le_iff]
            exact ⟨hB4c0, le_trans h4c hB4c⟩
          have hdiv : (2 - a1) / b ≤ 4 - edist z u - edist z v := by linarith
          have hmul := (div_le_iff₀ hb_pos).mp hdiv
          linarith
      · simp only [hru, hrv, ite_true, ite_false, zero_add]
        obtain ⟨hau, hnotu⟩ := hnotRu z hdu_le hru
        rw [hloc_du z] at hnotu
        have hnotu' : Real.sqrt 3 * |(toLoc z).2| <
            (d / 2 - (-(toLoc z).1)) ^ 2 + |(toLoc z).2| ^ 2 + (d / 2 - (-(toLoc z).1)) := by
          rw [sq_abs]; linarith
        have hdu_fl : (-(toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          have : (-(toLoc z).1 - d / 2) ^ 2 = ((toLoc z).1 + d / 2) ^ 2 := by ring
          linarith
        have hdv_fl : (-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          have : (-(toLoc z).1 + d / 2) ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by ring
          linarith
        by_cases hruv : Ruv (toLoc z)
        · simp only [hruv, ite_true, mul_one]
          have h4b := lp4_case_4b (x := -(toLoc z).1) hd_lo hd75 (abs_nonneg _) hdu_fl
            (by linarith) hnotu' hB4b1 hB4b
          have he1 : edist z u =
              Real.sqrt ((-(toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
            rw [hedu_abs]; congr 1; ring
          have he2 : edist z v =
              Real.sqrt ((-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
            rw [hedv_abs]; congr 1; ring
          have hdiv : (2 - a1 - 2 * a2) / b ≤ 4 - (edist z u + edist z v) := by
            rw [he1, he2]; linarith
          have hmul := (div_le_iff₀ hb_pos).mp hdiv
          linarith
        · simp only [hruv, ite_false, mul_zero, add_zero]
          have hw4 := lp4_w4_holds (x := -(toLoc z).1) hd_lo hd75 hh_pos hh_sq (abs_nonneg _)
            hdv_fl hdu_fl (by linarith) hnotu'
          have hw4p : 1 < (-(toLoc z).1 - 1 / 2) ^ 2 + (|(toLoc z).2| - h) ^ 2 := by
            by_contra hle; push Not at hle
            apply hruv
            have h1' : ((toLoc z).1 + 1 / 2) ^ 2 + (|(toLoc z).2| - h) ^ 2 ≤ 1 := by
              have : ((toLoc z).1 + 1 / 2) ^ 2 = (-(toLoc z).1 - 1 / 2) ^ 2 := by ring
              linarith
            have h2' : ((toLoc z).1 - 1 / 2) ^ 2 + (|(toLoc z).2| - h) ^ 2 ≤ 1 := by
              have : ((toLoc z).1 - 1 / 2) ^ 2 = (-(toLoc z).1 + 1 / 2) ^ 2 := by ring
              linarith
            refine hRuv_iff (toLoc z) ?_ ?_ ⟨h1', h2'⟩
            · rw [← hloc_u, hloc_dist]; exact hdu_le
            · rw [← hloc_v, hloc_dist]; exact hdv_le
          have h4c := lp4_case_4c (x := -(toLoc z).1) hd_lo hd75 hh_pos hh_sq (abs_nonneg _)
            hdu_fl (by linarith) hw4p
          have hedv_c : edist z v ≤ 3 - (2 - a1) / b := by
            have he2 : edist z v =
                Real.sqrt ((-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2) := by
              rw [hedv_abs]; congr 1; ring
            rw [he2, Real.sqrt_le_iff]
            exact ⟨hB4c0, le_trans h4c hB4c⟩
          have hdiv : (2 - a1) / b ≤ 4 - edist z u - edist z v := by linarith
          have hmul := (div_le_iff₀ hb_pos).mp hdiv
          linarith
      · simp only [hru, hrv, ite_false, add_zero]
        obtain ⟨hau, hnotu⟩ := hnotRu z hdu_le hru
        obtain ⟨hav, hnotv⟩ := hnotRv z hdv_le hrv
        rw [hloc_du z] at hnotu
        rw [hloc_dv z] at hnotv
        have hnotu' : Real.sqrt 3 * |(toLoc z).2| <
            ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 + ((toLoc z).1 + d / 2) := by
          rw [sq_abs]; linarith
        have hnotv' : Real.sqrt 3 * |(toLoc z).2| <
            (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 + (d / 2 - (toLoc z).1) := by
          rw [sq_abs]; linarith
        have hdv_fl : (-(toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          have : (-(toLoc z).1 + d / 2) ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by ring
          linarith
        have hdu_fl : (-(toLoc z).1 - d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          have : (-(toLoc z).1 - d / 2) ^ 2 = ((toLoc z).1 + d / 2) ^ 2 := by ring
          linarith
        have hnotu_fl : Real.sqrt 3 * |(toLoc z).2| <
            (d / 2 - -(toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 + (d / 2 - -(toLoc z).1) := by
          have : (d / 2 - -(toLoc z).1) ^ 2 + (d / 2 - -(toLoc z).1) =
              ((toLoc z).1 + d / 2) ^ 2 + ((toLoc z).1 + d / 2) := by ring
          linarith
        have hdu_lb := not_four_lower_bound hau (abs_nonneg _) hdu_abs hnotu'
        have hdv_abs' : (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
          have : (d / 2 - (toLoc z).1) ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by ring
          linarith
        have hdv_lb := not_four_lower_bound hav (abs_nonneg _) hdv_abs' hnotv'
        have hw4 := lp4_w4_holds hd_lo hd75 hh_pos hh_sq (abs_nonneg _) hdu_abs hdv_abs
          hav hnotv'
        have hw4p := lp4_w4_holds (x := -(toLoc z).1) hd_lo hd75 hh_pos hh_sq (abs_nonneg _)
          hdv_fl hdu_fl (by linarith) hnotu_fl
        have hw4p' : ((toLoc z).1 - 1 / 2) ^ 2 + (|(toLoc z).2| - h) ^ 2 ≤ 1 := by
          have : ((toLoc z).1 - 1 / 2) ^ 2 = (-(toLoc z).1 + 1 / 2) ^ 2 := by ring
          linarith
        have hruv : Ruv (toLoc z) := by
          refine hRuv_iff (toLoc z) ?_ ?_ ⟨hw4, hw4p'⟩
          · rw [← hloc_u, hloc_dist]; exact hdu_le
          · rw [← hloc_v, hloc_dist]; exact hdv_le
        simp only [hruv, ite_true, mul_one]
        have hsum_ed : edist z u + edist z v ≤ 2 * d := by
          have h1 : edist z u ≤ 2 * ((toLoc z).1 + d / 2) := by rw [hedu_abs]; linarith
          have h2 : edist z v ≤ 2 * (d / 2 - (toLoc z).1) := by
            have : edist z v =
                Real.sqrt ((d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2) := by
              rw [hedv_abs]; congr 1; ring
            rw [this]; linarith
          linarith
        have hdiv : 2 * (1 - a2) / b ≤ 4 - (edist z u + edist z v) := by linarith
        have hmul := (div_le_iff₀ hb_pos).mp hdiv
        linarith
    · simp only [hu, hv, ite_true, ite_false, add_zero]
      have hdu_le : sqdist z u ≤ 1 := hu.2
      have hedu_le := edist_le_one_of_sqdist hdu_le
      by_cases hzv : z = v
      · subst hzv
        have hrv : Rv (toLoc z) := by rw [hloc_v]; exact hRv_center
        simp only [hrv, ite_true]
        have hnn1 : 0 ≤ if Ru (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith only [ha1, ha2, hb_pos, hsum1, hedu_le, hnn1, hnn2]
      · have hru : Ru (toLoc z) := by
          by_contra hnot
          obtain ⟨hau, hnotu⟩ := hnotRu z hdu_le hnot
          have hdu_abs : ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
            rw [hloc_du z] at hdu_le; rwa [sq_abs]
          have hnotu' : Real.sqrt 3 * |(toLoc z).2| <
              ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 + ((toLoc z).1 + d / 2) := by
            rw [hloc_du z] at hnotu; rw [sq_abs]; linarith
          have hau_lb := not_four_lower_bound hau (abs_nonneg _) hdu_abs hnotu'
          have hdv_le : sqdist z v ≤ 1 := by
            rw [hloc_dv z]
            set tu := Real.sqrt (((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2)
            have htu0 : 0 ≤ tu := Real.sqrt_nonneg _
            have htu1 : tu ≤ 1 := Real.sqrt_le_one.mpr hdu_abs
            have htu_sq : tu ^ 2 = ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 :=
              Real.sq_sqrt (by positivity)
            have hid : ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2 =
                ((toLoc z).1 + d / 2) ^ 2 + |(toLoc z).2| ^ 2 -
                2 * d * ((toLoc z).1 + d / 2) + d ^ 2 := by
              rw [sq_abs]; ring
            nlinarith only [hid, htu_sq, hau_lb, htu0, htu1, hd_lo, hd75]
          exact hv ⟨hzv, hdv_le⟩
        simp only [hru, ite_true]
        have hnn1 : 0 ≤ if Rv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith only [ha1, ha2, hb_pos, hsum1, hedu_le, hnn1, hnn2]
    · simp only [hu, hv, ite_true, ite_false, zero_add]
      have hdv_le : sqdist z v ≤ 1 := hv.2
      have hedv_le := edist_le_one_of_sqdist hdv_le
      by_cases hzu : z = u
      · subst hzu
        have hru : Ru (toLoc z) := by rw [hloc_u]; exact hRu_center
        simp only [hru, ite_true]
        have hnn1 : 0 ≤ if Rv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith only [ha1, ha2, hb_pos, hsum1, hedv_le, hnn1, hnn2]
      · have hrv : Rv (toLoc z) := by
          by_contra hnot
          obtain ⟨hav, hnotv⟩ := hnotRv z hdv_le hnot
          have hdv_abs : (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 ≤ 1 := by
            rw [hloc_dv z] at hdv_le
            have : (d / 2 - (toLoc z).1) ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by ring
            rw [sq_abs]; linarith
          have hnotv' : Real.sqrt 3 * |(toLoc z).2| <
              (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 + (d / 2 - (toLoc z).1) := by
            rw [hloc_dv z] at hnotv
            have : (d / 2 - (toLoc z).1) ^ 2 = ((toLoc z).1 - d / 2) ^ 2 := by ring
            rw [sq_abs]; linarith
          have hav_lb := not_four_lower_bound hav (abs_nonneg _) hdv_abs hnotv'
          have hdu_le : sqdist z u ≤ 1 := by
            rw [hloc_du z]
            set tv := Real.sqrt ((d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2)
            have htv0 : 0 ≤ tv := Real.sqrt_nonneg _
            have htv1 : tv ≤ 1 := Real.sqrt_le_one.mpr hdv_abs
            have htv_sq : tv ^ 2 = (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 :=
              Real.sq_sqrt (by positivity)
            have hid : ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2 =
                (d / 2 - (toLoc z).1) ^ 2 + |(toLoc z).2| ^ 2 -
                2 * d * (d / 2 - (toLoc z).1) + d ^ 2 := by
              rw [sq_abs]; ring
            nlinarith only [hid, htv_sq, hav_lb, htv0, htv1, hd_lo, hd75]
          exact hu ⟨hzu, hdu_le⟩
        simp only [hrv, ite_true]
        have hnn1 : 0 ≤ if Ru (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have hnn2 : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        nlinarith only [ha1, ha2, hb_pos, hsum1, hedv_le, hnn1, hnn2]
    · simp only [hu, hv, ite_false, add_zero]
      have hnn1 : 0 ≤ if Ru (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hnn2 : 0 ≤ if Rv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hnn3 : 0 ≤ if Ruv (toLoc z) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      nlinarith only [ha1, ha2, hnn1, hnn2, hnn3]
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  have hfe1 : ∑ z ∈ V, (if Adj z u then (1 : ℝ) else 0) = (degree V u : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hfe2 : ∑ z ∈ V, (if Adj z v then (1 : ℝ) else 0) = (degree V v : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hfe3 : ∑ z ∈ V, (if Ru (toLoc z) then (1 : ℝ) else 0) =
      ((V.filter (fun z => Ru (toLoc z))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfe4 : ∑ z ∈ V, (if Rv (toLoc z) then (1 : ℝ) else 0) =
      ((V.filter (fun z => Rv (toLoc z))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfe5 : ∑ z ∈ V, (if Ruv (toLoc z) then (1 : ℝ) else 0) =
      ((V.filter (fun z => Ruv (toLoc z))).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfe6 : ∑ z ∈ V, (if Adj z u then 2 - edist z u else 0) =
      ∑ z ∈ V.filter (fun z => Adj z u), (2 - edist z u) := by
    rw [Finset.sum_filter]
  have hfe7 : ∑ z ∈ V, (if Adj z v then 2 - edist z v else 0) =
      ∑ z ∈ V.filter (fun z => Adj z v), (2 - edist z v) := by
    rw [Finset.sum_filter]
  rw [hfe1, hfe2, hfe3, hfe4, hfe5, hfe6, hfe7] at hsum
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcomb : a1 * (((V.filter (fun z => Ru (toLoc z))).card : ℝ) +
      ((V.filter (fun z => Rv (toLoc z))).card : ℝ)) / 2 +
      a2 * ((V.filter (fun z => Ruv (toLoc z))).card : ℝ) +
      b * ((∑ z ∈ V.filter (fun z => Adj z u), (2 - edist z u)) +
        (∑ z ∈ V.filter (fun z => Adj z v), (2 - edist z v))) / 2 ≤
      (4 * a1 + 2 * a2 + 6 * b) * (k : ℝ) := by
    nlinarith only [hRu_card, hRv_card, hRuv_card, hr12_u, hr12_v, ha1, ha2, hb_pos]
  have hvk : (4 * a1 + 2 * a2 + 6 * b) * (k : ℝ) ≤ 5675 / 1000 * (k : ℝ) :=
    mul_le_mul_of_nonneg_right hval hk_nn
  linarith

private lemma ad2v_bound_lp4 {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k)
    {u v : ℝ × ℝ} {d : ℝ} (hd_lo : 1 / 2 ≤ d) (hd75 : d ≤ 3 / 4)
    (toLoc : ℝ × ℝ → ℝ × ℝ)
    (hloc_dist : ∀ a b : ℝ × ℝ, sqdist (toLoc a) (toLoc b) = sqdist a b)
    (hloc_u : toLoc u = (-d / 2, 0)) (hloc_v : toLoc v = (d / 2, 0))
    (hloc_du : ∀ z, sqdist z u = ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2)
    (hloc_dv : ∀ z, sqdist z v = ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2) :
    ((degree V u : ℝ) + (degree V v : ℝ)) / 2 ≤ 5675 / 1000 * (k : ℝ) := by
  have hreul_card : ∀ (c : ℝ × ℝ) (θ : ℝ),
      ((V.filter (fun z => toLoc z ∈ reuleaux c θ)).card : ℝ) ≤ (k : ℝ) := by
    intro c θ
    exact_mod_cast clique_card_le_of_diam_le_one hV (fun z => toLoc z ∈ reuleaux c θ)
      (fun a b ha hb => by rw [← hloc_dist a b]; exact reuleaux_diam_le_one c θ ha hb)
  set h := Real.sqrt (1 - (1 + d) ^ 2 / 4)
  have hh_sq : h ^ 2 = 1 - (1 + d) ^ 2 / 4 := Real.sq_sqrt (by nlinarith only [hd_lo, hd75])
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by nlinarith only [hd_lo, hd75])
  let Ru : ℝ × ℝ → Prop := fun z =>
    z ∈ reuleaux (-d / 2, 0) (Real.pi / 3) ∨
    z ∈ reuleaux (-d / 2, 0) (2 * Real.pi / 3) ∨
    z ∈ reuleaux (-d / 2, 0) (-2 * Real.pi / 3) ∨
    z ∈ reuleaux (-d / 2, 0) (-Real.pi)
  let Rv : ℝ × ℝ → Prop := fun z =>
    z ∈ reuleaux (d / 2, 0) (Real.pi / 3) ∨
    z ∈ reuleaux (d / 2, 0) 0 ∨
    z ∈ reuleaux (d / 2, 0) (-Real.pi / 3) ∨
    z ∈ reuleaux (d / 2, 0) (-2 * Real.pi / 3)
  let RuvTop : ℝ × ℝ → Prop := fun z =>
    0 ≤ z.2 ∧ sqdist z (-d / 2, 0) ≤ 1 ∧ sqdist z (d / 2, 0) ≤ 1 ∧
    sqdist z (-1 / 2, h) ≤ 1 ∧ sqdist z (1 / 2, h) ≤ 1
  let RuvBot : ℝ × ℝ → Prop := fun z =>
    z.2 ≤ 0 ∧ sqdist z (-d / 2, 0) ≤ 1 ∧ sqdist z (d / 2, 0) ≤ 1 ∧
    sqdist z (-1 / 2, -h) ≤ 1 ∧ sqdist z (1 / 2, -h) ≤ 1
  let Ruv : ℝ × ℝ → Prop := fun z => RuvTop z ∨ RuvBot z
  have hRu_card : ((V.filter (fun z => Ru (toLoc z))).card : ℝ) ≤ 4 * (k : ℝ) := by
    have hnat : ((V.filter (fun z => Ru (toLoc z))).card : ℝ) ≤
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 3))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (2 * Real.pi / 3))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-2 * Real.pi / 3))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-Real.pi))).card : ℝ) := by
      exact_mod_cast card_filter_or4 V
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (Real.pi / 3))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (2 * Real.pi / 3))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-2 * Real.pi / 3))
        (fun z => toLoc z ∈ reuleaux (-d / 2, 0) (-Real.pi))
    linarith [hreul_card (-d / 2, 0) (Real.pi / 3), hreul_card (-d / 2, 0) (2 * Real.pi / 3),
      hreul_card (-d / 2, 0) (-2 * Real.pi / 3), hreul_card (-d / 2, 0) (-Real.pi)]
  have hRv_card : ((V.filter (fun z => Rv (toLoc z))).card : ℝ) ≤ 4 * (k : ℝ) := by
    have hnat : ((V.filter (fun z => Rv (toLoc z))).card : ℝ) ≤
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 3))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) 0)).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 3))).card : ℝ) +
        ((V.filter (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-2 * Real.pi / 3))).card : ℝ) := by
      exact_mod_cast card_filter_or4 V
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (Real.pi / 3))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) 0)
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-Real.pi / 3))
        (fun z => toLoc z ∈ reuleaux (d / 2, 0) (-2 * Real.pi / 3))
    linarith [hreul_card (d / 2, 0) (Real.pi / 3), hreul_card (d / 2, 0) 0,
      hreul_card (d / 2, 0) (-Real.pi / 3), hreul_card (d / 2, 0) (-2 * Real.pi / 3)]
  have hRuv_card : ((V.filter (fun z => Ruv (toLoc z))).card : ℝ) ≤ 2 * (k : ℝ) := by
    have htop_nat : (V.filter (fun z => RuvTop (toLoc z))).card ≤ k :=
      clique_card_le_of_diam_le_one hV (fun z => RuvTop (toLoc z))
        (fun a b ha hb => by
          rw [← hloc_dist a b]
          exact ruv_top_diam hd_lo hh_pos hh_sq ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
            hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2)
    have hbot_nat : (V.filter (fun z => RuvBot (toLoc z))).card ≤ k :=
      clique_card_le_of_diam_le_one hV (fun z => RuvBot (toLoc z))
        (fun a b ha hb => by
          rw [← hloc_dist a b]
          have hfl : sqdist (toLoc a) (toLoc b) =
              sqdist ((toLoc a).1, -(toLoc a).2) ((toLoc b).1, -(toLoc b).2) := by
            unfold sqdist; ring
          rw [hfl]
          refine ruv_top_diam hd_lo hh_pos hh_sq (by linarith [ha.1])
            (by have h1 := ha.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := ha.2.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := ha.2.2.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := ha.2.2.2.2; unfold sqdist at h1 ⊢; linarith)
            (by linarith [hb.1])
            (by have h1 := hb.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := hb.2.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := hb.2.2.2.1; unfold sqdist at h1 ⊢; linarith)
            (by have h1 := hb.2.2.2.2; unfold sqdist at h1 ⊢; linarith))
    have hc : (V.filter (fun z => Ruv (toLoc z))).card ≤
        (V.filter (fun z => RuvTop (toLoc z))).card +
        (V.filter (fun z => RuvBot (toLoc z))).card :=
      card_filter_or V (fun z => RuvTop (toLoc z)) (fun z => RuvBot (toLoc z))
    have hle : (V.filter (fun z => Ruv (toLoc z))).card ≤ k + k := by omega
    have hreal : ((V.filter (fun z => Ruv (toLoc z))).card : ℝ) ≤ ((k + k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hreal
    linarith
  have hnotRu : ∀ z : ℝ × ℝ, sqdist z u ≤ 1 → ¬ Ru (toLoc z) →
      0 < (toLoc z).1 + d / 2 ∧
      Real.sqrt 3 * |(toLoc z).2| < sqdist z u + ((toLoc z).1 + d / 2) := by
    intro z hzu hnot
    rw [hloc_du z] at hzu ⊢
    set x := (toLoc z).1
    set y := (toLoc z).2
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      by_contra hc
      have hcov := cover_four_reuleaux hzu hy hc
      apply hnot
      rcases hcov with h1 | h2
      · left; exact (trans_reuleaux_u d (Real.pi / 3) (x, y)).mpr h1
      · right; left; exact (trans_reuleaux_u d (2 * Real.pi / 3) (x, y)).mpr h2
    · rw [abs_of_neg hy]
      by_contra hc
      have hsq' : (x + d / 2) ^ 2 + (-y) ^ 2 ≤ 1 := by nlinarith only [hzu]
      have hc' : ¬ (0 < x + d / 2 ∧
          Real.sqrt 3 * (-y) < (x + d / 2) ^ 2 + (-y) ^ 2 + (x + d / 2)) := by
        intro h; apply hc; exact ⟨h.1, by nlinarith only [h.2]⟩
      have hcov := cover_four_reuleaux hsq' (by linarith) hc'
      apply hnot
      rcases hcov with h1 | h2
      · right; right; left
        have h1' := (refl_reuleaux (0, 0) (Real.pi / 3) (x + d / 2, -y)).mpr h1
        have : -(Real.pi / 3) - Real.pi / 3 = -2 * Real.pi / 3 := by ring
        rw [this] at h1'
        have h1'' : (x + d / 2, y) ∈ reuleaux (0, 0) (-2 * Real.pi / 3) := by simpa using h1'
        exact (trans_reuleaux_u d (-2 * Real.pi / 3) (x, y)).mpr h1''
      · right; right; right
        have h2' := (refl_reuleaux (0, 0) (2 * Real.pi / 3) (x + d / 2, -y)).mpr h2
        have : -(2 * Real.pi / 3) - Real.pi / 3 = -Real.pi := by ring
        rw [this] at h2'
        have h2'' : (x + d / 2, y) ∈ reuleaux (0, 0) (-Real.pi) := by simpa using h2'
        exact (trans_reuleaux_u d (-Real.pi) (x, y)).mpr h2''
  have hnotRv : ∀ z : ℝ × ℝ, sqdist z v ≤ 1 → ¬ Rv (toLoc z) →
      0 < d / 2 - (toLoc z).1 ∧
      Real.sqrt 3 * |(toLoc z).2| < sqdist z v + (d / 2 - (toLoc z).1) := by
    intro z hzv hnot
    rw [hloc_dv z] at hzv ⊢
    set x := (toLoc z).1
    set y := (toLoc z).2
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      by_contra hc
      have hsq' : (-x + d / 2) ^ 2 + y ^ 2 ≤ 1 := by nlinarith only [hzv]
      have hc' : ¬ (0 < -x + d / 2 ∧
          Real.sqrt 3 * y < (-x + d / 2) ^ 2 + y ^ 2 + (-x + d / 2)) := by
        intro h; apply hc; exact ⟨by linarith, by nlinarith only [h.2]⟩
      have hcov := cover_four_reuleaux hsq' hy hc'
      apply hnot
      rcases hcov with h1 | h2
      · left
        have h1' := (flipx_reuleaux_v d (Real.pi / 3) (x, y)).mp h1
        have : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
        rwa [this] at h1'
      · right; left
        have h2' := (flipx_reuleaux_v d (2 * Real.pi / 3) (x, y)).mp h2
        have : 2 * Real.pi / 3 - 2 * Real.pi / 3 = 0 := by ring
        rwa [this] at h2'
    · rw [abs_of_neg hy]
      by_contra hc
      have hsq' : (-x + d / 2) ^ 2 + (-y) ^ 2 ≤ 1 := by nlinarith only [hzv]
      have hc' : ¬ (0 < -x + d / 2 ∧
          Real.sqrt 3 * (-y) < (-x + d / 2) ^ 2 + (-y) ^ 2 + (-x + d / 2)) := by
        intro h; apply hc; exact ⟨by linarith, by nlinarith only [h.2]⟩
      have hcov := cover_four_reuleaux hsq' (by linarith) hc'
      apply hnot
      rcases hcov with h1 | h2
      · right; right; right
        have h1a := (flipx_reuleaux_v d (Real.pi / 3) (x, -y)).mp h1
        have h1b := (refl_reuleaux (d / 2, 0) (Real.pi / 3) (x, -y)).mpr (by
          have : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
          rwa [this] at h1a)
        have : -(Real.pi / 3) - Real.pi / 3 = -2 * Real.pi / 3 := by ring
        rw [this] at h1b
        simpa using h1b
      · right; right; left
        have h2a := (flipx_reuleaux_v d (2 * Real.pi / 3) (x, -y)).mp h2
        have h2b := (refl_reuleaux (d / 2, 0) 0 (x, -y)).mpr (by
          have : 2 * Real.pi / 3 - 2 * Real.pi / 3 = 0 := by ring
          rwa [this] at h2a)
        have : -(0 : ℝ) - Real.pi / 3 = -Real.pi / 3 := by ring
        rw [this] at h2b
        simpa using h2b
  have hRu_center : Ru (-d / 2, 0) := Or.inl (reuleaux_center_mem _ _)
  have hRv_center : Rv (d / 2, 0) := Or.inl (reuleaux_center_mem _ _)
  have hRuv_iff : ∀ p : ℝ × ℝ, sqdist p (-d / 2, 0) ≤ 1 → sqdist p (d / 2, 0) ≤ 1 →
      ((p.1 + 1 / 2) ^ 2 + (|p.2| - h) ^ 2 ≤ 1 ∧ (p.1 - 1 / 2) ^ 2 + (|p.2| - h) ^ 2 ≤ 1) →
      Ruv p := by
    intro p hpu hpv ⟨hw4, hw4p⟩
    rcases le_or_gt 0 p.2 with hy | hy
    · left
      rw [abs_of_nonneg hy] at hw4 hw4p
      refine ⟨hy, hpu, hpv, ?_, ?_⟩ <;> unfold sqdist <;> linarith
    · right
      rw [abs_of_neg hy] at hw4 hw4p
      refine ⟨le_of_lt hy, hpu, hpv, ?_, ?_⟩ <;> unfold sqdist <;> linarith
  have hrun := lp4_run hV hd_lo hd75 hh_pos hh_sq toLoc hloc_dist hloc_u hloc_v hloc_du hloc_dv
    Ru Rv Ruv hRu_center hRv_center hRuv_iff hRu_card hRv_card hRuv_card hnotRu hnotRv
  by_cases hd56 : d ≤ 56 / 100
  · exact hrun (2265 / 10000) (625 / 10000) (7740 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by
        have hm := mul_nonneg (by linarith : 0 ≤ d - 1 / 2) (by linarith : 0 ≤ 56 / 100 - d)
        nlinarith only [hm, hd_lo, hd56])
      (by norm_num) (by linarith) (by norm_num)
  · by_cases hd65 : d ≤ 65 / 100
    · exact hrun (2527 / 10000) (811 / 10000) (7480 / 10000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith)
        (by
          have hm := mul_nonneg (by linarith : 0 ≤ d - 56 / 100) (by linarith : 0 ≤ 65 / 100 - d)
          nlinarith only [hm, hd56, hd65])
        (by norm_num) (by linarith) (by norm_num)
    · exact hrun (2905 / 10000) (1150 / 10000) (7100 / 10000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith)
        (by
          have hm := mul_nonneg (by linarith : 0 ≤ d - 65 / 100) (by linarith : 0 ≤ 3 / 4 - d)
          nlinarith only [hm, hd65, hd75])
        (by norm_num) (by linarith) (by norm_num)

private lemma ad2v_bound {V : Finset (ℝ × ℝ)} {k : ℕ} (hV : CliqueBound V k)
    {u v : ℝ × ℝ} (hlo : 1 / 4 ≤ sqdist u v) (hhi : sqdist u v ≤ 1) :
    ((degree V u : ℝ) + (degree V v : ℝ)) / 2 ≤ 5675 / 1000 * (k : ℝ) := by
  set d := edist u v
  have hd_sq : d ^ 2 = sqdist u v := edist_sq u v
  have hd_lo : 1 / 2 ≤ d := by nlinarith only [hd_sq, hlo, edist_nonneg u v]
  have hd_hi : d ≤ 1 := edist_le_one_of_sqdist hhi
  have hd_pos : 0 < d := by linarith
  set mx := (u.1 + v.1) / 2
  set my := (u.2 + v.2) / 2
  set ux := (v.1 - u.1) / d
  set uy := (v.2 - u.2) / d
  have hu_unit : ux ^ 2 + uy ^ 2 = 1 := by
    dsimp only [ux, uy]
    have : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = d ^ 2 := by unfold sqdist at hd_sq; linarith
    field_simp; linarith
  let toLoc : ℝ × ℝ → ℝ × ℝ := fun z =>
    ((z.1 - mx) * ux + (z.2 - my) * uy, -(z.1 - mx) * uy + (z.2 - my) * ux)
  have hloc_dist : ∀ a b : ℝ × ℝ, sqdist (toLoc a) (toLoc b) = sqdist a b := by
    intro a b
    unfold sqdist toLoc
    have hid :
        ((a.1 - mx) * ux + (a.2 - my) * uy - ((b.1 - mx) * ux + (b.2 - my) * uy)) ^ 2 +
        (-(a.1 - mx) * uy + (a.2 - my) * ux - (-(b.1 - mx) * uy + (b.2 - my) * ux)) ^ 2 =
        (ux ^ 2 + uy ^ 2) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by ring
    rw [hid, hu_unit, one_mul]
  have hloc_u : toLoc u = (-d / 2, 0) := by
    have hsq' : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = d ^ 2 := by unfold sqdist at hd_sq; linarith
    ext <;> simp only [toLoc, mx, my, ux, uy] <;> field_simp <;> linarith
  have hloc_v : toLoc v = (d / 2, 0) := by
    have hsq' : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = d ^ 2 := by unfold sqdist at hd_sq; linarith
    ext <;> simp only [toLoc, mx, my, ux, uy] <;> field_simp <;> linarith
  have hloc_du : ∀ z, sqdist z u = ((toLoc z).1 + d / 2) ^ 2 + (toLoc z).2 ^ 2 := by
    intro z; rw [← hloc_dist z u, hloc_u]; unfold sqdist; ring
  have hloc_dv : ∀ z, sqdist z v = ((toLoc z).1 - d / 2) ^ 2 + (toLoc z).2 ^ 2 := by
    intro z; rw [← hloc_dist z v, hloc_v]; unfold sqdist; ring
  by_cases hcase : 74 / 100 ≤ d
  · exact ad2v_bound_lp5 hV hcase hd_hi toLoc hloc_dist hloc_u hloc_v hloc_du hloc_dv
  · exact ad2v_bound_lp4 hV hd_lo (by linarith) toLoc hloc_dist hloc_u hloc_v hloc_du hloc_dv

end UnitDiskAverageDegreeUpper

theorem BR.solution : Boundless.Problems.Curated.UnitDiskAverageDegree.Upper := by
  classical
  open UnitDiskAverageDegreeUpper Boundless.Problems.Curated.UnitDiskAverageDegree in
  intro V k hV
  by_cases hVe : V = ∅
  · subst hVe
    simp
  have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVe
  obtain ⟨v₀, hv₀⟩ := hVne
  have hk_ge1 : 1 ≤ k := by
    have hcl := hV {v₀} (Finset.singleton_subset_iff.mpr hv₀) (by
      intro a ha b hb hne
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
      exact (hne rfl).elim)
    simpa using hcl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set eps : ℝ := 325 / 1000
  set thresh : ℝ := 5675 / 1000
  let send : ℝ × ℝ → ℝ × ℝ → ℝ := fun u v =>
    if Adj u v ∧ (degree V u : ℝ) < thresh * (k : ℝ) ∧ 0 < degree V u then
      (thresh * (k : ℝ) - (degree V u : ℝ)) / (degree V u : ℝ)
    else 0
  have hcharge_sum :
      ∑ v ∈ V, ((degree V v : ℝ) + ∑ u ∈ V, send v u - ∑ u ∈ V, send u v) =
      ∑ v ∈ V, (degree V v : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcomm : ∑ v ∈ V, ∑ u ∈ V, send v u = ∑ v ∈ V, ∑ u ∈ V, send u v := Finset.sum_comm
    linarith
  have hcharge_bound : ∀ v ∈ V,
      (degree V v : ℝ) + (∑ u ∈ V, send v u) - (∑ u ∈ V, send u v) ≤ 568 / 100 * (k : ℝ) := by
    intro v hvV
    have hsend_nn : ∀ a b, 0 ≤ send a b := by
      intro a b
      dsimp only [send]
      split_ifs with h
      · exact div_nonneg (by linarith [h.2.1]) (Nat.cast_nonneg _)
      · exact le_refl 0
    by_cases hlow : (degree V v : ℝ) ≤ thresh * (k : ℝ)
    · have hrec : ∑ u ∈ V, send v u ≤ thresh * (k : ℝ) - (degree V v : ℝ) := by
        by_cases hlt : (degree V v : ℝ) < thresh * (k : ℝ) ∧ 0 < degree V v
        · have heq : ∑ u ∈ V, send v u =
              ∑ u ∈ V.filter (fun u => Adj v u),
                (thresh * (k : ℝ) - (degree V v : ℝ)) / (degree V v : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun u _ => rfl
            ext u
            simp only [Finset.mem_filter, hlt.1, hlt.2, and_true]
          have hsym_card : (V.filter (fun u => Adj v u)).card = degree V v := by
            unfold degree
            refine Finset.card_bij (fun u _ => u) ?_ (fun _ _ _ _ h => h) ?_
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huV, hne, hsq⟩
              exact Finset.mem_filter.mpr ⟨huV, hne.symm, by linarith⟩
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huV, hne, hsq⟩
              exact ⟨u, Finset.mem_filter.mpr ⟨huV, hne.symm, by linarith⟩, rfl⟩
          rw [heq, Finset.sum_const, hsym_card, nsmul_eq_mul]
          have hdp : (0 : ℝ) < (degree V v : ℝ) := by exact_mod_cast hlt.2
          field_simp
          exact le_refl _
        · have hzero : ∀ u ∈ V, send v u = 0 := by
            intro u _
            dsimp only [send]
            split_ifs with h
            · exact (hlt ⟨h.2.1, h.2.2⟩).elim
            · rfl
          rw [Finset.sum_eq_zero hzero]
          linarith
      have hgive : 0 ≤ ∑ u ∈ V, send u v := Finset.sum_nonneg fun u _ => hsend_nn u v
      dsimp only [thresh] at hrec
      linarith
    · push Not at hlow
      have hrec0 : ∑ u ∈ V, send v u = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only [send]
        split_ifs with h
        · linarith [h.2.1]
        · rfl
      set δ : ℝ := (degree V v : ℝ) / (k : ℝ) - thresh
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        have : thresh < (degree V v : ℝ) / (k : ℝ) := (lt_div_iff₀ hk_pos).mpr hlow
        linarith
      have hdeg_le6 : (degree V v : ℝ) ≤ 6 * (k : ℝ) := by
        have hclose := deg_close_bound hV v
        have hnn : (0 : ℝ) ≤
            ((V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)).card : ℝ) / 2 := by positivity
        linarith
      have hδ_le : δ ≤ eps := by
        dsimp only [δ, eps, thresh]
        have : (degree V v : ℝ) / (k : ℝ) ≤ 6 := (div_le_iff₀ hk_pos).mpr hdeg_le6
        linarith
      have hdeg_eq : (degree V v : ℝ) = (thresh + δ) * (k : ℝ) := by
        dsimp only [δ]
        field_simp
        ring
      set Dfar := V.filter (fun u => Adj u v ∧ 1 / 4 < sqdist u v)
      have hDfar_card : (6 - 3 * eps + 3 * δ) * (k : ℝ) ≤ (Dfar.card : ℝ) := by
        have hclose := deg_close_bound hV v
        have hpart : (V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)).card + Dfar.card =
            degree V v := by
          unfold degree
          have hdisj : Disjoint (V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)) Dfar := by
            refine Finset.disjoint_filter.mpr fun u _ h1 h2 => ?_
            linarith [h1.2, h2.2]
          have hunion : V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4) ∪ Dfar =
              V.filter (fun u => Adj u v) := by
            ext u
            simp only [Dfar, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨huV, hadj, _⟩ | ⟨huV, hadj, _⟩) <;> exact ⟨huV, hadj⟩
            · rintro ⟨huV, hadj⟩
              rcases le_or_gt (sqdist u v) (1 / 4) with h | h
              · exact Or.inl ⟨huV, hadj, h⟩
              · exact Or.inr ⟨huV, hadj, h⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hpart_r : ((V.filter (fun u => Adj u v ∧ sqdist u v ≤ 1 / 4)).card : ℝ) +
            (Dfar.card : ℝ) = (degree V v : ℝ) := by exact_mod_cast hpart
        dsimp only [eps, thresh] at hdeg_eq ⊢
        linarith
      have hgive_lb : (Dfar.card : ℝ) * (δ / (thresh - δ)) ≤ ∑ u ∈ V, send u v := by
        have hsub : Dfar ⊆ V := Finset.filter_subset _ V
        have h1 : ∑ u ∈ Dfar, (δ / (thresh - δ)) ≤ ∑ u ∈ Dfar, send u v := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_filter.mp hu with ⟨_, hadj, hfar⟩
          have h2v := ad2v_bound hV (le_of_lt hfar) hadj.2
          have hdu_le : (degree V u : ℝ) ≤ (thresh - δ) * (k : ℝ) := by
            dsimp only [thresh] at hdeg_eq ⊢
            linarith
          have hdu_pos : 0 < degree V u := by
            have hv_in : v ∈ V.filter (fun w => Adj w u) := by
              refine Finset.mem_filter.mpr ⟨hvV, hadj.1.symm, ?_⟩
              have := hadj.2
              linarith
            exact Finset.card_pos.mpr ⟨v, hv_in⟩
          have hdu_lt : (degree V u : ℝ) < thresh * (k : ℝ) := by
            nlinarith only [hdu_le, hδ_pos, hk_pos]
          simp only [send, hadj, hdu_lt, hdu_pos, and_self, ite_true]
          have hdu_rpos : (0 : ℝ) < (degree V u : ℝ) := by exact_mod_cast hdu_pos
          have hden_pos : 0 < thresh - δ := by dsimp only [thresh, eps] at hδ_le ⊢; linarith
          rw [div_le_div_iff₀ hden_pos hdu_rpos]
          have hmul : δ * (degree V u : ℝ) ≤ δ * ((thresh - δ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdu_le (le_of_lt hδ_pos)
          have hmul2 : (thresh - δ) * (degree V u : ℝ) ≤ (thresh - δ) * ((thresh - δ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdu_le (le_of_lt hden_pos)
          nlinarith only [hmul, hmul2]
        have h2 : ∑ u ∈ Dfar, send u v ≤ ∑ u ∈ V, send u v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hsend_nn u v
        have h3 : (Dfar.card : ℝ) * (δ / (thresh - δ)) = ∑ _u ∈ Dfar, (δ / (thresh - δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        linarith
      have hden_pos : 0 < thresh - δ := by dsimp only [thresh, eps] at hδ_le ⊢; linarith
      have hgive_lb2 : (6 - 3 * eps + 3 * δ) * (k : ℝ) * (δ / (thresh - δ)) ≤
          ∑ u ∈ V, send u v :=
        le_trans (mul_le_mul_of_nonneg_right hDfar_card
          (div_nonneg (le_of_lt hδ_pos) (le_of_lt hden_pos))) hgive_lb
      have halg : (thresh + δ) - (6 - 3 * eps + 3 * δ) * (δ / (thresh - δ)) ≤ 568 / 100 := by
        have hmul : (thresh + δ - 568 / 100) * (thresh - δ) ≤ (6 - 3 * eps + 3 * δ) * δ := by
          dsimp only [thresh, eps]
          nlinarith only [sq_nonneg (δ - 655 / 8000)]
        have hdiv : thresh + δ - 568 / 100 ≤ (6 - 3 * eps + 3 * δ) * (δ / (thresh - δ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hden_pos]
          exact hmul
        linarith
      have hfinal : (degree V v : ℝ) - ∑ u ∈ V, send u v ≤ 568 / 100 * (k : ℝ) := by
        rw [hdeg_eq]
        have := mul_le_mul_of_nonneg_right halg (le_of_lt hk_pos)
        linarith
      linarith
  have hsum_all := Finset.sum_le_sum hcharge_bound
  rw [hcharge_sum, Finset.sum_const, nsmul_eq_mul] at hsum_all
  have hlhs : ((∑ v ∈ V, degree V v : ℕ) : ℝ) = ∑ v ∈ V, (degree V v : ℝ) := by push_cast; rfl
  have h568 : (5.68 : ℝ) = 568 / 100 := by norm_num
  rw [hlhs, h568]
  linarith
