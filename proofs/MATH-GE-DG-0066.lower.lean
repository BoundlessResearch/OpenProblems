import Boundless.Problems.Curated.ErdosConvexPolygonVertexDistances
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

namespace ErdosConvexPolygonVertexDistancesLower

open Finset Classical
open Boundless.Problems.Curated.ErdosConvexPolygonVertexDistances

noncomputable def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

noncomputable def normSq (u : Plane) : ℝ := dot u u

noncomputable def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

noncomputable def orient (a b c : Plane) : ℝ := cross (b - a) (c - a)

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_sq_eq_normSq (x y : Plane) : dist x y ^ 2 = normSq (x - y) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [normSq, dot, Fin.sum_univ_two, Real.dist_eq]
  ring

lemma normSq_nonneg (u : Plane) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith

lemma normSq_eq_zero_iff (u : Plane) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    apply plane_ext
    · change u 0 = 0
      nlinarith
    · change u 1 = 0
      nlinarith
  · rintro rfl
    simp [normSq, dot]

lemma normSq_pos_of_ne_zero {u : Plane} (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (mt (normSq_eq_zero_iff u).mp hu))

lemma normSq_sub_pos {x y : Plane} (h : x ≠ y) : 0 < normSq (x - y) :=
  normSq_pos_of_ne_zero (sub_ne_zero.mpr h)

lemma dist_eq_iff_normSq (p a b : Plane) :
    dist p a = dist p b ↔ normSq (p - a) = normSq (p - b) := by
  rw [← dist_sq_eq_normSq, ← dist_sq_eq_normSq]
  constructor
  · intro h; rw [h]
  · intro h
    have ha : 0 ≤ dist p a := dist_nonneg
    have hb : 0 ≤ dist p b := dist_nonneg
    nlinarith

lemma dist_lt_iff_normSq (p a b : Plane) :
    dist p a < dist p b ↔ normSq (p - a) < normSq (p - b) := by
  rw [← dist_sq_eq_normSq, ← dist_sq_eq_normSq]
  have ha : 0 ≤ dist p a := dist_nonneg
  have hb : 0 ≤ dist p b := dist_nonneg
  constructor <;> intro h <;> nlinarith

lemma lagrange_id (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = normSq u * normSq v := by
  unfold normSq dot cross
  ring

lemma cauchy_schwarz_sq (u v : Plane) : dot u v ^ 2 ≤ normSq u * normSq v := by
  have h := lagrange_id u v
  nlinarith [sq_nonneg (cross u v)]

lemma cramer_id (u v w : Plane) :
    cross v w • u + cross w u • v + cross u v • w = 0 := by
  apply plane_ext
  · change cross v w * u 0 + cross w u * v 0 + cross u v * w 0 = 0
    unfold cross
    ring
  · change cross v w * u 1 + cross w u * v 1 + cross u v * w 1 = 0
    unfold cross
    ring

lemma cross_anticomm (u v : Plane) : cross u v = -cross v u := by
  unfold cross
  ring

lemma cross_self (u : Plane) : cross u u = 0 := by
  unfold cross
  ring

lemma orient_cyclic (a b c : Plane) : orient a b c = orient b c a := by
  unfold orient cross
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
    (c 0 - b 0) * (a 1 - b 1) - (c 1 - b 1) * (a 0 - b 0)
  ring

lemma orient_swap23 (a b c : Plane) : orient a b c = -orient a c b := by
  unfold orient cross
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
    -((c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0))
  ring

lemma orient_swap12 (a b c : Plane) : orient a b c = -orient b a c := by
  unfold orient cross
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
    -((a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0))
  ring

lemma orient_cab (a b c : Plane) : orient c a b = orient a b c := by
  rw [orient_cyclic, orient_cyclic]

lemma orient_cba (a b c : Plane) : orient c b a = -orient a b c := by
  rw [orient_cyclic, orient_swap12]

lemma orient_self1 (a b : Plane) : orient a b a = 0 := by
  unfold orient cross
  change (b 0 - a 0) * (a 1 - a 1) - (b 1 - a 1) * (a 0 - a 0) = 0
  ring

lemma orient_self2 (a b : Plane) : orient a b b = 0 := by
  unfold orient cross
  change (b 0 - a 0) * (b 1 - a 1) - (b 1 - a 1) * (b 0 - a 0) = 0
  ring

lemma orient_sum_eq (a b c x : Plane) :
    orient a b c = orient x b c + orient a x c + orient a b x := by
  unfold orient cross
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
    ((b 0 - x 0) * (c 1 - x 1) - (b 1 - x 1) * (c 0 - x 0)) +
    ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) +
    ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0))
  ring

lemma orient_barycentric (a b c x : Plane) :
    orient x b c • a + orient a x c • b + orient a b x • c = orient a b c • x := by
  apply plane_ext
  · change orient x b c * a 0 + orient a x c * b 0 + orient a b x * c 0 = orient a b c * x 0
    unfold orient cross
    change ((b 0 - x 0) * (c 1 - x 1) - (b 1 - x 1) * (c 0 - x 0)) * a 0 +
      ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) * b 0 +
      ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) * c 0 =
      ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * x 0
    ring
  · change orient x b c * a 1 + orient a x c * b 1 + orient a b x * c 1 = orient a b c * x 1
    unfold orient cross
    change ((b 0 - x 0) * (c 1 - x 1) - (b 1 - x 1) * (c 0 - x 0)) * a 1 +
      ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) * b 1 +
      ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) * c 1 =
      ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * x 1
    ring

lemma quad_orient_id (a x z b p : Plane) :
    (orient x b a - orient x b z) * orient x z p =
      (-orient x b z) * orient a z p + (-orient a z x) * orient x b p +
        orient a z x * orient x b z := by
  unfold orient cross
  change (((b 0 - x 0) * (a 1 - x 1) - (b 1 - x 1) * (a 0 - x 0)) -
      ((b 0 - x 0) * (z 1 - x 1) - (b 1 - x 1) * (z 0 - x 0))) *
      ((z 0 - x 0) * (p 1 - x 1) - (z 1 - x 1) * (p 0 - x 0)) =
    (-((b 0 - x 0) * (z 1 - x 1) - (b 1 - x 1) * (z 0 - x 0))) *
      ((z 0 - a 0) * (p 1 - a 1) - (z 1 - a 1) * (p 0 - a 0)) +
    (-((z 0 - a 0) * (x 1 - a 1) - (z 1 - a 1) * (x 0 - a 0))) *
      ((b 0 - x 0) * (p 1 - x 1) - (b 1 - x 1) * (p 0 - x 0)) +
    ((z 0 - a 0) * (x 1 - a 1) - (z 1 - a 1) * (x 0 - a 0)) *
      ((b 0 - x 0) * (z 1 - x 1) - (b 1 - x 1) * (z 0 - x 0))
  ring

lemma obtuse_transfer {u v w : Plane} (hu : u ≠ 0)
    (h1 : 0 < cross u v * cross u w) (h2 : 0 < cross v w * cross u w)
    (hdot : dot u v ≤ 0) : dot u w < 0 := by
  have hcr : cross u w * dot u v = cross v w * normSq u + cross u v * dot u w := by
    unfold normSq cross dot
    ring
  have hnu : 0 < normSq u := normSq_pos_of_ne_zero hu
  have hmul : cross u w * (cross u w * dot u v) =
      (cross v w * cross u w) * normSq u + (cross u v * cross u w) * dot u w := by
    linear_combination cross u w * hcr
  have hsq : 0 ≤ cross u w * cross u w := mul_self_nonneg _
  nlinarith

lemma angle_cap_id (O a b x : Plane) (D : ℝ)
    (ha : normSq (a - O) = D) (hb : normSq (b - O) = D) :
    normSq (b - a) * dot (a - x) (b - x) =
      normSq (b - a) * (normSq (x - O) - D) + 2 * orient a b O * orient a b x := by
  let m : Plane := (1 / 2 : ℝ) • (a + b)
  have h1 : dot (a - x) (b - x) =
      normSq (x - O) - (normSq (a - O) + normSq (b - O)) / 2 + 2 * dot (x - m) (O - m) := by
    unfold normSq dot
    change (a 0 - x 0) * (b 0 - x 0) + (a 1 - x 1) * (b 1 - x 1) =
      ((x 0 - O 0) * (x 0 - O 0) + (x 1 - O 1) * (x 1 - O 1)) -
      (((a 0 - O 0) * (a 0 - O 0) + (a 1 - O 1) * (a 1 - O 1)) +
        ((b 0 - O 0) * (b 0 - O 0) + (b 1 - O 1) * (b 1 - O 1))) / 2 +
      2 * ((x 0 - 1 / 2 * (a 0 + b 0)) * (O 0 - 1 / 2 * (a 0 + b 0)) +
        (x 1 - 1 / 2 * (a 1 + b 1)) * (O 1 - 1 / 2 * (a 1 + b 1)))
    ring
  have h2 : 2 * dot (b - a) (O - m) = normSq (a - O) - normSq (b - O) := by
    unfold normSq dot
    change 2 * ((b 0 - a 0) * (O 0 - 1 / 2 * (a 0 + b 0)) +
        (b 1 - a 1) * (O 1 - 1 / 2 * (a 1 + b 1))) =
      ((a 0 - O 0) * (a 0 - O 0) + (a 1 - O 1) * (a 1 - O 1)) -
      ((b 0 - O 0) * (b 0 - O 0) + (b 1 - O 1) * (b 1 - O 1))
    ring
  have h3 : normSq (b - a) * dot (x - m) (O - m) =
      orient a b O * orient a b x + dot (b - a) (O - m) * dot (b - a) (x - m) := by
    unfold orient cross normSq dot
    change ((b 0 - a 0) * (b 0 - a 0) + (b 1 - a 1) * (b 1 - a 1)) *
        ((x 0 - 1 / 2 * (a 0 + b 0)) * (O 0 - 1 / 2 * (a 0 + b 0)) +
          (x 1 - 1 / 2 * (a 1 + b 1)) * (O 1 - 1 / 2 * (a 1 + b 1))) =
      ((b 0 - a 0) * (O 1 - a 1) - (b 1 - a 1) * (O 0 - a 0)) *
        ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) +
      ((b 0 - a 0) * (O 0 - 1 / 2 * (a 0 + b 0)) +
        (b 1 - a 1) * (O 1 - 1 / 2 * (a 1 + b 1))) *
      ((b 0 - a 0) * (x 0 - 1 / 2 * (a 0 + b 0)) +
        (b 1 - a 1) * (x 1 - 1 / 2 * (a 1 + b 1)))
    ring
  have hdu : dot (b - a) (O - m) = 0 := by linarith
  rw [hdu, zero_mul, add_zero] at h3
  rw [ha, hb] at h1
  have h1' : dot (a - x) (b - x) = normSq (x - O) - D + 2 * dot (x - m) (O - m) := by linarith
  calc normSq (b - a) * dot (a - x) (b - x)
      = normSq (b - a) * (normSq (x - O) - D) + 2 * (normSq (b - a) * dot (x - m) (O - m)) := by
        rw [h1']; ring
    _ = normSq (b - a) * (normSq (x - O) - D) + 2 * orient a b O * orient a b x := by
        rw [h3]; ring

lemma mem_convexHull_pair {s : Finset Plane} {a b x : Plane} {α β : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1)
    (hx : α • a + β • b = x) : x ∈ convexHull ℝ (s : Set Plane) := by
  have hconv : Convex ℝ (convexHull ℝ (s : Set Plane)) := convex_convexHull ℝ _
  have ha' : a ∈ convexHull ℝ (s : Set Plane) := subset_convexHull ℝ _ ha
  have hb' : b ∈ convexHull ℝ (s : Set Plane) := subset_convexHull ℝ _ hb
  rw [← hx]
  exact hconv ha' hb' hα hβ hsum

lemma mem_convexHull_triple {s : Finset Plane} {a b c x : Plane} {α β γ : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hx : α • a + β • b + γ • c = x) : x ∈ convexHull ℝ (s : Set Plane) := by
  have hconv : Convex ℝ (convexHull ℝ (s : Set Plane)) := convex_convexHull ℝ _
  have ha' : a ∈ convexHull ℝ (s : Set Plane) := subset_convexHull ℝ _ ha
  have hb' : b ∈ convexHull ℝ (s : Set Plane) := subset_convexHull ℝ _ hb
  have hc' : c ∈ convexHull ℝ (s : Set Plane) := subset_convexHull ℝ _ hc
  by_cases hab : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    rw [← hx, hα0, hβ0, hγ1]
    simpa using hc'
  · have hab_pos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    let m : Plane := (α / (α + β)) • a + (β / (α + β)) • b
    have hm : m ∈ convexHull ℝ (s : Set Plane) := by
      apply hconv ha' hb' (div_nonneg hα hab_pos.le) (div_nonneg hβ hab_pos.le)
      field_simp
    have hxm : (α + β) • m + γ • c = x := by
      rw [← hx]
      simp only [m, smul_add, smul_smul]
      have h1 : (α + β) * (α / (α + β)) = α := mul_div_cancel₀ α hab
      have h2 : (α + β) * (β / (α + β)) = β := mul_div_cancel₀ β hab
      rw [h1, h2]
    rw [← hxm]
    exact hconv hm hc' hab_pos.le hγ hsum

lemma mem_convexHull_triangle {s : Finset Plane} {a b c x : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hpos : 0 < orient a b c)
    (h1 : 0 ≤ orient x b c) (h2 : 0 ≤ orient a x c) (h3 : 0 ≤ orient a b x) :
    x ∈ convexHull ℝ (s : Set Plane) := by
  let Δ := orient a b c
  have hΔ : 0 < Δ := hpos
  have hsum : orient x b c / Δ + orient a x c / Δ + orient a b x / Δ = 1 := by
    have hs := orient_sum_eq a b c x
    field_simp [hΔ.ne']
    linarith
  have hcomb :
      (orient x b c / Δ) • a + (orient a x c / Δ) • b + (orient a b x / Δ) • c = x := by
    have hbary := orient_barycentric a b c x
    apply smul_right_injective Plane hΔ.ne'
    simp only [smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hΔ.ne', mul_div_cancel₀ _ hΔ.ne', mul_div_cancel₀ _ hΔ.ne']
    exact hbary
  exact mem_convexHull_triple ha hb hc
    (div_nonneg h1 hΔ.le) (div_nonneg h2 hΔ.le) (div_nonneg h3 hΔ.le) hsum hcomb

lemma not_in_triangle_of_convexPosition {A : Finset Plane} (hA : ConvexPosition A)
    {a b c x : Plane} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hx : x ∈ A)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (h1 : 0 ≤ orient x b c) (h2 : 0 ≤ orient a x c) (h3 : 0 ≤ orient a b x)
    (hpos : 0 < orient a b c) : False := by
  have hmem : x ∈ convexHull ℝ ((A.erase x : Finset Plane) : Set Plane) :=
    mem_convexHull_triangle
      (mem_erase.mpr ⟨hxa.symm, ha⟩)
      (mem_erase.mpr ⟨hxb.symm, hb⟩)
      (mem_erase.mpr ⟨hxc.symm, hc⟩)
      hpos h1 h2 h3
  exact hA x hx hmem

lemma scale_of_cross_zero {u v : Plane} (hu : u ≠ 0) (hcr : cross u v = 0) :
    v = (dot v u / normSq u) • u := by
  have hnu : 0 < normSq u := normSq_pos_of_ne_zero hu
  let t : ℝ := dot v u / normSq u
  have h0 : normSq (v - t • u) = 0 := by
    have hlag := lagrange_id u v
    have ht : t * normSq u = dot v u := div_mul_cancel₀ _ hnu.ne'
    have hdot : dot v u = dot u v := by unfold dot; ring
    have hexp : normSq (v - t • u) = normSq v - 2 * t * dot v u + t ^ 2 * normSq u := by
      unfold normSq dot
      change (v 0 - t * u 0) * (v 0 - t * u 0) + (v 1 - t * u 1) * (v 1 - t * u 1) =
        (v 0 * v 0 + v 1 * v 1) - 2 * t * (v 0 * u 0 + v 1 * u 1) +
        t ^ 2 * (u 0 * u 0 + u 1 * u 1)
      ring
    have hmul : normSq u * normSq (v - t • u) = 0 := by
      rw [hexp]
      have : normSq u * (normSq v - 2 * t * dot v u + t ^ 2 * normSq u) =
          normSq u * normSq v - 2 * (t * normSq u) * dot v u + (t * normSq u) ^ 2 := by ring
      rw [this, ht, hdot]
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left hnu.ne'
  exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp h0)

lemma not_collinear_of_convexPosition {A : Finset Plane} (hA : ConvexPosition A)
    {a b c : Plane} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : orient a b c ≠ 0 := by
  intro hor
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hsc := scale_of_cross_zero hba hor
  set t : ℝ := dot (c - a) (b - a) / normSq (b - a)
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hden : 0 < 1 - t := by linarith
    have hcomb : (1 / (1 - t)) • c + (-t / (1 - t)) • b = a := by
      have h1 : c = a + t • (b - a) := eq_add_of_sub_eq' hsc
      rw [h1]
      apply plane_ext
      · change 1 / (1 - t) * (a 0 + t * (b 0 - a 0)) + -t / (1 - t) * b 0 = a 0
        field_simp [hden.ne']
        ring
      · change 1 / (1 - t) * (a 1 + t * (b 1 - a 1)) + -t / (1 - t) * b 1 = a 1
        field_simp [hden.ne']
        ring
    have hsum : 1 / (1 - t) + -t / (1 - t) = 1 := by field_simp [hden.ne']; ring
    exact hA a ha (mem_convexHull_pair (mem_erase.mpr ⟨hca, hc⟩)
      (mem_erase.mpr ⟨hab.symm, hb⟩) (by positivity) (by linarith [div_pos (neg_pos.mpr ht) hden])
      hsum hcomb)
  · rw [ht, zero_smul] at hsc
    exact hca (sub_eq_zero.mp hsc)
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hcomb : (1 - t) • a + t • b = c := by
        have h1 : c = a + t • (b - a) := eq_add_of_sub_eq' hsc
        rw [h1]
        apply plane_ext
        · change (1 - t) * a 0 + t * b 0 = a 0 + t * (b 0 - a 0); ring
        · change (1 - t) * a 1 + t * b 1 = a 1 + t * (b 1 - a 1); ring
      exact hA c hc (mem_convexHull_pair (mem_erase.mpr ⟨hca.symm, ha⟩)
        (mem_erase.mpr ⟨hbc, hb⟩) (by linarith) ht.le (by ring) hcomb)
    · have hcomb : ((t - 1) / t) • a + (1 / t) • c = b := by
        have h1 : c = a + t • (b - a) := eq_add_of_sub_eq' hsc
        rw [h1]
        apply plane_ext
        · change (t - 1) / t * a 0 + 1 / t * (a 0 + t * (b 0 - a 0)) = b 0
          field_simp [ht.ne']
          ring
        · change (t - 1) / t * a 1 + 1 / t * (a 1 + t * (b 1 - a 1)) = b 1
          field_simp [ht.ne']
          ring
      have hsum : (t - 1) / t + 1 / t = 1 := by field_simp [ht.ne']; ring
      exact hA b hb (mem_convexHull_pair (mem_erase.mpr ⟨hab, ha⟩)
        (mem_erase.mpr ⟨hbc.symm, hc⟩) (div_nonneg (by linarith) ht.le) (by positivity)
        hsum hcomb)

lemma bisector_dot_zero {a b p : Plane} (h : dist p a = dist p b) :
    dot (p - (1 / 2 : ℝ) • (a + b)) (b - a) = 0 := by
  rw [dist_eq_iff_normSq] at h
  unfold normSq dot at h
  unfold dot
  change (p 0 - 1 / 2 * (a 0 + b 0)) * (b 0 - a 0) +
    (p 1 - 1 / 2 * (a 1 + b 1)) * (b 1 - a 1) = 0
  have h' : (p 0 - a 0) * (p 0 - a 0) + (p 1 - a 1) * (p 1 - a 1) =
      (p 0 - b 0) * (p 0 - b 0) + (p 1 - b 1) * (p 1 - b 1) := h
  linarith

lemma bisector_ne_endpoints {a b p : Plane} (hab : a ≠ b) (h : dist p a = dist p b) :
    p ≠ a ∧ p ≠ b := by
  constructor
  · rintro rfl
    rw [dist_self] at h
    exact hab (dist_eq_zero.mp h.symm)
  · rintro rfl
    rw [dist_self] at h
    exact hab (dist_eq_zero.mp h).symm

lemma bisector_orient_ne_zero {A : Finset Plane} (hA : ConvexPosition A)
    {a b p : Plane} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A)
    (hab : a ≠ b) (hdist : dist p a = dist p b) : orient a b p ≠ 0 := by
  obtain ⟨hpa, hpb⟩ := bisector_ne_endpoints hab hdist
  exact not_collinear_of_convexPosition hA ha hb hp hab hpb.symm hpa

lemma bisector_same_side_eq {A : Finset Plane} (hA : ConvexPosition A)
    {a b p q : Plane} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hab : a ≠ b) (hp_eq : dist p a = dist p b) (hq_eq : dist q a = dist q b)
    (hside : 0 < orient a b p * orient a b q) : p = q := by
  by_contra hpq
  let m : Plane := (1 / 2 : ℝ) • (a + b)
  have hdp : dot (p - m) (b - a) = 0 := bisector_dot_zero hp_eq
  have hdq : dot (q - m) (b - a) = 0 := bisector_dot_zero hq_eq
  have hcr : cross (p - m) (q - m) = 0 := by
    have hba : normSq (b - a) ≠ 0 := (normSq_sub_pos hab.symm).ne'
    have hmul : normSq (b - a) * cross (p - m) (q - m) = 0 := by
      unfold dot at hdp hdq
      unfold normSq dot cross
      have h1 : (p 0 - m 0) * (b 0 - a 0) + (p 1 - m 1) * (b 1 - a 1) = 0 := hdp
      have h2 : (q 0 - m 0) * (b 0 - a 0) + (q 1 - m 1) * (b 1 - a 1) = 0 := hdq
      change ((b 0 - a 0) * (b 0 - a 0) + (b 1 - a 1) * (b 1 - a 1)) *
        ((p 0 - m 0) * (q 1 - m 1) - (p 1 - m 1) * (q 0 - m 0)) = 0
      linear_combination
        ((b 0 - a 0) * (q 1 - m 1) - (b 1 - a 1) * (q 0 - m 0)) * h1 +
        ((b 1 - a 1) * (p 0 - m 0) - (b 0 - a 0) * (p 1 - m 1)) * h2
    exact (mul_eq_zero.mp hmul).resolve_left hba
  have hpm_ne : p - m ≠ 0 := by
    intro h0
    have hpm : p = m := sub_eq_zero.mp h0
    have hor : orient a b p = 0 := by
      rw [hpm]
      unfold orient cross
      change (b 0 - a 0) * (1 / 2 * (a 1 + b 1) - a 1) -
        (b 1 - a 1) * (1 / 2 * (a 0 + b 0) - a 0) = 0
      ring
    exact bisector_orient_ne_zero hA ha hb hp hab hp_eq hor
  have hqm_ne : q - m ≠ 0 := by
    intro h0
    have hqm : q = m := sub_eq_zero.mp h0
    have hor : orient a b q = 0 := by
      rw [hqm]
      unfold orient cross
      change (b 0 - a 0) * (1 / 2 * (a 1 + b 1) - a 1) -
        (b 1 - a 1) * (1 / 2 * (a 0 + b 0) - a 0) = 0
      ring
    exact bisector_orient_ne_zero hA ha hb hq hab hq_eq hor
  have hsc := scale_of_cross_zero hpm_ne hcr
  set t : ℝ := dot (q - m) (p - m) / normSq (p - m)
  have hor_rel : orient a b q = t * orient a b p := by
    have hq_eq' : q = m + t • (p - m) := eq_add_of_sub_eq' hsc
    rw [hq_eq']
    unfold orient cross
    change (b 0 - a 0) * (1 / 2 * (a 1 + b 1) + t * (p 1 - 1 / 2 * (a 1 + b 1)) - a 1) -
      (b 1 - a 1) * (1 / 2 * (a 0 + b 0) + t * (p 0 - 1 / 2 * (a 0 + b 0)) - a 0) =
      t * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0))
    ring
  have ht_pos : 0 < t := by
    rw [hor_rel] at hside
    have hsq : 0 < orient a b p * orient a b p :=
      mul_self_pos.mpr (bisector_orient_ne_zero hA ha hb hp hab hp_eq)
    nlinarith
  have ht_ne : t ≠ 1 := by
    intro ht1
    rw [ht1, one_smul] at hsc
    exact hpq (sub_left_inj.mp hsc.symm)
  obtain ⟨hpa, hpb⟩ := bisector_ne_endpoints hab hp_eq
  obtain ⟨hqa, hqb⟩ := bisector_ne_endpoints hab hq_eq
  rcases lt_or_gt_of_ne ht_ne with ht1 | ht1
  · have hcomb : t • p + ((1 - t) / 2) • a + ((1 - t) / 2) • b = q := by
      have hq_eq' : q = m + t • (p - m) := eq_add_of_sub_eq' hsc
      rw [hq_eq']
      apply plane_ext
      · change t * p 0 + (1 - t) / 2 * a 0 + (1 - t) / 2 * b 0 =
          1 / 2 * (a 0 + b 0) + t * (p 0 - 1 / 2 * (a 0 + b 0))
        ring
      · change t * p 1 + (1 - t) / 2 * a 1 + (1 - t) / 2 * b 1 =
          1 / 2 * (a 1 + b 1) + t * (p 1 - 1 / 2 * (a 1 + b 1))
        ring
    exact hA q hq (mem_convexHull_triple
      (mem_erase.mpr ⟨hpq, hp⟩) (mem_erase.mpr ⟨hqa.symm, ha⟩)
      (mem_erase.mpr ⟨hqb.symm, hb⟩)
      ht_pos.le (by linarith) (by linarith) (by ring) hcomb)
  · have hcomb : (1 / t) • q + ((t - 1) / (2 * t)) • a + ((t - 1) / (2 * t)) • b = p := by
      have hq_eq' : q = m + t • (p - m) := eq_add_of_sub_eq' hsc
      rw [hq_eq']
      apply plane_ext
      · change 1 / t * (1 / 2 * (a 0 + b 0) + t * (p 0 - 1 / 2 * (a 0 + b 0))) +
          (t - 1) / (2 * t) * a 0 + (t - 1) / (2 * t) * b 0 = p 0
        field_simp [ht_pos.ne']
        ring
      · change 1 / t * (1 / 2 * (a 1 + b 1) + t * (p 1 - 1 / 2 * (a 1 + b 1))) +
          (t - 1) / (2 * t) * a 1 + (t - 1) / (2 * t) * b 1 = p 1
        field_simp [ht_pos.ne']
        ring
    have hsum : 1 / t + (t - 1) / (2 * t) + (t - 1) / (2 * t) = 1 := by
      field_simp [ht_pos.ne']
      ring
    exact hA p hp (mem_convexHull_triple
      (mem_erase.mpr ⟨Ne.symm hpq, hq⟩) (mem_erase.mpr ⟨hpa.symm, ha⟩)
      (mem_erase.mpr ⟨hpb.symm, hb⟩)
      (by positivity) (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity)) hsum hcomb)

lemma bisector_card_le_two {A : Finset Plane} (hA : ConvexPosition A)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (A.filter (fun p => dist p a = dist p b)).card ≤ 2 := by
  let S := A.filter (fun p => dist p a = dist p b)
  let Sp := S.filter (fun p => 0 < orient a b p)
  let Sn := S.filter (fun p => orient a b p < 0)
  have hsub : S ⊆ Sp ∪ Sn := by
    intro p hp
    simp only [mem_union, mem_filter, Sp, Sn]
    have hpA : p ∈ A := (mem_filter.mp hp).1
    have hpd : dist p a = dist p b := (mem_filter.mp hp).2
    have hne : orient a b p ≠ 0 := bisector_orient_ne_zero hA ha hb hpA hab hpd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hp, hlt⟩
    · exact Or.inl ⟨hp, hgt⟩
  have hSp : Sp.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [mem_filter, Sp, S] at hp hq
    exact bisector_same_side_eq hA ha hb hp.1.1 hq.1.1 hab hp.1.2 hq.1.2 (mul_pos hp.2 hq.2)
  have hSn : Sn.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [mem_filter, Sn, S] at hp hq
    exact bisector_same_side_eq hA ha hb hp.1.1 hq.1.1 hab hp.1.2 hq.1.2
      (mul_pos_of_neg_of_neg hp.2 hq.2)
  calc S.card ≤ (Sp ∪ Sn).card := card_le_card hsub
    _ ≤ Sp.card + Sn.card := card_union_le Sp Sn
    _ ≤ 2 := by omega

lemma bisector_card_le_one_of_no_neg {A : Finset Plane} (hA : ConvexPosition A)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hnoneg : ∀ p ∈ A, dist p a = dist p b → 0 ≤ orient a b p) :
    (A.filter (fun p => dist p a = dist p b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [mem_filter] at hp hq
  have hp_pos : 0 < orient a b p :=
    lt_of_le_of_ne (hnoneg p hp.1 hp.2) (Ne.symm (bisector_orient_ne_zero hA ha hb hp.1 hab hp.2))
  have hq_pos : 0 < orient a b q :=
    lt_of_le_of_ne (hnoneg q hq.1 hq.2) (Ne.symm (bisector_orient_ne_zero hA ha hb hq.1 hab hq.2))
  exact bisector_same_side_eq hA ha hb hp.1 hq.1 hab hp.2 hq.2 (mul_pos hp_pos hq_pos)

lemma card_distancesFrom_pos {A : Finset Plane} (hcard : 2 ≤ A.card) {a : Plane} (ha : a ∈ A) :
    1 ≤ (distancesFrom A a).card := by
  have hne : (A.erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := hne
  exact Finset.card_pos.mpr ⟨dist a b, mem_image.mpr ⟨b, hb, rfl⟩⟩

lemma no_four_equidistant (p1 p2 p3 p4 : Plane) (r : ℝ) (hr : 0 < r)
    (h12 : dist p1 p2 = r) (h13 : dist p1 p3 = r) (h14 : dist p1 p4 = r)
    (h23 : dist p2 p3 = r) (h24 : dist p2 p4 = r) (h34 : dist p3 p4 = r) : False := by
  let u := p2 - p1
  let v := p3 - p1
  let w := p4 - p1
  have hu : normSq u = r ^ 2 := by
    rw [← dist_sq_eq_normSq, dist_comm, h12]
  have hv : normSq v = r ^ 2 := by
    rw [← dist_sq_eq_normSq, dist_comm, h13]
  have hw : normSq w = r ^ 2 := by
    rw [← dist_sq_eq_normSq, dist_comm, h14]
  have huv_sq : normSq (u - v) = r ^ 2 := by
    have : u - v = p2 - p3 := by simp [u, v]
    rw [this, ← dist_sq_eq_normSq, h23]
  have huw_sq : normSq (u - w) = r ^ 2 := by
    have : u - w = p2 - p4 := by simp [u, w]
    rw [this, ← dist_sq_eq_normSq, h24]
  have hvw_sq : normSq (v - w) = r ^ 2 := by
    have : v - w = p3 - p4 := by simp [v, w]
    rw [this, ← dist_sq_eq_normSq, h34]
  have hsub_id : ∀ x y : Plane, normSq (x - y) = normSq x + normSq y - 2 * dot x y := by
    intro x y
    unfold normSq dot
    change (x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1) =
      (x 0 * x 0 + x 1 * x 1) + (y 0 * y 0 + y 1 * y 1) - 2 * (x 0 * y 0 + x 1 * y 1)
    ring
  have hduv : 2 * dot u v = r ^ 2 := by linarith [hsub_id u v]
  have hduw : 2 * dot u w = r ^ 2 := by linarith [hsub_id u w]
  have hdvw : 2 * dot v w = r ^ 2 := by linarith [hsub_id v w]
  have hlag1 : dot u v ^ 2 + cross u v ^ 2 = normSq u * normSq v := lagrange_id u v
  have hlag2 : dot u w ^ 2 + cross u w ^ 2 = normSq u * normSq w := lagrange_id u w
  have hcr_sq : cross u v ^ 2 = cross u w ^ 2 := by nlinarith
  have hcases : cross u v = cross u w ∨ cross u v = -cross u w :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hcr_sq
  rcases hcases with h1 | h2
  · have hlag := lagrange_id u (v - w)
    have hd0 : dot u (v - w) = 0 := by
      have : dot u (v - w) = dot u v - dot u w := by
        unfold dot
        change u 0 * (v 0 - w 0) + u 1 * (v 1 - w 1) =
          (u 0 * v 0 + u 1 * v 1) - (u 0 * w 0 + u 1 * w 1)
        ring
      linarith
    have hc0 : cross u (v - w) = 0 := by
      have : cross u (v - w) = cross u v - cross u w := by
        unfold cross
        change u 0 * (v 1 - w 1) - u 1 * (v 0 - w 0) =
          (u 0 * v 1 - u 1 * v 0) - (u 0 * w 1 - u 1 * w 0)
        ring
      linarith
    have hr4 : 0 < r ^ 4 := by positivity
    nlinarith
  · have hlag := lagrange_id u (v + w - u)
    have hd0 : dot u (v + w - u) = 0 := by
      have : dot u (v + w - u) = dot u v + dot u w - normSq u := by
        unfold dot normSq
        change u 0 * (v 0 + w 0 - u 0) + u 1 * (v 1 + w 1 - u 1) =
          (u 0 * v 0 + u 1 * v 1) + (u 0 * w 0 + u 1 * w 1) - (u 0 * u 0 + u 1 * u 1)
        ring
      linarith
    have hc0 : cross u (v + w - u) = 0 := by
      have : cross u (v + w - u) = cross u v + cross u w := by
        unfold cross
        change u 0 * (v 1 + w 1 - u 1) - u 1 * (v 0 + w 0 - u 0) =
          (u 0 * v 1 - u 1 * v 0) + (u 0 * w 1 - u 1 * w 0)
        ring
      linarith
    have hnorm : normSq (v + w - u) = 2 * r ^ 2 := by
      have : normSq (v + w - u) =
          normSq v + normSq w + normSq u + 2 * dot v w - 2 * dot u v - 2 * dot u w := by
        unfold normSq dot
        change (v 0 + w 0 - u 0) * (v 0 + w 0 - u 0) + (v 1 + w 1 - u 1) * (v 1 + w 1 - u 1) =
          (v 0 * v 0 + v 1 * v 1) + (w 0 * w 0 + w 1 * w 1) + (u 0 * u 0 + u 1 * u 1) +
          2 * (v 0 * w 0 + v 1 * w 1) - 2 * (u 0 * v 0 + u 1 * v 1) -
          2 * (u 0 * w 0 + u 1 * w 1)
        ring
      linarith
    have hr4 : 0 < r ^ 4 := by positivity
    nlinarith

lemma small_cases {A : Finset Plane} (h2 : 2 ≤ A.card) (h4 : A.card ≤ 4) :
    ∃ a ∈ A, 13 * A.card ≤ 36 * (distancesFrom A a).card + 6 := by
  by_cases h3 : A.card ≤ 3
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hd := card_distancesFrom_pos h2 ha
    exact ⟨a, ha, by omega⟩
  · have hcard4 : A.card = 4 := by omega
    by_contra hall
    push Not at hall
    have hall1 : ∀ a ∈ A, (distancesFrom A a).card = 1 := by
      intro a ha
      have hge := card_distancesFrom_pos h2 ha
      have hlt := hall a ha
      omega
    obtain ⟨p1, hp1, hrest1⟩ : ∃ p1 ∈ A, (A.erase p1).card = 3 := by
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact ⟨p1, hp1, by rw [card_erase_of_mem hp1, hcard4]⟩
    obtain ⟨p2, hp2', hrest2⟩ : ∃ p2 ∈ A.erase p1, ((A.erase p1).erase p2).card = 2 := by
      obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase p1).card)
      exact ⟨p2, hp2, by rw [card_erase_of_mem hp2, hrest1]⟩
    obtain ⟨p3, hp3', hrest3⟩ :
        ∃ p3 ∈ (A.erase p1).erase p2, (((A.erase p1).erase p2).erase p3).card = 1 := by
      obtain ⟨p3, hp3⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase p1).erase p2).card)
      exact ⟨p3, hp3, by rw [card_erase_of_mem hp3, hrest2]⟩
    obtain ⟨p4, hp4'⟩ := Finset.card_pos.mp (by omega : 0 < (((A.erase p1).erase p2).erase p3).card)
    have h21 : p2 ≠ p1 := (mem_erase.mp hp2').1
    have hp2 : p2 ∈ A := (mem_erase.mp hp2').2
    have h32 : p3 ≠ p2 := (mem_erase.mp hp3').1
    have h31 : p3 ≠ p1 := (mem_erase.mp (mem_erase.mp hp3').2).1
    have hp3 : p3 ∈ A := (mem_erase.mp (mem_erase.mp hp3').2).2
    have h43 : p4 ≠ p3 := (mem_erase.mp hp4').1
    have h42 : p4 ≠ p2 := (mem_erase.mp (mem_erase.mp hp4').2).1
    have h41 : p4 ≠ p1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp4').2).2).1
    have hp4 : p4 ∈ A := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp4').2).2).2
    have heq_dist : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, b ≠ a → c ≠ a → dist a b = dist a c := by
      intro a ha b hb c hc hba hca
      have h1 := Finset.card_le_one.mp (hall1 a ha).le
      exact h1 (dist a b) (mem_image.mpr ⟨b, mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
        (dist a c) (mem_image.mpr ⟨c, mem_erase.mpr ⟨hca, hc⟩, rfl⟩)
    set r := dist p1 p2
    have hr : 0 < r := dist_pos.mpr h21.symm
    have h13 : dist p1 p3 = r := heq_dist p1 hp1 p3 hp3 p2 hp2 h31 h21
    have h14 : dist p1 p4 = r := heq_dist p1 hp1 p4 hp4 p2 hp2 h41 h21
    have h23 : dist p2 p3 = r := by
      rw [heq_dist p2 hp2 p3 hp3 p1 hp1 h32 h21.symm, dist_comm]
    have h24 : dist p2 p4 = r := by
      rw [heq_dist p2 hp2 p4 hp4 p1 hp1 h42 h21.symm, dist_comm]
    have h34 : dist p3 p4 = r := by
      rw [heq_dist p3 hp3 p4 hp4 p1 hp1 h43 h31.symm, dist_comm, h13]
    exact no_four_equidistant p1 p2 p3 p4 r hr rfl h13 h14 h23 h24 h34

lemma four_points_affine_dep {p0 p1 p2 p3 : Plane} (h01 : p0 ≠ p1) :
    ∃ c0 c1 c2 c3 : ℝ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      c0 + c1 + c2 + c3 = 0 ∧
      c0 • p0 + c1 • p1 + c2 • p2 + c3 • p3 = 0 := by
  let u1 := p1 - p0
  let u2 := p2 - p0
  let u3 := p3 - p0
  by_cases hcr : cross u1 u2 = 0
  · refine ⟨-(dot u2 u1 - normSq u1), dot u2 u1, -normSq u1, 0, ?_, by ring, ?_⟩
    · right; right; left
      exact neg_ne_zero.mpr (normSq_sub_pos h01.symm).ne'
    · apply plane_ext
      · change -(dot u2 u1 - normSq u1) * p0 0 + dot u2 u1 * p1 0 +
          (-normSq u1) * p2 0 + 0 * p3 0 = 0
        unfold cross at hcr
        unfold normSq dot
        have hcr' : (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) = 0 := hcr
        change -(((p2 0 - p0 0) * (p1 0 - p0 0) + (p2 1 - p0 1) * (p1 1 - p0 1)) -
            ((p1 0 - p0 0) * (p1 0 - p0 0) + (p1 1 - p0 1) * (p1 1 - p0 1))) * p0 0 +
          ((p2 0 - p0 0) * (p1 0 - p0 0) + (p2 1 - p0 1) * (p1 1 - p0 1)) * p1 0 +
          (-((p1 0 - p0 0) * (p1 0 - p0 0) + (p1 1 - p0 1) * (p1 1 - p0 1))) * p2 0 +
          0 * p3 0 = 0
        linear_combination (p1 1 - p0 1) * hcr'
      · change -(dot u2 u1 - normSq u1) * p0 1 + dot u2 u1 * p1 1 +
          (-normSq u1) * p2 1 + 0 * p3 1 = 0
        unfold cross at hcr
        unfold normSq dot
        have hcr' : (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) = 0 := hcr
        change -(((p2 0 - p0 0) * (p1 0 - p0 0) + (p2 1 - p0 1) * (p1 1 - p0 1)) -
            ((p1 0 - p0 0) * (p1 0 - p0 0) + (p1 1 - p0 1) * (p1 1 - p0 1))) * p0 1 +
          ((p2 0 - p0 0) * (p1 0 - p0 0) + (p2 1 - p0 1) * (p1 1 - p0 1)) * p1 1 +
          (-((p1 0 - p0 0) * (p1 0 - p0 0) + (p1 1 - p0 1) * (p1 1 - p0 1))) * p2 1 +
          0 * p3 1 = 0
        linear_combination -(p1 0 - p0 0) * hcr'
  · refine ⟨-(cross u2 u3 + cross u3 u1 + cross u1 u2),
      cross u2 u3, cross u3 u1, cross u1 u2, Or.inr (Or.inr (Or.inr hcr)), by ring, ?_⟩
    have hc := cramer_id u1 u2 u3
    have hrewrite :
        (-(cross u2 u3 + cross u3 u1 + cross u1 u2)) • p0 +
          cross u2 u3 • p1 + cross u3 u1 • p2 + cross u1 u2 • p3 =
        cross u2 u3 • u1 + cross u3 u1 • u2 + cross u1 u2 • u3 := by
      simp only [u1, u2, u3]
      module
    rw [hrewrite, hc]

lemma caratheodory_plane :
    ∀ n : ℕ, ∀ S : Finset Plane, S.card = n → ∀ x ∈ convexHull ℝ (S : Set Plane),
      ∃ T ⊆ S, T.card ≤ 3 ∧ x ∈ convexHull ℝ (T : Set Plane) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard x hx
    by_cases hle3 : S.card ≤ 3
    · exact ⟨S, Subset.refl S, hle3, hx⟩
    · have h4 : 4 ≤ S.card := by omega
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨p1, hp1'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hp0]; omega)
      obtain ⟨p2, hp2'⟩ := Finset.card_pos.mp (by
        rw [card_erase_of_mem hp1', card_erase_of_mem hp0]; omega)
      obtain ⟨p3, hp3'⟩ := Finset.card_pos.mp (by
        rw [card_erase_of_mem hp2', card_erase_of_mem hp1', card_erase_of_mem hp0]; omega)
      have h10 : p1 ≠ p0 := (mem_erase.mp hp1').1
      have hp1 : p1 ∈ S := (mem_erase.mp hp1').2
      have h21 : p2 ≠ p1 := (mem_erase.mp hp2').1
      have h20 : p2 ≠ p0 := (mem_erase.mp (mem_erase.mp hp2').2).1
      have hp2 : p2 ∈ S := (mem_erase.mp (mem_erase.mp hp2').2).2
      have h32 : p3 ≠ p2 := (mem_erase.mp hp3').1
      have h31 : p3 ≠ p1 := (mem_erase.mp (mem_erase.mp hp3').2).1
      have h30 : p3 ≠ p0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp3').2).2).1
      have hp3 : p3 ∈ S := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp3').2).2).2
      obtain ⟨c0, c1, c2, c3, hnz, hcsum, hcvsum⟩ := four_points_affine_dep h10.symm
      let coeff : Plane → ℝ := fun y =>
        if y = p0 then c0 else if y = p1 then c1 else if y = p2 then c2
        else if y = p3 then c3 else 0
      have hcoeff0 : coeff p0 = c0 := by simp [coeff]
      have hcoeff1 : coeff p1 = c1 := by simp [coeff, h10]
      have hcoeff2 : coeff p2 = c2 := by simp [coeff, h20, h21]
      have hcoeff3 : coeff p3 = c3 := by simp [coeff, h30, h31, h32]
      let Q4 : Finset Plane := {p0, p1, p2, p3}
      have hQ4sub : Q4 ⊆ S := by
        intro y hy
        simp only [Q4, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have hsum_coeff : ∑ y ∈ S, coeff y = 0 := by
        rw [← Finset.sum_subset hQ4sub]
        · simp only [Q4]
          rw [sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
            sum_insert (by simp [h21.symm, h31.symm]),
            sum_insert (by simp [h32.symm]), sum_singleton,
            hcoeff0, hcoeff1, hcoeff2, hcoeff3]
          linarith
        · intro y _ hy
          simp only [Q4, mem_insert, mem_singleton] at hy
          push Not at hy
          simp [coeff, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
      have hvec_coeff : ∑ y ∈ S, coeff y • y = 0 := by
        rw [← Finset.sum_subset hQ4sub]
        · simp only [Q4]
          rw [sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
            sum_insert (by simp [h21.symm, h31.symm]),
            sum_insert (by simp [h32.symm]), sum_singleton,
            hcoeff0, hcoeff1, hcoeff2, hcoeff3]
          simpa [add_assoc] using hcvsum
        · intro y _ hy
          simp only [Q4, mem_insert, mem_singleton] at hy
          push Not at hy
          simp [coeff, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
      have hex_pos : ∃ y ∈ S, 0 < coeff y := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ y ∈ S, coeff y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos hno).mp hsum_coeff
        rcases hnz with hc | hc | hc | hc
        · exact hc (by rw [← hcoeff0]; exact hall0 p0 hp0)
        · exact hc (by rw [← hcoeff1]; exact hall0 p1 hp1)
        · exact hc (by rw [← hcoeff2]; exact hall0 p2 hp2)
        · exact hc (by rw [← hcoeff3]; exact hall0 p3 hp3)
      let P := S.filter (fun y => 0 < coeff y)
      have hPne : P.Nonempty := by
        obtain ⟨y, hyS, hypos⟩ := hex_pos
        exact ⟨y, mem_filter.mpr ⟨hyS, hypos⟩⟩
      obtain ⟨w, hw_nonneg, hw_sum, hw_vec⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
      obtain ⟨y0, hy0P, hy0min⟩ := Finset.exists_min_image P (fun y => w y / coeff y) hPne
      have hy0S : y0 ∈ S := (mem_filter.mp hy0P).1
      have hc0_pos : 0 < coeff y0 := (mem_filter.mp hy0P).2
      let lam : ℝ := w y0 / coeff y0
      have hlam_nn : 0 ≤ lam := div_nonneg (hw_nonneg y0 hy0S) hc0_pos.le
      let w' : Plane → ℝ := fun y => w y - lam * coeff y
      have hw'_y0 : w' y0 = 0 := by
        simp only [w', lam]
        rw [div_mul_cancel₀ _ hc0_pos.ne', sub_self]
      have hw'_nn : ∀ y ∈ S.erase y0, 0 ≤ w' y := by
        intro y hy
        have hyS : y ∈ S := (mem_erase.mp hy).2
        by_cases hcy : 0 < coeff y
        · have hyP : y ∈ P := mem_filter.mpr ⟨hyS, hcy⟩
          have hle : lam ≤ w y / coeff y := hy0min y hyP
          have hmul : lam * coeff y ≤ w y := (le_div_iff₀ hcy).mp hle
          simp only [w']; linarith
        · push Not at hcy
          have hmul : lam * coeff y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nn hcy
          have hwy : 0 ≤ w y := hw_nonneg y hyS
          simp only [w']; linarith
      have hw'_sum : ∑ y ∈ S.erase y0, w' y = 1 := by
        have h1 : ∑ y ∈ S.erase y0, w' y + w' y0 = ∑ y ∈ S, w' y :=
          Finset.sum_erase_add S w' hy0S
        rw [hw'_y0, add_zero] at h1
        rw [h1]
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hsum_coeff, mul_zero,
          sub_zero]
      have hw'_vec : ∑ y ∈ S.erase y0, w' y • y = x := by
        have h1 : ∑ y ∈ S.erase y0, w' y • y + w' y0 • y0 = ∑ y ∈ S, w' y • y :=
          Finset.sum_erase_add S (fun y => w' y • y) hy0S
        rw [hw'_y0, zero_smul, add_zero] at h1
        rw [h1]
        have h2 : ∑ y ∈ S, w' y • y = (∑ y ∈ S, w y • y) - lam • (∑ y ∈ S, coeff y • y) := by
          simp only [w', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
        rw [h2, hw_vec, hvec_coeff, smul_zero, sub_zero]
      have hx' : x ∈ convexHull ℝ ((S.erase y0 : Finset Plane) : Set Plane) :=
        (Finset.mem_convexHull' (R := ℝ)).mpr ⟨w', hw'_nn, hw'_sum, hw'_vec⟩
      have hcard_lt : (S.erase y0).card < n := by
        rw [card_erase_of_mem hy0S, hcard]
        omega
      obtain ⟨T, hTsub, hTcard, hTx⟩ := ih (S.erase y0).card hcard_lt (S.erase y0) rfl x hx'
      exact ⟨T, Subset.trans hTsub (erase_subset y0 S), hTcard, hTx⟩

lemma continuous_maxDistSq (S : Finset Plane) (hS : S.Nonempty) :
    Continuous (fun O : Plane => S.sup' hS (fun p => normSq (p - O))) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : (fun O : Plane => ({a} : Finset Plane).sup' (singleton_nonempty a)
        (fun p => normSq (p - O))) = (fun O : Plane => dist a O ^ 2) := by
      ext O
      simp [dist_sq_eq_normSq]
    rw [hfun]
    exact (continuous_const.dist continuous_id).pow 2
  | cons a s has hs ih =>
    have hfun : (fun O : Plane => (cons a s has).sup' (cons_nonempty has)
        (fun p => normSq (p - O))) =
        (fun O : Plane => max (dist a O ^ 2) (s.sup' hs (fun p => normSq (p - O)))) := by
      ext O
      rw [Finset.sup'_cons, dist_sq_eq_normSq]
    rw [hfun]
    exact ((continuous_const.dist continuous_id).pow 2).max ih

lemma exists_sec {A : Finset Plane} (h2 : 2 ≤ A.card) :
    ∃ O : Plane, ∃ D : ℝ, 0 < D ∧ (∀ p ∈ A, normSq (p - O) ≤ D) ∧
      O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let f : Plane → ℝ := fun O => A.sup' hAne (fun p => normSq (p - O))
  have hf_cont : Continuous f := continuous_maxDistSq A hAne
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hf0_nn : 0 ≤ f p0 :=
    le_trans (normSq_nonneg (p0 - p0)) (Finset.le_sup' (fun p => normSq (p - p0)) hp0)
  let M : ℝ := Real.sqrt (f p0)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = f p0 := Real.sq_sqrt hf0_nn
  let K : Set Plane := Metric.closedBall p0 M
  have hK_comp : IsCompact K := isCompact_closedBall p0 M
  have hK_ne : K.Nonempty := ⟨p0, Metric.mem_closedBall_self hM_nn⟩
  obtain ⟨O, hOK, hOmin⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
  have hOglobal : ∀ x : Plane, f O ≤ f x := by
    intro x
    by_cases hxK : x ∈ K
    · exact hOmin hxK
    · have hgt : M < dist x p0 := by
        simp only [K, Metric.mem_closedBall, not_le] at hxK
        exact hxK
      have hsq : f p0 < normSq (p0 - x) := by
        rw [← dist_sq_eq_normSq, dist_comm, ← hM_sq]
        nlinarith
      have hle1 : f O ≤ f p0 := hOmin (Metric.mem_closedBall_self hM_nn)
      have hle2 : normSq (p0 - x) ≤ f x := Finset.le_sup' (fun p => normSq (p - x)) hp0
      linarith
  let D : ℝ := f O
  have hleD : ∀ p ∈ A, normSq (p - O) ≤ D := fun p hp => Finset.le_sup' (fun q => normSq (q - O)) hp
  have hD_pos : 0 < D := by
    obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨p2, hp2'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hp1]; omega)
    have h21 : p2 ≠ p1 := (mem_erase.mp hp2').1
    have hp2 : p2 ∈ A := (mem_erase.mp hp2').2
    by_contra hD0
    push Not at hD0
    have h1 : normSq (p1 - O) = 0 := le_antisymm (le_trans (hleD p1 hp1) hD0) (normSq_nonneg _)
    have h2 : normSq (p2 - O) = 0 := le_antisymm (le_trans (hleD p2 hp2) hD0) (normSq_nonneg _)
    have heq1 : p1 = O := sub_eq_zero.mp ((normSq_eq_zero_iff _).mp h1)
    have heq2 : p2 = O := sub_eq_zero.mp ((normSq_eq_zero_iff _).mp h2)
    exact h21 (heq2.trans heq1.symm)
  let S : Finset Plane := A.filter (fun p => normSq (p - O) = D)
  have hSne : S.Nonempty := by
    obtain ⟨p, hpA, hpD⟩ := Finset.exists_mem_eq_sup' hAne (fun p => normSq (p - O))
    exact ⟨p, mem_filter.mpr ⟨hpA, hpD.symm⟩⟩
  refine ⟨O, D, hD_pos, hleD, ?_⟩
  by_contra hO_not_mem
  have hC_comp : IsCompact (convexHull ℝ (S : Set Plane)) := S.finite_toSet.isCompact_convexHull ℝ
  have hC_ne : (convexHull ℝ (S : Set Plane)).Nonempty := by
    obtain ⟨p, hpS⟩ := hSne
    exact ⟨p, subset_convexHull ℝ _ hpS⟩
  have hdist_cont : Continuous (fun y : Plane => normSq (y - O)) := by
    have : (fun y : Plane => normSq (y - O)) = (fun y : Plane => dist y O ^ 2) := by
      ext y; rw [dist_sq_eq_normSq]
    rw [this]
    exact (continuous_id.dist continuous_const).pow 2
  obtain ⟨q, hqC, hqmin⟩ := hC_comp.exists_isMinOn hC_ne hdist_cont.continuousOn
  have hq_ne : q ≠ O := by
    intro h
    rw [h] at hqC
    exact hO_not_mem hqC
  let v : Plane := q - O
  have hv_pos : 0 < normSq v := normSq_sub_pos hq_ne
  have hsep : ∀ p ∈ S, normSq v ≤ dot v (p - O) := by
    intro p hpS
    have hdot_nn : 0 ≤ dot v (p - q) := by
      by_contra hneg
      push Not at hneg
      let t : ℝ := min 1 (-dot v (p - q) / (normSq (p - q) + 1))
      have hden_pos : 0 < normSq (p - q) + 1 := by linarith [normSq_nonneg (p - q)]
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hden_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ -dot v (p - q) / (normSq (p - q) + 1) := min_le_right _ _
      have ht_mul : t * normSq (p - q) ≤ -dot v (p - q) := by
        have h1 : t * (normSq (p - q) + 1) ≤ -dot v (p - q) := (le_div_iff₀ hden_pos).mp ht_le2
        linarith
      let y : Plane := (1 - t) • q + t • p
      have hyC : y ∈ convexHull ℝ (S : Set Plane) :=
        convex_convexHull ℝ _ hqC (subset_convexHull ℝ _ hpS) (by linarith) ht_pos.le (by ring)
      have hy_ge : normSq v ≤ normSq (y - O) := hqmin hyC
      have hexp : normSq (y - O) = normSq v + 2 * t * dot v (p - q) + t ^ 2 * normSq (p - q) := by
        unfold normSq dot
        change ((1 - t) * q 0 + t * p 0 - O 0) * ((1 - t) * q 0 + t * p 0 - O 0) +
            ((1 - t) * q 1 + t * p 1 - O 1) * ((1 - t) * q 1 + t * p 1 - O 1) =
          ((q 0 - O 0) * (q 0 - O 0) + (q 1 - O 1) * (q 1 - O 1)) +
          2 * t * ((q 0 - O 0) * (p 0 - q 0) + (q 1 - O 1) * (p 1 - q 1)) +
          t ^ 2 * ((p 0 - q 0) * (p 0 - q 0) + (p 1 - q 1) * (p 1 - q 1))
        ring
      have hlt : normSq (y - O) < normSq v := by
        rw [hexp]
        have : t ^ 2 * normSq (p - q) ≤ t * (-dot v (p - q)) := by
          have := mul_le_mul_of_nonneg_left ht_mul ht_pos.le
          nlinarith
        nlinarith
      linarith
    have hsplit : dot v (p - O) = normSq v + dot v (p - q) := by
      unfold normSq dot
      change (q 0 - O 0) * (p 0 - O 0) + (q 1 - O 1) * (p 1 - O 1) =
        ((q 0 - O 0) * (q 0 - O 0) + (q 1 - O 1) * (q 1 - O 1)) +
        ((q 0 - O 0) * (p 0 - q 0) + (q 1 - O 1) * (p 1 - q 1))
      ring
    linarith
  let Rset : Finset Plane := A.filter (fun p => normSq (p - O) < D)
  have hex_eps : ∃ eps : ℝ, 0 < eps ∧ ∀ p ∈ A, normSq (p - (O + eps • v)) < D := by
    have hexp_nudge : ∀ p : Plane, ∀ eps : ℝ,
        normSq (p - (O + eps • v)) =
          normSq (p - O) - 2 * eps * dot v (p - O) + eps ^ 2 * normSq v := by
      intro p eps
      unfold normSq dot
      change (p 0 - (O 0 + eps * v 0)) * (p 0 - (O 0 + eps * v 0)) +
          (p 1 - (O 1 + eps * v 1)) * (p 1 - (O 1 + eps * v 1)) =
        ((p 0 - O 0) * (p 0 - O 0) + (p 1 - O 1) * (p 1 - O 1)) -
        2 * eps * (v 0 * (p 0 - O 0) + v 1 * (p 1 - O 1)) +
        eps ^ 2 * (v 0 * v 0 + v 1 * v 1)
      ring
    by_cases hRne : Rset.Nonempty
    · let M1 : ℝ := Rset.sup' hRne (fun p => normSq (p - O))
      have hM1_lt : M1 < D := (Finset.sup'_lt_iff hRne).mpr (fun p hp => (mem_filter.mp hp).2)
      let gap : ℝ := D - M1
      have hgap_pos : 0 < gap := by linarith
      let eps : ℝ := min 1 (min (normSq v / (normSq v + 1)) (gap / (2 * normSq v + D + 1)))
      have heps_pos : 0 < eps := by
        apply lt_min zero_lt_one
        apply lt_min
        · positivity
        · apply div_pos hgap_pos
          linarith
      have heps_le1 : eps ≤ 1 := min_le_left _ _
      have heps_le2 : eps ≤ normSq v / (normSq v + 1) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have heps_le3 : eps ≤ gap / (2 * normSq v + D + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨eps, heps_pos, fun p hpA => ?_⟩
      rw [hexp_nudge]
      by_cases hpS : normSq (p - O) = D
      · have hdot := hsep p (mem_filter.mpr ⟨hpA, hpS⟩)
        have h1 : eps * (normSq v + 1) ≤ normSq v := (le_div_iff₀ (by linarith)).mp heps_le2
        have h2 : eps * normSq v < normSq v := by linarith
        nlinarith
      · have hlt : normSq (p - O) < D := lt_of_le_of_ne (hleD p hpA) hpS
        have hpM1 : normSq (p - O) ≤ M1 :=
          Finset.le_sup' (fun q => normSq (q - O)) (mem_filter.mpr ⟨hpA, hlt⟩)
        have hcs : -2 * dot v (p - O) ≤ normSq v + normSq (p - O) := by
          have hnn : 0 ≤ normSq (v + (p - O)) := normSq_nonneg _
          have hex : normSq (v + (p - O)) = normSq v + normSq (p - O) + 2 * dot v (p - O) := by
            unfold normSq dot
            change (v 0 + (p 0 - O 0)) * (v 0 + (p 0 - O 0)) +
                (v 1 + (p 1 - O 1)) * (v 1 + (p 1 - O 1)) =
              (v 0 * v 0 + v 1 * v 1) +
              ((p 0 - O 0) * (p 0 - O 0) + (p 1 - O 1) * (p 1 - O 1)) +
              2 * (v 0 * (p 0 - O 0) + v 1 * (p 1 - O 1))
            ring
          linarith
        have h3 : eps * (2 * normSq v + D + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp heps_le3
        have h4 : eps ^ 2 * normSq v ≤ eps * normSq v :=
          mul_le_mul_of_nonneg_right (by nlinarith) hv_pos.le
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hRne
      let eps : ℝ := normSq v / (normSq v + 1)
      have heps_pos : 0 < eps := by positivity
      refine ⟨eps, heps_pos, fun p hpA => ?_⟩
      have hpS : normSq (p - O) = D := by
        by_contra hne
        have hlt : normSq (p - O) < D := lt_of_le_of_ne (hleD p hpA) hne
        have : p ∈ Rset := mem_filter.mpr ⟨hpA, hlt⟩
        rw [hRne] at this
        exact Finset.notMem_empty p this
      rw [hexp_nudge]
      have hdot := hsep p (mem_filter.mpr ⟨hpA, hpS⟩)
      have h1 : eps * (normSq v + 1) = normSq v := div_mul_cancel₀ _ (by linarith)
      nlinarith
  obtain ⟨eps, _, heps_lt⟩ := hex_eps
  have hlt_sup : f (O + eps • v) < D := (Finset.sup'_lt_iff hAne).mpr heps_lt
  linarith [hOglobal (O + eps • v)]

lemma sec_dichotomy {A : Finset Plane} (h2 : 2 ≤ A.card) (hA : ConvexPosition A) :
    ∃ O : Plane, ∃ D : ℝ, 0 < D ∧ (∀ p ∈ A, normSq (p - O) ≤ D) ∧
      O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane) ∧
      ((∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ normSq (a - O) = D ∧ normSq (b - O) = D ∧
          orient a b O = 0 ∧ orient b a O = 0) ∨
       (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          normSq (a - O) = D ∧ normSq (b - O) = D ∧ normSq (c - O) = D ∧
          0 < orient a b c ∧ 0 < orient a b O ∧ 0 < orient b c O ∧ 0 < orient c a O)) := by
  obtain ⟨O, D, hD, hle, hOmem⟩ := exists_sec h2
  let S := A.filter (fun p => normSq (p - O) = D)
  obtain ⟨T, hTsub, hTcard, hOT⟩ := caratheodory_plane S.card S rfl O hOmem
  refine ⟨O, D, hD, hle, hOmem, ?_⟩
  have hpair_case : ∀ a b : Plane, a ∈ S → b ∈ S → a ≠ b →
      O ∈ convexHull ℝ (({a, b} : Finset Plane) : Set Plane) →
      ∃ a' ∈ A, ∃ b' ∈ A, a' ≠ b' ∧ normSq (a' - O) = D ∧ normSq (b' - O) = D ∧
        orient a' b' O = 0 ∧ orient b' a' O = 0 := by
    intro a b haS hbS hab hOab
    obtain ⟨w, hw_nn, hw_sum, hw_vec⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hOab
    have hsum2 : w a + w b = 1 := by
      rw [sum_pair hab] at hw_sum
      exact hw_sum
    have hvec2 : w a • a + w b • b = O := by
      rw [sum_pair hab] at hw_vec
      exact hw_vec
    have hor1 : orient a b O = 0 := by
      rw [← hvec2]
      unfold orient cross
      change (b 0 - a 0) * (w a * a 1 + w b * b 1 - a 1) -
        (b 1 - a 1) * (w a * a 0 + w b * b 0 - a 0) = 0
      have hwa : w a = 1 - w b := by linarith
      rw [hwa]
      ring
    have hor2 : orient b a O = 0 := by
      rw [orient_swap12, hor1, neg_zero]
    exact ⟨a, (mem_filter.mp haS).1, b, (mem_filter.mp hbS).1, hab,
      (mem_filter.mp haS).2, (mem_filter.mp hbS).2, hor1, hor2⟩
  interval_cases hTc : T.card
  · exfalso
    have hTe : T = ∅ := Finset.card_eq_zero.mp hTc
    rw [hTe, Finset.coe_empty, convexHull_empty] at hOT
    exact Set.notMem_empty O hOT
  · exfalso
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hTc
    rw [Finset.coe_singleton, convexHull_singleton] at hOT
    have hOa : O = a := Set.mem_singleton_iff.mp hOT
    have haS : a ∈ S := hTsub (mem_singleton_self a)
    have haD : normSq (a - O) = D := (mem_filter.mp haS).2
    rw [hOa, sub_self, (normSq_eq_zero_iff 0).mpr rfl] at haD
    linarith
  · left
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTc
    exact hpair_case a b (hTsub (by simp)) (hTsub (by simp)) hab hOT
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTc
    have haS : a ∈ S := hTsub (by simp)
    have hbS : b ∈ S := hTsub (by simp)
    have hcS : c ∈ S := hTsub (by simp)
    obtain ⟨w, hw_nn, hw_sum, hw_vec⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hOT
    have hwa_nn : 0 ≤ w a := hw_nn a (by simp)
    have hwb_nn : 0 ≤ w b := hw_nn b (by simp)
    have hwc_nn : 0 ≤ w c := hw_nn c (by simp)
    have hsum3 : w a + w b + w c = 1 := by
      rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at hw_sum
      linarith
    have hvec3 : w a • a + w b • b + w c • c = O := by
      rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at hw_vec
      simpa [add_assoc] using hw_vec
    by_cases hwa0 : w a = 0
    · left
      have hObc : O ∈ convexHull ℝ (({b, c} : Finset Plane) : Set Plane) :=
        mem_convexHull_pair (a := b) (b := c) (by simp) (by simp) hwb_nn hwc_nn (by linarith)
          (by rw [hwa0, zero_smul, zero_add] at hvec3; exact hvec3)
      exact hpair_case b c hbS hcS hbc hObc
    · by_cases hwb0 : w b = 0
      · left
        have hOac : O ∈ convexHull ℝ (({a, c} : Finset Plane) : Set Plane) :=
          mem_convexHull_pair (a := a) (b := c) (by simp) (by simp) hwa_nn hwc_nn (by linarith)
            (by rw [hwb0, zero_smul, add_zero] at hvec3; exact hvec3)
        exact hpair_case a c haS hcS hac hOac
      · by_cases hwc0 : w c = 0
        · left
          have hOab : O ∈ convexHull ℝ (({a, b} : Finset Plane) : Set Plane) :=
            mem_convexHull_pair (a := a) (b := b) (by simp) (by simp) hwa_nn hwb_nn (by linarith)
              (by rw [hwc0, zero_smul, add_zero] at hvec3; exact hvec3)
          exact hpair_case a b haS hbS hab hOab
        · right
          have hwa_pos : 0 < w a := lt_of_le_of_ne hwa_nn (Ne.symm hwa0)
          have hwb_pos : 0 < w b := lt_of_le_of_ne hwb_nn (Ne.symm hwb0)
          have hwc_pos : 0 < w c := lt_of_le_of_ne hwc_nn (Ne.symm hwc0)
          have haA : a ∈ A := (mem_filter.mp haS).1
          have hbA : b ∈ A := (mem_filter.mp hbS).1
          have hcA : c ∈ A := (mem_filter.mp hcS).1
          have haD : normSq (a - O) = D := (mem_filter.mp haS).2
          have hbD : normSq (b - O) = D := (mem_filter.mp hbS).2
          have hcD : normSq (c - O) = D := (mem_filter.mp hcS).2
          have hne0 : orient a b c ≠ 0 :=
            not_collinear_of_convexPosition hA haA hbA hcA hab hbc hac.symm
          have hor_ab : orient a b O = w c * orient a b c := by
            rw [← hvec3]
            unfold orient cross
            change (b 0 - a 0) * (w a * a 1 + w b * b 1 + w c * c 1 - a 1) -
              (b 1 - a 1) * (w a * a 0 + w b * b 0 + w c * c 0 - a 0) =
              w c * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
            have hwa : w a = 1 - w b - w c := by linarith
            rw [hwa]; ring
          have hor_bc : orient b c O = w a * orient a b c := by
            rw [← hvec3]
            unfold orient cross
            change (c 0 - b 0) * (w a * a 1 + w b * b 1 + w c * c 1 - b 1) -
              (c 1 - b 1) * (w a * a 0 + w b * b 0 + w c * c 0 - b 0) =
              w a * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
            have hwb : w b = 1 - w a - w c := by linarith
            rw [hwb]; ring
          have hor_ca : orient c a O = w b * orient a b c := by
            rw [← hvec3]
            unfold orient cross
            change (a 0 - c 0) * (w a * a 1 + w b * b 1 + w c * c 1 - c 1) -
              (a 1 - c 1) * (w a * a 0 + w b * b 0 + w c * c 0 - c 0) =
              w b * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0))
            have hwc : w c = 1 - w a - w b := by linarith
            rw [hwc]; ring
          rcases lt_or_gt_of_ne hne0 with hneg | hpos
          · refine ⟨a, haA, c, hcA, b, hbA, hac, hbc.symm, hab.symm, haD, hcD, hbD, ?_, ?_, ?_, ?_⟩
            · rw [orient_swap23]; linarith
            · rw [orient_swap12, hor_ca]; nlinarith
            · rw [orient_swap12, hor_bc]; nlinarith
            · rw [orient_swap12, hor_ab]; nlinarith
          · exact ⟨a, haA, b, hbA, c, hcA, hab, hbc, hac.symm, haD, hbD, hcD, hpos,
              by rw [hor_ab]; exact mul_pos hwc_pos hpos,
              by rw [hor_bc]; exact mul_pos hwa_pos hpos,
              by rw [hor_ca]; exact mul_pos hwb_pos hpos⟩

noncomputable def capSet (A : Finset Plane) (a b : Plane) : Finset Plane :=
  A.filter (fun x => orient a b x ≤ 0)

noncomputable def capScore (O a x : Plane) : ℝ :=
  -dot (x - O) (a - O) / Real.sqrt (normSq (x - O))

def isApex (p : Plane) (e : Finset Plane) : Prop :=
  ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ dist p u = dist p v

noncomputable def apexes (A : Finset Plane) (e : Finset Plane) : Finset Plane :=
  A.filter (fun p => isApex p e)

noncomputable def goodPairsIn (A Q : Finset Plane) : Finset (Finset Plane) :=
  (Q.powersetCard 2).filter (fun e => (apexes A e).card ≤ 1)

lemma isApex_pair_iff {p u v : Plane} (huv : u ≠ v) :
    isApex p ({u, v} : Finset Plane) ↔ dist p u = dist p v := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hxy rfl).elim
  · intro hd
    exact ⟨u, by simp, v, by simp, huv, hd⟩

lemma apexes_pair_eq {A : Finset Plane} {u v : Plane} (huv : u ≠ v) :
    apexes A ({u, v} : Finset Plane) = A.filter (fun p => dist p u = dist p v) := by
  ext p
  simp only [apexes, mem_filter, isApex_pair_iff huv]

lemma mem_ne_center {A : Finset Plane} (hA : ConvexPosition A) {O : Plane} {D : ℝ} (hD : 0 < D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    {p : Plane} (hp : p ∈ A) : p ≠ O := by
  intro hpO
  have hsub : ((A.filter (fun q => normSq (q - O) = D) : Finset Plane) : Set Plane) ⊆
      ((A.erase p : Finset Plane) : Set Plane) := by
    intro q hq
    simp only [mem_coe, mem_filter, mem_erase] at hq ⊢
    refine ⟨?_, hq.1⟩
    intro hqp
    rw [hqp, hpO, sub_self, (normSq_eq_zero_iff 0).mpr rfl] at hq
    linarith
  have hmem : O ∈ convexHull ℝ ((A.erase p : Finset Plane) : Set Plane) :=
    convexHull_mono hsub hOmem
  rw [← hpO] at hmem
  exact hA p hp hmem

lemma not_same_ray_from_center {A : Finset Plane} (hA : ConvexPosition A)
    {O : Plane} {D : ℝ} (hD : 0 < D)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    (hcr : cross (x - O) (y - O) = 0) (hdot : 0 < dot (x - O) (y - O)) : x = y := by
  by_contra hxy
  have hxO : x ≠ O := mem_ne_center hA hD hOmem hx
  have hyO : y ≠ O := mem_ne_center hA hD hOmem hy
  have hsc := scale_of_cross_zero (sub_ne_zero.mpr hxO) hcr
  set t : ℝ := dot (y - O) (x - O) / normSq (x - O)
  have hdot_sym : dot (y - O) (x - O) = dot (x - O) (y - O) := by unfold dot; ring
  have ht_pos : 0 < t := by
    change 0 < dot (y - O) (x - O) / normSq (x - O)
    rw [hdot_sym]
    exact div_pos hdot (normSq_sub_pos hxO)
  have ht_ne : t ≠ 1 := by
    intro ht1
    rw [ht1, one_smul] at hsc
    exact hxy (sub_left_inj.mp hsc.symm)
  have hnorm_rel : normSq (y - O) = t ^ 2 * normSq (x - O) := by
    rw [hsc]
    unfold normSq dot
    change (t * (x - O) 0) * (t * (x - O) 0) + (t * (x - O) 1) * (t * (x - O) 1) =
      t ^ 2 * ((x - O) 0 * (x - O) 0 + (x - O) 1 * (x - O) 1)
    ring
  rcases lt_or_gt_of_ne ht_ne with ht1 | ht1
  · have hy_lt : normSq (y - O) < D := by
      have hxD : normSq (x - O) ≤ D := hle x hx
      have hxpos : 0 < normSq (x - O) := normSq_sub_pos hxO
      have htsq : t ^ 2 < 1 := by nlinarith
      nlinarith
    have hsub : ((A.filter (fun q => normSq (q - O) = D) : Finset Plane) : Set Plane) ⊆
        ((A.erase y : Finset Plane) : Set Plane) := by
      intro q hq
      simp only [mem_coe, mem_filter, mem_erase] at hq ⊢
      refine ⟨?_, hq.1⟩
      intro hqy
      rw [hqy] at hq
      linarith
    have hOin : O ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) :=
      convexHull_mono hsub hOmem
    have hxin : x ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) :=
      subset_convexHull ℝ _ (mem_erase.mpr ⟨hxy, hx⟩)
    have hcomb : (1 - t) • O + t • x = y := by
      have hy' : y = O + t • (x - O) := eq_add_of_sub_eq' hsc
      rw [hy']
      module
    have hyin : y ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) := by
      have hconv := convex_convexHull ℝ ((A.erase y : Finset Plane) : Set Plane)
        hOin hxin (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
      rwa [hcomb] at hconv
    exact hA y hy hyin
  · have hx_lt : normSq (x - O) < D := by
      have hyD : normSq (y - O) ≤ D := hle y hy
      have hxpos : 0 < normSq (x - O) := normSq_sub_pos hxO
      have htsq : 1 < t ^ 2 := by nlinarith
      nlinarith
    have hsub : ((A.filter (fun q => normSq (q - O) = D) : Finset Plane) : Set Plane) ⊆
        ((A.erase x : Finset Plane) : Set Plane) := by
      intro q hq
      simp only [mem_coe, mem_filter, mem_erase] at hq ⊢
      refine ⟨?_, hq.1⟩
      intro hqx
      rw [hqx] at hq
      linarith
    have hOin : O ∈ convexHull ℝ ((A.erase x : Finset Plane) : Set Plane) :=
      convexHull_mono hsub hOmem
    have hyin : y ∈ convexHull ℝ ((A.erase x : Finset Plane) : Set Plane) :=
      subset_convexHull ℝ _ (mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
    have hcomb : (1 - 1 / t) • O + (1 / t) • y = x := by
      have hy' : y = O + t • (x - O) := eq_add_of_sub_eq' hsc
      rw [hy']
      apply plane_ext
      · change (1 - 1 / t) * O 0 + 1 / t * (O 0 + t * (x 0 - O 0)) = x 0
        field_simp [ht_pos.ne']
        ring
      · change (1 - 1 / t) * O 1 + 1 / t * (O 1 + t * (x 1 - O 1)) = x 1
        field_simp [ht_pos.ne']
        ring
    have hxin : x ∈ convexHull ℝ ((A.erase x : Finset Plane) : Set Plane) := by
      have h1t : 0 ≤ 1 - 1 / t := by
        rw [sub_nonneg]
        exact (div_le_one ht_pos).mpr ht1.le
      have hconv := convex_convexHull ℝ ((A.erase x : Finset Plane) : Set Plane)
        hOin hyin h1t (show 0 ≤ 1 / t by positivity) (by ring)
      rwa [hcomb] at hconv
    exact hA x hx hxin

lemma cap_cross_nonneg {O a b x : Plane} {D : ℝ} (hD : 0 < D) (hab : a ≠ b)
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hxD : normSq (x - O) ≤ D)
    (hOab : 0 ≤ orient a b O) (hxQ : orient a b x ≤ 0) :
    0 ≤ cross (a - O) (x - O) ∧ 0 ≤ cross (x - O) (b - O) := by
  let u := a - O
  let v := b - O
  let w := x - O
  have huv_eq : orient a b O = cross u v := by
    unfold orient cross
    change (b 0 - a 0) * (O 1 - a 1) - (b 1 - a 1) * (O 0 - a 0) =
      (a 0 - O 0) * (b 1 - O 1) - (a 1 - O 1) * (b 0 - O 0)
    ring
  have hor_eq : orient a b x = cross u v - cross u w - cross w v := by
    unfold orient cross
    change (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) =
      ((a 0 - O 0) * (b 1 - O 1) - (a 1 - O 1) * (b 0 - O 0)) -
      ((a 0 - O 0) * (x 1 - O 1) - (a 1 - O 1) * (x 0 - O 0)) -
      ((x 0 - O 0) * (b 1 - O 1) - (x 1 - O 1) * (b 0 - O 0))
    ring
  have hsum_ge : cross u v ≤ cross u w + cross w v := by linarith
  have hdot_lt : dot v u < D := by
    have hpos : 0 < normSq (u - v) := by
      have : u - v = a - b := by simp [u, v]
      rw [this]
      exact normSq_sub_pos hab
    have hexp : normSq (u - v) = normSq u + normSq v - 2 * dot v u := by
      unfold normSq dot
      change (u 0 - v 0) * (u 0 - v 0) + (u 1 - v 1) * (u 1 - v 1) =
        (u 0 * u 0 + u 1 * u 1) + (v 0 * v 0 + v 1 * v 1) - 2 * (v 0 * u 0 + v 1 * u 1)
      ring
    linarith
  rcases eq_or_lt_of_le (huv_eq ▸ hOab) with huv0 | huv_pos
  · have hlag := lagrange_id u v
    rw [← huv0] at hlag
    have hdot_uv : dot u v = dot v u := by unfold dot; ring
    have hduv_neg : dot u v = -D := by
      have hsq : dot u v ^ 2 = D ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · linarith
      · exact hneg
    have hv_eq : v = -u := by
      have hns : normSq (v + u) = 0 := by
        have hexp : normSq (v + u) = normSq v + normSq u + 2 * dot u v := by
          unfold normSq dot
          change (v 0 + u 0) * (v 0 + u 0) + (v 1 + u 1) * (v 1 + u 1) =
            (v 0 * v 0 + v 1 * v 1) + (u 0 * u 0 + u 1 * u 1) + 2 * (u 0 * v 0 + u 1 * v 1)
          ring
        linarith
      exact eq_neg_of_add_eq_zero_left ((normSq_eq_zero_iff _).mp hns)
    have hcwv : cross w v = cross u w := by
      rw [hv_eq]
      unfold cross
      change w 0 * (-u 1) - w 1 * (-u 0) = u 0 * w 1 - u 1 * w 0
      ring
    exact ⟨by linarith, by linarith⟩
  · constructor
    · by_contra hneg
      push Not at hneg
      have hid : cross u v * dot w u = cross w v * normSq u + cross u w * dot v u := by
        unfold normSq cross dot
        ring
      have hgt : cross u v * D < cross u v * dot w u := by
        rw [hid, haD]
        nlinarith
      have hdwu : D < dot w u := by nlinarith
      have hcs : dot w u ^ 2 ≤ normSq w * normSq u := cauchy_schwarz_sq w u
      nlinarith
    · by_contra hneg
      push Not at hneg
      have hid : cross u v * dot w v = cross w v * dot v u + cross u w * normSq v := by
        unfold normSq cross dot
        ring
      have hgt : cross u v * D < cross u v * dot w v := by
        rw [hid, hbD]
        nlinarith
      have hdwv : D < dot w v := by nlinarith
      have hcs : dot w v ^ 2 ≤ normSq w * normSq v := cauchy_schwarz_sq w v
      nlinarith

lemma unit_semicircle_cross {c1 s1 c2 s2 : ℝ}
    (h1 : c1 ^ 2 + s1 ^ 2 = 1) (h2 : c2 ^ 2 + s2 ^ 2 = 1)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hc : c2 < c1) :
    0 ≤ c1 * s2 - s1 * c2 ∧ (¬ (c1 = 1 ∧ c2 = -1) → 0 < c1 * s2 - s1 * c2) := by
  have hc1_le : c1 ≤ 1 := by nlinarith
  have hc2_ge : -1 ≤ c2 := by nlinarith
  have hge : 0 ≤ c1 * s2 - s1 * c2 := by
    by_cases hsign : c1 ≥ 0 ∧ c2 ≤ 0
    · nlinarith
    · push Not at hsign
      by_cases hc1p : 0 ≤ c1
      · have hc2p : 0 < c2 := hsign hc1p
        have hdiff : (c1 * s2) ^ 2 - (s1 * c2) ^ 2 = c1 ^ 2 - c2 ^ 2 := by
          have hs1sq : s1 ^ 2 = 1 - c1 ^ 2 := by linarith
          have hs2sq : s2 ^ 2 = 1 - c2 ^ 2 := by linarith
          calc (c1 * s2) ^ 2 - (s1 * c2) ^ 2
              = c1 ^ 2 * s2 ^ 2 - s1 ^ 2 * c2 ^ 2 := by ring
            _ = c1 ^ 2 * (1 - c2 ^ 2) - (1 - c1 ^ 2) * c2 ^ 2 := by rw [hs1sq, hs2sq]
            _ = c1 ^ 2 - c2 ^ 2 := by ring
        have hsum_nn : 0 ≤ c1 * s2 + s1 * c2 := by nlinarith
        nlinarith
      · push Not at hc1p
        have hdiff : (s1 * (-c2)) ^ 2 - ((-c1) * s2) ^ 2 = c2 ^ 2 - c1 ^ 2 := by
          have hs1sq : s1 ^ 2 = 1 - c1 ^ 2 := by linarith
          have hs2sq : s2 ^ 2 = 1 - c2 ^ 2 := by linarith
          calc (s1 * (-c2)) ^ 2 - ((-c1) * s2) ^ 2
              = s1 ^ 2 * c2 ^ 2 - c1 ^ 2 * s2 ^ 2 := by ring
            _ = (1 - c1 ^ 2) * c2 ^ 2 - c1 ^ 2 * (1 - c2 ^ 2) := by rw [hs1sq, hs2sq]
            _ = c2 ^ 2 - c1 ^ 2 := by ring
        have hsum_nn : 0 ≤ s1 * (-c2) + (-c1) * s2 := by nlinarith
        nlinarith
  refine ⟨hge, fun hnot => lt_of_le_of_ne hge (Ne.symm fun heq => ?_)⟩
  have hmul : (c1 * s2 - s1 * c2) * (c1 * s2 + s1 * c2) = c1 ^ 2 - c2 ^ 2 := by
    have hs1sq : s1 ^ 2 = 1 - c1 ^ 2 := by linarith
    have hs2sq : s2 ^ 2 = 1 - c2 ^ 2 := by linarith
    calc (c1 * s2 - s1 * c2) * (c1 * s2 + s1 * c2)
        = c1 ^ 2 * s2 ^ 2 - s1 ^ 2 * c2 ^ 2 := by ring
      _ = c1 ^ 2 * (1 - c2 ^ 2) - (1 - c1 ^ 2) * c2 ^ 2 := by rw [hs1sq, hs2sq]
      _ = c1 ^ 2 - c2 ^ 2 := by ring
  rw [heq, zero_mul] at hmul
  have hc2_eq : c2 = -c1 := by nlinarith
  have hc1_pos : 0 < c1 := by linarith
  have hs_eq : s1 = s2 := by
    have : s1 ^ 2 = s2 ^ 2 := by nlinarith
    nlinarith
  rw [hc2_eq, hs_eq] at heq
  have hs2_zero : s2 = 0 := by nlinarith
  have hc1_one : c1 = 1 := by nlinarith
  exact hnot ⟨hc1_one, by linarith⟩

lemma cap_unit_props {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O)
    {x : Plane} (hx : x ∈ capSet A a b) :
    let r := Real.sqrt (normSq (x - O))
    let c := dot (x - O) (a - O) / (r * Real.sqrt D)
    let s := cross (a - O) (x - O) / (r * Real.sqrt D)
    0 < r ∧ c ^ 2 + s ^ 2 = 1 ∧ 0 ≤ s ∧ capScore O a x = -Real.sqrt D * c := by
  have hxA : x ∈ A := (mem_filter.mp hx).1
  have hxQ : orient a b x ≤ 0 := (mem_filter.mp hx).2
  have hxO : x ≠ O := mem_ne_center hA hD hOmem hxA
  have hnx : 0 < normSq (x - O) := normSq_sub_pos hxO
  have hr : 0 < Real.sqrt (normSq (x - O)) := Real.sqrt_pos.mpr hnx
  have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hcr_nn : 0 ≤ cross (a - O) (x - O) :=
    (cap_cross_nonneg hD hab haD hbD (hle x hxA) hOab hxQ).1
  refine ⟨hr, ?_, div_nonneg hcr_nn (mul_pos hr hrD).le, ?_⟩
  · have hlag := lagrange_id (a - O) (x - O)
    have hdot_sym : dot (x - O) (a - O) = dot (a - O) (x - O) := by unfold dot; ring
    field_simp [(mul_pos hr hrD).ne']
    rw [Real.sq_sqrt hnx.le, Real.sq_sqrt hD.le, hdot_sym, ← haD]
    linarith
  · unfold capScore
    have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
    field_simp [hr.ne', hrD.ne']

lemma capScore_injOn {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O) :
    Set.InjOn (capScore O a) (capSet A a b : Set Plane) := by
  intro x hx y hy hsc
  have hx' : x ∈ capSet A a b := hx
  have hy' : y ∈ capSet A a b := hy
  obtain ⟨rx_pos, hx_cs, hsx_nn, hscx⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hx'
  obtain ⟨ry_pos, hy_cs, hsy_nn, hscy⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hy'
  have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set rx := Real.sqrt (normSq (x - O))
  set ry := Real.sqrt (normSq (y - O))
  set cx := dot (x - O) (a - O) / (rx * Real.sqrt D)
  set sx := cross (a - O) (x - O) / (rx * Real.sqrt D)
  set cy := dot (y - O) (a - O) / (ry * Real.sqrt D)
  set sy := cross (a - O) (y - O) / (ry * Real.sqrt D)
  have hcx_eq : cx = cy := by
    rw [hscx, hscy] at hsc
    nlinarith
  have hsx_eq : sx = sy := by
    have : sx ^ 2 = sy ^ 2 := by rw [hcx_eq] at hx_cs; linarith
    nlinarith
  have hcr_id : normSq (a - O) * cross (x - O) (y - O) =
      dot (x - O) (a - O) * cross (a - O) (y - O) -
        cross (a - O) (x - O) * dot (y - O) (a - O) := by
    unfold normSq dot cross
    ring
  have hdot_id : normSq (a - O) * dot (x - O) (y - O) =
      dot (x - O) (a - O) * dot (y - O) (a - O) +
        cross (a - O) (x - O) * cross (a - O) (y - O) := by
    unfold normSq dot cross
    ring
  have hdx : dot (x - O) (a - O) = cx * (rx * Real.sqrt D) :=
    (div_eq_iff (mul_pos rx_pos hrD).ne').mp rfl
  have hdy : dot (y - O) (a - O) = cy * (ry * Real.sqrt D) :=
    (div_eq_iff (mul_pos ry_pos hrD).ne').mp rfl
  have hcx' : cross (a - O) (x - O) = sx * (rx * Real.sqrt D) :=
    (div_eq_iff (mul_pos rx_pos hrD).ne').mp rfl
  have hcy' : cross (a - O) (y - O) = sy * (ry * Real.sqrt D) :=
    (div_eq_iff (mul_pos ry_pos hrD).ne').mp rfl
  have hcr0 : cross (x - O) (y - O) = 0 := by
    rw [haD, hdx, hdy, hcx', hcy', hcx_eq, hsx_eq] at hcr_id
    have : D * cross (x - O) (y - O) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hD.ne'
  have hdot_pos : 0 < dot (x - O) (y - O) := by
    rw [haD, hdx, hdy, hcx', hcy', ← hcx_eq, ← hsx_eq] at hdot_id
    have hfac : D * dot (x - O) (y - O) =
        (cx ^ 2 + sx ^ 2) * (rx * Real.sqrt D) * (ry * Real.sqrt D) := by
      linarith
    rw [hx_cs, one_mul] at hfac
    have hpos : 0 < (rx * Real.sqrt D) * (ry * Real.sqrt D) := by positivity
    nlinarith
  exact not_same_ray_from_center hA hD hle hOmem
    (mem_filter.mp hx').1 (mem_filter.mp hy').1 hcr0 hdot_pos

lemma cap_cross_of_score_lt_aux {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O) :
    (∀ x ∈ capSet A a b, capScore O a a ≤ capScore O a x ∧ capScore O a x ≤ capScore O a b) ∧
    (∀ x ∈ capSet A a b, ∀ y ∈ capSet A a b, capScore O a x < capScore O a y →
      0 ≤ cross (x - O) (y - O) ∧ ((x ≠ a ∨ y ≠ b) → 0 < cross (x - O) (y - O))) := by
  have haQ : a ∈ capSet A a b := mem_filter.mpr ⟨haA, by rw [orient_self1]⟩
  have hbQ : b ∈ capSet A a b := mem_filter.mpr ⟨hbA, by rw [orient_self2]⟩
  have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hscore_a : capScore O a a = -Real.sqrt D := by
    unfold capScore
    have : dot (a - O) (a - O) = D := haD
    rw [this, haD]
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
    field_simp [hrD.ne']
    linarith
  have hcr_rel : ∀ x ∈ capSet A a b, ∀ y ∈ capSet A a b,
      cross (x - O) (y - O) =
        Real.sqrt (normSq (x - O)) * Real.sqrt (normSq (y - O)) *
          ((dot (x - O) (a - O) / (Real.sqrt (normSq (x - O)) * Real.sqrt D)) *
            (cross (a - O) (y - O) / (Real.sqrt (normSq (y - O)) * Real.sqrt D)) -
          (cross (a - O) (x - O) / (Real.sqrt (normSq (x - O)) * Real.sqrt D)) *
            (dot (y - O) (a - O) / (Real.sqrt (normSq (y - O)) * Real.sqrt D))) := by
    intro x hx y hy
    obtain ⟨rx_pos, _, _, _⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hx
    obtain ⟨ry_pos, _, _, _⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hy
    have hcr_id : normSq (a - O) * cross (x - O) (y - O) =
        dot (x - O) (a - O) * cross (a - O) (y - O) -
          cross (a - O) (x - O) * dot (y - O) (a - O) := by
      unfold normSq dot cross
      ring
    have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
    field_simp [rx_pos.ne', ry_pos.ne', hrD.ne']
    rw [Real.sq_sqrt hD.le, haD] at *
    linarith
  have hmin : ∀ x ∈ capSet A a b, capScore O a a ≤ capScore O a x := by
    intro x hx
    obtain ⟨_, hx_cs, _, hscx⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hx
    have hcx_le : dot (x - O) (a - O) / (Real.sqrt (normSq (x - O)) * Real.sqrt D) ≤ 1 := by
      nlinarith
    rw [hscore_a, hscx]
    nlinarith
  have hmax : ∀ x ∈ capSet A a b, capScore O a x ≤ capScore O a b := by
    intro x hx
    by_contra hgt
    push Not at hgt
    obtain ⟨rx_pos, hx_cs, hsx_nn, hscx⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hx
    obtain ⟨rb_pos, hb_cs, hsb_nn, hscb⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hbQ
    have hlt_c : dot (x - O) (a - O) / (Real.sqrt (normSq (x - O)) * Real.sqrt D) <
        dot (b - O) (a - O) / (Real.sqrt (normSq (b - O)) * Real.sqrt D) := by
      rw [hscx, hscb] at hgt
      nlinarith
    have hcb_ne1 : dot (b - O) (a - O) / (Real.sqrt (normSq (b - O)) * Real.sqrt D) ≠ 1 := by
      intro hcb1
      have hsc_eq : capScore O a b = capScore O a a := by
        rw [hscb, hcb1, hscore_a]; ring
      exact hab (capScore_injOn hA hD hab hle hOmem haD hbD hOab hbQ haQ hsc_eq).symm
    have hpos_unit := (unit_semicircle_cross hb_cs hx_cs hsb_nn hsx_nn hlt_c).2
      (fun h => hcb_ne1 h.1)
    have hcr_bx : 0 < cross (b - O) (x - O) := by
      rw [hcr_rel b hbQ x hx]
      exact mul_pos (mul_pos rb_pos rx_pos) hpos_unit
    have hcr_xb : 0 ≤ cross (x - O) (b - O) :=
      (cap_cross_nonneg hD hab haD hbD (hle x (mem_filter.mp hx).1) hOab (mem_filter.mp hx).2).2
    rw [cross_anticomm] at hcr_bx
    linarith
  refine ⟨fun x hx => ⟨hmin x hx, hmax x hx⟩, fun x hx y hy hlt => ?_⟩
  obtain ⟨rx_pos, hx_cs, hsx_nn, hscx⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hx
  obtain ⟨ry_pos, hy_cs, hsy_nn, hscy⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hy
  have hc_lt : dot (y - O) (a - O) / (Real.sqrt (normSq (y - O)) * Real.sqrt D) <
      dot (x - O) (a - O) / (Real.sqrt (normSq (x - O)) * Real.sqrt D) := by
    rw [hscx, hscy] at hlt
    nlinarith
  have hunit := unit_semicircle_cross hx_cs hy_cs hsx_nn hsy_nn hc_lt
  rw [hcr_rel x hx y hy]
  refine ⟨mul_nonneg (mul_pos rx_pos ry_pos).le hunit.1, fun hne => ?_⟩
  apply mul_pos (mul_pos rx_pos ry_pos)
  apply hunit.2
  rintro ⟨hcx1, hcy_neg1⟩
  have hxa : x = a := by
    apply capScore_injOn hA hD hab hle hOmem haD hbD hOab hx haQ
    rw [hscx, hcx1, hscore_a]; ring
  have hyb : y = b := by
    have hby : capScore O a b ≤ capScore O a y := by
      obtain ⟨_, hb_cs, _, hscb⟩ := cap_unit_props hA hD hab hle hOmem haD hbD hOab hbQ
      have hcb_ge : -1 ≤ dot (b - O) (a - O) / (Real.sqrt (normSq (b - O)) * Real.sqrt D) := by
        nlinarith
      rw [hscb, hscy, hcy_neg1]
      nlinarith
    have hyb_le : capScore O a y ≤ capScore O a b := hmax y hy
    exact capScore_injOn hA hD hab hle hOmem haD hbD hOab hy hbQ (le_antisymm hyb_le hby)
  rcases hne with h1 | h2
  · exact h1 hxa
  · exact h2 hyb

lemma cap_orient_neg {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O)
    {x y z : Plane} (hx : x ∈ capSet A a b) (hy : y ∈ capSet A a b) (hz : z ∈ capSet A a b)
    (hxy : capScore O a x < capScore O a y) (hyz : capScore O a y < capScore O a z) :
    orient x z y < 0 := by
  have haux := cap_cross_of_score_lt_aux hA hD haA hbA hab hle hOmem haD hbD hOab
  have hy_ne_a : y ≠ a := fun h => by rw [h] at hxy; linarith [(haux.1 x hx).1]
  have hy_ne_b : y ≠ b := fun h => by rw [h] at hyz; linarith [(haux.1 z hz).2]
  have hxy_cr : 0 < cross (x - O) (y - O) := (haux.2 x hx y hy hxy).2 (Or.inr hy_ne_b)
  have hyz_cr : 0 < cross (y - O) (z - O) := (haux.2 y hy z hz hyz).2 (Or.inl hy_ne_a)
  have hxz_cr_nn : 0 ≤ cross (x - O) (z - O) := (haux.2 x hx z hz (lt_trans hxy hyz)).1
  have hxA : x ∈ A := (mem_filter.mp hx).1
  have hyA : y ∈ A := (mem_filter.mp hy).1
  have hzA : z ∈ A := (mem_filter.mp hz).1
  have hxy_ne : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
  have hyz_ne : y ≠ z := fun h => by rw [h] at hyz; exact lt_irrefl _ hyz
  have hxz_ne : x ≠ z := fun h => by rw [h] at hxy; linarith
  rcases eq_or_lt_of_le hxz_cr_nn with hxz0 | hxz_pos
  · have hnot : ¬ (x ≠ a ∨ z ≠ b) := fun h =>
      (hxz0.symm ▸ (haux.2 x hx z hz (lt_trans hxy hyz)).2 h).false
    push Not at hnot
    rw [hnot.1, hnot.2]
    have hle0 : orient a b y ≤ 0 := (mem_filter.mp hy).2
    have hne0 : orient a b y ≠ 0 :=
      not_collinear_of_convexPosition hA haA hbA hyA hab hy_ne_b.symm hy_ne_a
    exact lt_of_le_of_ne hle0 hne0
  · by_contra hge
    push Not at hge
    let α : ℝ := cross (y - O) (z - O) / cross (x - O) (z - O)
    let β : ℝ := cross (x - O) (y - O) / cross (x - O) (z - O)
    have hα_pos : 0 < α := div_pos hyz_cr hxz_pos
    have hβ_pos : 0 < β := div_pos hxy_cr hxz_pos
    have hcomb_vec : y - O = α • (x - O) + β • (z - O) := by
      have hc := cramer_id (x - O) (y - O) (z - O)
      apply smul_right_injective Plane hxz_pos.ne'
      simp only [smul_add, smul_smul, α, β]
      rw [mul_div_cancel₀ _ hxz_pos.ne', mul_div_cancel₀ _ hxz_pos.ne']
      have hzx : cross (z - O) (x - O) = -cross (x - O) (z - O) := cross_anticomm _ _
      rw [hzx, neg_smul] at hc
      have h2 : cross (x - O) (z - O) • (y - O) =
          cross (y - O) (z - O) • (x - O) + cross (x - O) (y - O) • (z - O) := by
        apply plane_ext
        · change cross (x - O) (z - O) * (y - O) 0 =
            cross (y - O) (z - O) * (x - O) 0 + cross (x - O) (y - O) * (z - O) 0
          unfold cross
          ring
        · change cross (x - O) (z - O) * (y - O) 1 =
            cross (y - O) (z - O) * (x - O) 1 + cross (x - O) (y - O) * (z - O) 1
          unfold cross
          ring
      exact h2
    have hor_eq : orient x z y = cross (x - O) (z - O) * (1 - α - β) := by
      have h1 : orient x z y =
          cross (x - O) (z - O) - cross (x - O) (y - O) - cross (y - O) (z - O) := by
        unfold orient cross
        change (z 0 - x 0) * (y 1 - x 1) - (z 1 - x 1) * (y 0 - x 0) =
          ((x 0 - O 0) * (z 1 - O 1) - (x 1 - O 1) * (z 0 - O 0)) -
          ((x 0 - O 0) * (y 1 - O 1) - (x 1 - O 1) * (y 0 - O 0)) -
          ((y 0 - O 0) * (z 1 - O 1) - (y 1 - O 1) * (z 0 - O 0))
        ring
      rw [h1]
      simp only [α, β]
      field_simp [hxz_pos.ne']
      ring
    have hab_le1 : α + β ≤ 1 := by
      rw [hor_eq] at hge
      nlinarith
    rcases eq_or_lt_of_le hab_le1 with hab1 | hab_lt1
    · have hcomb : α • x + β • z = y := by
        have hy' : y = O + α • (x - O) + β • (z - O) := by
          rw [add_assoc]
          exact eq_add_of_sub_eq' hcomb_vec
        rw [hy']
        apply plane_ext
        · change α * x 0 + β * z 0 = O 0 + α * (x 0 - O 0) + β * (z 0 - O 0)
          linear_combination O 0 * hab1
        · change α * x 1 + β * z 1 = O 1 + α * (x 1 - O 1) + β * (z 1 - O 1)
          linear_combination O 1 * hab1
      exact hA y hyA (mem_convexHull_pair
        (mem_erase.mpr ⟨hxy_ne, hxA⟩) (mem_erase.mpr ⟨hyz_ne.symm, hzA⟩)
        hα_pos.le hβ_pos.le hab1 hcomb)
    · have hy_lt_D : normSq (y - O) < D := by
        rw [hcomb_vec]
        have hexp : normSq (α • (x - O) + β • (z - O)) =
            α ^ 2 * normSq (x - O) + 2 * α * β * dot (x - O) (z - O) + β ^ 2 * normSq (z - O) := by
          unfold normSq dot
          change (α * (x - O) 0 + β * (z - O) 0) * (α * (x - O) 0 + β * (z - O) 0) +
              (α * (x - O) 1 + β * (z - O) 1) * (α * (x - O) 1 + β * (z - O) 1) =
            α ^ 2 * ((x - O) 0 * (x - O) 0 + (x - O) 1 * (x - O) 1) +
            2 * α * β * ((x - O) 0 * (z - O) 0 + (x - O) 1 * (z - O) 1) +
            β ^ 2 * ((z - O) 0 * (z - O) 0 + (z - O) 1 * (z - O) 1)
          ring
        rw [hexp]
        have hxD : normSq (x - O) ≤ D := hle x hxA
        have hzD : normSq (z - O) ≤ D := hle z hzA
        have hdot_le : dot (x - O) (z - O) ≤ D := by
          have hcs := cauchy_schwarz_sq (x - O) (z - O)
          nlinarith [normSq_nonneg (x - O), normSq_nonneg (z - O)]
        have hsq_lt : (α + β) ^ 2 < 1 := by nlinarith
        have h1 : α ^ 2 * normSq (x - O) ≤ α ^ 2 * D := by nlinarith [sq_nonneg α]
        have h2 : 2 * α * β * dot (x - O) (z - O) ≤ 2 * α * β * D :=
          mul_le_mul_of_nonneg_left hdot_le (by positivity)
        have h3 : β ^ 2 * normSq (z - O) ≤ β ^ 2 * D := by nlinarith [sq_nonneg β]
        nlinarith
      have hsub : ((A.filter (fun q => normSq (q - O) = D) : Finset Plane) : Set Plane) ⊆
          ((A.erase y : Finset Plane) : Set Plane) := by
        intro q hq
        simp only [mem_coe, mem_filter, mem_erase] at hq ⊢
        refine ⟨?_, hq.1⟩
        intro hqy
        rw [hqy] at hq
        linarith
      have hOin : O ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) :=
        convexHull_mono hsub hOmem
      have hxin : x ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) :=
        subset_convexHull ℝ _ (mem_erase.mpr ⟨hxy_ne, hxA⟩)
      have hzin : z ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) :=
        subset_convexHull ℝ _ (mem_erase.mpr ⟨hyz_ne.symm, hzA⟩)
      let m : Plane := (α / (α + β)) • x + (β / (α + β)) • z
      have hmin : m ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) := by
        apply convex_convexHull ℝ _ hxin hzin (div_nonneg hα_pos.le (by linarith))
          (div_nonneg hβ_pos.le (by linarith))
        field_simp [(show α + β ≠ 0 by linarith)]
      have hcomb : (1 - (α + β)) • O + (α + β) • m = y := by
        have hy' : y = O + α • (x - O) + β • (z - O) := by
          rw [add_assoc]
          exact eq_add_of_sub_eq' hcomb_vec
        rw [hy']
        apply plane_ext
        · change (1 - (α + β)) * O 0 + (α + β) * (α / (α + β) * x 0 + β / (α + β) * z 0) =
            O 0 + α * (x 0 - O 0) + β * (z 0 - O 0)
          field_simp [(show α + β ≠ 0 by linarith)]
          ring
        · change (1 - (α + β)) * O 1 + (α + β) * (α / (α + β) * x 1 + β / (α + β) * z 1) =
            O 1 + α * (x 1 - O 1) + β * (z 1 - O 1)
          field_simp [(show α + β ≠ 0 by linarith)]
          ring
      have hyin : y ∈ convexHull ℝ ((A.erase y : Finset Plane) : Set Plane) := by
        have hconv := convex_convexHull ℝ ((A.erase y : Finset Plane) : Set Plane)
          hOin hmin (show 0 ≤ 1 - (α + β) by linarith) (show 0 ≤ α + β by linarith) (by ring)
        rwa [hcomb] at hconv
      exact hA y hyA hyin

lemma cap_dot_nonpos {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O)
    {x y z : Plane} (hx : x ∈ capSet A a b) (hy : y ∈ capSet A a b) (hz : z ∈ capSet A a b)
    (hxy : capScore O a x < capScore O a y) (hyz : capScore O a y < capScore O a z) :
    dot (x - y) (z - y) ≤ 0 := by
  have haQ : a ∈ capSet A a b := mem_filter.mpr ⟨haA, by rw [orient_self1]⟩
  have hbQ : b ∈ capSet A a b := mem_filter.mpr ⟨hbA, by rw [orient_self2]⟩
  have haux := cap_cross_of_score_lt_aux hA hD haA hbA hab hle hOmem haD hbD hOab
  have hdot_ab : dot (a - y) (b - y) ≤ 0 := by
    have hid := angle_cap_id O a b y D haD hbD
    have hba_pos : 0 < normSq (b - a) := normSq_sub_pos hab.symm
    have hyD : normSq (y - O) ≤ D := hle y (mem_filter.mp hy).1
    have hyQ : orient a b y ≤ 0 := (mem_filter.mp hy).2
    nlinarith
  have hdot_xb : dot (x - y) (b - y) ≤ 0 := by
    by_cases hxa : x = a
    · rw [hxa]; exact hdot_ab
    · have hax : capScore O a a < capScore O a x :=
        lt_of_le_of_ne (haux.1 x hx).1 fun h =>
          hxa (capScore_injOn hA hD hab hle hOmem haD hbD hOab hx haQ h.symm)
      have hyb : capScore O a y < capScore O a b := lt_of_lt_of_le hyz (haux.1 z hz).2
      have hby_ne : b - y ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hyb; exact lt_irrefl _ hyb)
      have hor_ayb : orient a b y < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hy hbQ (lt_trans hax hxy) hyb
      have hor_xyb : orient x b y < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hx hy hbQ hxy hyb
      have hor_axy : orient a y x < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hx hy hax hxy
      have hcr1 : 0 < cross (b - y) (a - y) := by
        have : cross (b - y) (a - y) = -orient a b y := by
          unfold orient cross
          change (b 0 - y 0) * (a 1 - y 1) - (b 1 - y 1) * (a 0 - y 0) =
            -((b 0 - a 0) * (y 1 - a 1) - (b 1 - a 1) * (y 0 - a 0))
          ring
        linarith
      have hcr2 : 0 < cross (b - y) (x - y) := by
        have : cross (b - y) (x - y) = -orient x b y := by
          unfold orient cross
          change (b 0 - y 0) * (x 1 - y 1) - (b 1 - y 1) * (x 0 - y 0) =
            -((b 0 - x 0) * (y 1 - x 1) - (b 1 - x 1) * (y 0 - x 0))
          ring
        linarith
      have hcr3 : 0 < cross (a - y) (x - y) := by
        have : cross (a - y) (x - y) = -orient a y x := by
          unfold orient cross
          change (a 0 - y 0) * (x 1 - y 1) - (a 1 - y 1) * (x 0 - y 0) =
            -((y 0 - a 0) * (x 1 - a 1) - (y 1 - a 1) * (x 0 - a 0))
          ring
        linarith
      have hdot_ba : dot (b - y) (a - y) ≤ 0 := by
        have : dot (b - y) (a - y) = dot (a - y) (b - y) := by unfold dot; ring
        linarith
      have hres := obtuse_transfer hby_ne (mul_pos hcr1 hcr2) (mul_pos hcr3 hcr2) hdot_ba
      have : dot (x - y) (b - y) = dot (b - y) (x - y) := by unfold dot; ring
      linarith
  by_cases hzb : z = b
  · rw [hzb]; exact hdot_xb
  · have hzb_lt : capScore O a z < capScore O a b :=
      lt_of_le_of_ne (haux.1 z hz).2 fun h =>
        hzb (capScore_injOn hA hD hab hle hOmem haD hbD hOab hz hbQ h)
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hxy; exact lt_irrefl _ hxy)
    have hor_xyb : orient x b y < 0 :=
      cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hx hy hbQ hxy (lt_trans hyz hzb_lt)
    have hor_xyz : orient x z y < 0 :=
      cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hx hy hz hxy hyz
    have hor_yzb : orient y b z < 0 :=
      cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hy hz hbQ hyz hzb_lt
    have hcr1 : cross (x - y) (b - y) < 0 := by
      have : cross (x - y) (b - y) = orient x b y := by
        unfold orient cross
        change (x 0 - y 0) * (b 1 - y 1) - (x 1 - y 1) * (b 0 - y 0) =
          (b 0 - x 0) * (y 1 - x 1) - (b 1 - x 1) * (y 0 - x 0)
        ring
      linarith
    have hcr2 : cross (x - y) (z - y) < 0 := by
      have : cross (x - y) (z - y) = orient x z y := by
        unfold orient cross
        change (x 0 - y 0) * (z 1 - y 1) - (x 1 - y 1) * (z 0 - y 0) =
          (z 0 - x 0) * (y 1 - x 1) - (z 1 - x 1) * (y 0 - x 0)
        ring
      linarith
    have hcr3 : cross (b - y) (z - y) < 0 := hor_yzb
    exact (obtuse_transfer hxy_ne (mul_pos_of_neg_of_neg hcr1 hcr2)
      (mul_pos_of_neg_of_neg hcr3 hcr2) hdot_xb).le

lemma cap_dist_lt {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O)
    {x y z : Plane} (hx : x ∈ capSet A a b) (hy : y ∈ capSet A a b) (hz : z ∈ capSet A a b)
    (hxy : capScore O a x < capScore O a y) (hyz : capScore O a y < capScore O a z) :
    dist x y < dist x z ∧ dist z y < dist z x := by
  have hdot := cap_dot_nonpos hA hD haA hbA hab hle hOmem haD hbD hOab hx hy hz hxy hyz
  have hxy_ne : x ≠ y := fun h => by rw [h] at hxy; exact lt_irrefl _ hxy
  have hyz_ne : y ≠ z := fun h => by rw [h] at hyz; exact lt_irrefl _ hyz
  have hnx : 0 < normSq (x - y) := normSq_sub_pos hxy_ne
  have hnz : 0 < normSq (z - y) := normSq_sub_pos hyz_ne.symm
  have hexp : normSq (x - z) = normSq (x - y) + normSq (z - y) - 2 * dot (x - y) (z - y) := by
    unfold normSq dot
    change (x 0 - z 0) * (x 0 - z 0) + (x 1 - z 1) * (x 1 - z 1) =
      ((x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1)) +
      ((z 0 - y 0) * (z 0 - y 0) + (z 1 - y 1) * (z 1 - y 1)) -
      2 * ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1))
    ring
  have hsym : normSq (z - x) = normSq (x - z) := by
    unfold normSq dot
    change (z 0 - x 0) * (z 0 - x 0) + (z 1 - x 1) * (z 1 - x 1) =
      (x 0 - z 0) * (x 0 - z 0) + (x 1 - z 1) * (x 1 - z 1)
    ring
  rw [dist_lt_iff_normSq, dist_lt_iff_normSq]
  exact ⟨by linarith, by linarith⟩

lemma cap_witness_in_between {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O)
    {x z p : Plane} (hx : x ∈ capSet A a b) (hz : z ∈ capSet A a b) (hp : p ∈ A)
    (hxz : capScore O a x < capScore O a z) (hor : orient x z p < 0) :
    p ∈ capSet A a b ∧ capScore O a x < capScore O a p ∧ capScore O a p < capScore O a z := by
  have haQ : a ∈ capSet A a b := mem_filter.mpr ⟨haA, by rw [orient_self1]⟩
  have hbQ : b ∈ capSet A a b := mem_filter.mpr ⟨hbA, by rw [orient_self2]⟩
  have haux := cap_cross_of_score_lt_aux hA hD haA hbA hab hle hOmem haD hbD hOab
  have hxA : x ∈ A := (mem_filter.mp hx).1
  have hzA : z ∈ A := (mem_filter.mp hz).1
  have hpQ : p ∈ capSet A a b := by
    rw [capSet, mem_filter]
    refine ⟨hp, ?_⟩
    by_contra hpos
    push Not at hpos
    have hpa : p ≠ a := fun h => by rw [h, orient_self1] at hpos; exact lt_irrefl _ hpos
    have hpb : p ≠ b := fun h => by rw [h, orient_self2] at hpos; exact lt_irrefl _ hpos
    have hpx : p ≠ x := fun h => by rw [h, orient_self1] at hor; exact lt_irrefl _ hor
    have hpz : p ≠ z := fun h => by rw [h, orient_self2] at hor; exact lt_irrefl _ hor
    have ha_in_pzb : ∀ (hzb : z ≠ b) (hza : z ≠ a), orient a z p ≤ 0 → False := by
      intro hzb hza hazp
      have haz_lt : capScore O a a < capScore O a z :=
        lt_of_le_of_ne (haux.1 z hz).1 fun h =>
          hza (capScore_injOn hA hD hab hle hOmem haD hbD hOab hz haQ h.symm)
      have hzb_lt : capScore O a z < capScore O a b :=
        lt_of_le_of_ne (haux.1 z hz).2 fun h =>
          hzb (capScore_injOn hA hD hab hle hOmem haD hbD hOab hz hbQ h)
      have habz : orient a b z < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hz hbQ haz_lt hzb_lt
      have h1 : 0 < orient a z b := by rw [orient_swap23]; linarith
      have h2 : 0 < orient p a b := by rw [orient_cab]; exact hpos
      have h3 : 0 ≤ orient p z a := by rw [orient_cba]; linarith
      have htot : 0 < orient p z b := by rw [orient_sum_eq p z b a]; linarith
      exact not_in_triangle_of_convexPosition hA hp hzA hbA haA hpa.symm hza.symm hab
        h1.le h2.le h3 htot
    have hb_in_axp : ∀ (hxa : x ≠ a) (hxb : x ≠ b), orient x b p ≤ 0 → False := by
      intro hxa hxb hxbp
      have hax_lt : capScore O a a < capScore O a x :=
        lt_of_le_of_ne (haux.1 x hx).1 fun h =>
          hxa (capScore_injOn hA hD hab hle hOmem haD hbD hOab hx haQ h.symm)
      have hxb_lt : capScore O a x < capScore O a b :=
        lt_of_le_of_ne (haux.1 x hx).2 fun h =>
          hxb (capScore_injOn hA hD hab hle hOmem haD hbD hOab hx hbQ h)
      have habx : orient a b x < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hx hbQ hax_lt hxb_lt
      have h1 : 0 ≤ orient b x p := by rw [orient_swap12]; linarith
      have h2 : 0 < orient a b p := hpos
      have h3 : 0 < orient a x b := by rw [orient_swap23]; linarith
      have htot : 0 < orient a x p := by rw [orient_sum_eq a x p b]; linarith
      exact not_in_triangle_of_convexPosition hA haA hxA hp hbA hab.symm hxb.symm hpb.symm
        h1 h2.le h3.le htot
    by_cases hxa : x = a
    · by_cases hzb : z = b
      · rw [hxa, hzb] at hor; linarith
      · have hza : z ≠ a := fun h => by rw [hxa, h] at hxz; exact lt_irrefl _ hxz
        exact ha_in_pzb hzb hza (by rw [← hxa]; exact hor.le)
    · by_cases hzb : z = b
      · have hxb : x ≠ b := fun h => by rw [hzb, h] at hxz; exact lt_irrefl _ hxz
        exact hb_in_axp hxa hxb (by rw [← hzb]; exact hor.le)
      · have hax_lt : capScore O a a < capScore O a x :=
          lt_of_le_of_ne (haux.1 x hx).1 fun h =>
            hxa (capScore_injOn hA hD hab hle hOmem haD hbD hOab hx haQ h.symm)
        have hzb_lt : capScore O a z < capScore O a b :=
          lt_of_le_of_ne (haux.1 z hz).2 fun h =>
            hzb (capScore_injOn hA hD hab hle hOmem haD hbD hOab hz hbQ h)
        have hza : z ≠ a := fun h => by rw [h] at hxz; linarith
        have hxb : x ≠ b := fun h => by rw [h] at hxz; linarith
        by_cases hazp : orient a z p ≤ 0
        · exact ha_in_pzb hzb hza hazp
        · by_cases hxbp : orient x b p ≤ 0
          · exact hb_in_axp hxa hxb hxbp
          · push Not at hazp hxbp
            have hazx : orient a z x < 0 :=
              cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hx hz hax_lt hxz
            have hxbz : orient x b z < 0 :=
              cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hx hz hbQ hxz hzb_lt
            have habx : orient a b x < 0 :=
              cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab haQ hx hbQ
                hax_lt (lt_trans hxz hzb_lt)
            have hxba : 0 < orient x b a := by
              rw [orient_cba]; linarith
            have hqid := quad_orient_id a x z b p
            nlinarith
  refine ⟨hpQ, ?_, ?_⟩
  · by_contra hle_px
    push Not at hle_px
    rcases eq_or_lt_of_le hle_px with hpeq | hplt
    · have hpx : p = x := capScore_injOn hA hD hab hle hOmem haD hbD hOab hpQ hx hpeq
      rw [hpx, orient_self1] at hor
      exact lt_irrefl _ hor
    · have hor2 : orient p z x < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hpQ hx hz hplt hxz
      have : orient p z x = -orient x z p := orient_cba x z p
      linarith
  · by_contra hle_zp
    push Not at hle_zp
    rcases eq_or_lt_of_le hle_zp with hzeq | hzlt
    · have hpz : p = z := capScore_injOn hA hD hab hle hOmem haD hbD hOab hpQ hz hzeq.symm
      rw [hpz, orient_self2] at hor
      exact lt_irrefl _ hor
    · have hor2 : orient x p z < 0 :=
        cap_orient_neg hA hD haA hbA hab hle hOmem haD hbD hOab hx hz hpQ hxz hzlt
      have : orient x p z = -orient x z p := orient_swap23 x p z
      linarith

lemma sum_min_range_bound :
    ∀ t : ℕ, 1 ≤ t → 4 * (∑ m ∈ Finset.range t, min m (t - 1 - m)) ≤ (t - 1) ^ 2 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases h1 : t = 1
    · subst h1; simp
    · by_cases h2 : t = 2
      · subst h2; simp [Finset.sum_range_succ]
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        have hs1 : 1 ≤ s := by omega
        have hstep :
            ∑ m ∈ Finset.range (s + 2), min m (s + 2 - 1 - m) =
              s + ∑ m ∈ Finset.range s, min m (s - 1 - m) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          have hlast : min (s + 1) (s + 2 - 1 - (s + 1)) = 0 := by omega
          have hfirst : min 0 (s + 2 - 1 - 0) = 0 := by omega
          rw [hlast, hfirst, add_zero, add_zero]
          have hshift :
              ∑ m ∈ Finset.range s, min (m + 1) (s + 2 - 1 - (m + 1)) =
                ∑ m ∈ Finset.range s, (1 + min m (s - 1 - m)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm' : m < s := mem_range.mp hm
            omega
          rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one]
        have hs_ih := ih s (by omega) hs1
        rw [hstep]
        have : (s + 2 - 1) ^ 2 = (s - 1) ^ 2 + 4 * s := by
          zify [hs1, show 1 ≤ s + 2 by omega]
          ring
        omega

lemma sum_rank_min {α : Type*} [DecidableEq α] (Q : Finset α) (f : α → ℝ)
    (hinj : Set.InjOn f (Q : Set α)) :
    ∑ p ∈ Q, min (Q.filter (fun u => f u < f p)).card (Q.filter (fun v => f p < f v)).card =
      ∑ m ∈ Finset.range Q.card, min m (Q.card - 1 - m) := by
  let rank : α → ℕ := fun p => (Q.filter (fun u => f u < f p)).card
  have hsplit : ∀ p ∈ Q,
      (Q.filter (fun u => f u < f p)).card + (Q.filter (fun v => f p < f v)).card + 1 = Q.card := by
    intro p hp
    have hdisj : Disjoint (Q.filter (fun u => f u < f p)) (Q.filter (fun v => f p < f v)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; linarith
    have hunion :
        Q.filter (fun u => f u < f p) ∪ Q.filter (fun v => f p < f v) = Q.erase p := by
      ext x
      simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hxQ, hlt⟩ | ⟨hxQ, hgt⟩)
        · exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hxQ⟩
        · exact ⟨fun h => by rw [h] at hgt; exact lt_irrefl _ hgt, hxQ⟩
      · rintro ⟨hxp, hxQ⟩
        have hne : f x ≠ f p := fun h => hxp (hinj hxQ hp h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hxQ, hlt⟩
        · exact Or.inr ⟨hxQ, hgt⟩
    have hcard := card_union_of_disjoint hdisj
    rw [hunion, card_erase_of_mem hp] at hcard
    have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hrank_lt : ∀ p ∈ Q, rank p < Q.card := fun p hp => by
    have := hsplit p hp
    dsimp only [rank]
    omega
  have hrank_inj : Set.InjOn rank (Q : Set α) := by
    intro p hp q hq heq
    by_contra hpq
    have hne : f p ≠ f q := fun h => hpq (hinj hp hq h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : Q.filter (fun u => f u < f p) ⊂ Q.filter (fun u => f u < f q) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, mem_filter.mpr ⟨hp, hlt⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩
        · intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 hlt⟩
      have := Finset.card_lt_card hss
      exact (ne_of_lt this) heq
    · have hss : Q.filter (fun u => f u < f q) ⊂ Q.filter (fun u => f u < f p) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨q, mem_filter.mpr ⟨hq, hgt⟩, fun h => lt_irrefl _ (mem_filter.mp h).2⟩
        · intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 hgt⟩
      have := Finset.card_lt_card hss
      exact (ne_of_lt this) heq.symm
  have himg : Q.image rank = Finset.range Q.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (hrank_lt p hp)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj]
  rw [← himg, Finset.sum_image hrank_inj]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := hsplit p hp
  have hr : (Q.filter (fun v => f p < f v)).card = Q.card - 1 - rank p := by
    dsimp only [rank]; omega
  rw [hr]

lemma cap_good_pairs_bound {A : Finset Plane} (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D) (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hOab : 0 ≤ orient a b O) :
    (capSet A a b).card ^ 2 ≤ 4 * (goodPairsIn A (capSet A a b)).card + 1 := by
  let Q := capSet A a b
  have haQ : a ∈ Q := mem_filter.mpr ⟨haA, by rw [orient_self1]⟩
  have hbQ : b ∈ Q := mem_filter.mpr ⟨hbA, by rw [orient_self2]⟩
  have hQge2 : 2 ≤ Q.card := by
    have hsub : ({a, b} : Finset Plane) ⊆ Q := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({a, b} : Finset Plane).card = 2 := card_pair hab
    linarith [card_le_card hsub]
  have hinj := capScore_injOn hA hD hab hle hOmem haD hbD hOab
  let E : Finset (Plane × Plane) :=
    (Q ×ˢ Q).filter (fun xz => capScore O a xz.1 < capScore O a xz.2)
  let B : Finset (Plane × Plane) :=
    E.filter (fun xz => ∃ p ∈ A, dist p xz.1 = dist p xz.2 ∧ orient xz.1 xz.2 p < 0)
  let GE : Finset (Plane × Plane) :=
    E.filter (fun xz => ¬ ∃ p ∈ A, dist p xz.1 = dist p xz.2 ∧ orient xz.1 xz.2 p < 0)
  have hE_card : E.card = Q.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 Q]
    refine Finset.card_bij (fun xz _ => ({xz.1, xz.2} : Finset Plane)) ?_ ?_ ?_
    · intro xz hxz
      simp only [E, mem_filter, mem_product] at hxz
      have hne : xz.1 ≠ xz.2 := fun h => by rw [h] at hxz; exact lt_irrefl _ hxz.2
      rw [mem_powersetCard]
      refine ⟨?_, card_pair hne⟩
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hxz.1.1
      · exact hxz.1.2
    · intro xz1 h1 xz2 h2 heq
      simp only [E, mem_filter, mem_product] at h1 h2
      have hmem1 : xz1.1 ∈ ({xz2.1, xz2.2} : Finset Plane) := heq ▸ by simp
      have hmem2 : xz1.2 ∈ ({xz2.1, xz2.2} : Finset Plane) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exfalso; rw [h11, h21] at h1; exact lt_irrefl _ h1.2
      · exact Prod.ext h11 h22
      · exfalso; rw [h12, h21] at h1; linarith
      · exfalso; rw [h12, h22] at h1; exact lt_irrefl _ h1.2
    · intro e he
      rw [mem_powersetCard] at he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.2
      have huQ : u ∈ Q := he.1 (by simp)
      have hvQ : v ∈ Q := he.1 (by simp)
      have hne : capScore O a u ≠ capScore O a v := fun h => huv (hinj huQ hvQ h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨huQ, hvQ⟩, hlt⟩, rfl⟩
      · exact ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨hvQ, huQ⟩, hgt⟩, Finset.pair_comm v u⟩
  have hE_split : B.card + GE.card = E.card := Finset.card_filter_add_card_filter_not _
  have hGE_le : GE.card ≤ (goodPairsIn A Q).card := by
    refine Finset.card_le_card_of_injOn (fun xz => ({xz.1, xz.2} : Finset Plane)) ?_ ?_
    · intro xz hxz
      simp only [GE, E, mem_coe, mem_filter, mem_product] at hxz
      have hne : xz.1 ≠ xz.2 := fun h => by rw [h] at hxz; exact lt_irrefl _ hxz.1.2
      simp only [goodPairsIn, mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨?_, card_pair hne⟩, ?_⟩
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hxz.1.1.1
        · exact hxz.1.1.2
      · rw [apexes_pair_eq hne]
        refine bisector_card_le_one_of_no_neg hA
          (mem_filter.mp hxz.1.1.1).1 (mem_filter.mp hxz.1.1.2).1 hne ?_
        intro p hpA hdist
        by_contra hneg
        push Not at hneg
        exact hxz.2 ⟨p, hpA, hdist, hneg⟩
    · intro xz1 h1 xz2 h2 heq
      simp only [GE, E, mem_coe, mem_filter, mem_product] at h1 h2
      dsimp only at heq
      have hmem1 : xz1.1 ∈ ({xz2.1, xz2.2} : Finset Plane) := heq ▸ by simp
      have hmem2 : xz1.2 ∈ ({xz2.1, xz2.2} : Finset Plane) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exfalso; rw [h11, h21] at h1; exact lt_irrefl _ h1.1.2
      · exact Prod.ext h11 h22
      · exfalso; rw [h12, h21] at h1; linarith
      · exfalso; rw [h12, h22] at h1; exact lt_irrefl _ h1.1.2
  let F : Plane → Finset (Plane × Plane) := fun p =>
    B.filter (fun xz => dist p xz.1 = dist p xz.2 ∧ orient xz.1 xz.2 p < 0)
  have hB_sub : B ⊆ Q.biUnion F := by
    intro xz hxz
    simp only [B, E, mem_filter, mem_product] at hxz
    obtain ⟨p, hpA, hdist, hor⟩ := hxz.2
    have hbet := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
      hxz.1.1.1 hxz.1.1.2 hpA hxz.1.2 hor
    exact mem_biUnion.mpr ⟨p, hbet.1,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr hxz.1.1, hxz.1.2⟩,
        ⟨p, hpA, hdist, hor⟩⟩, hdist, hor⟩⟩
  have hF_le : ∀ p ∈ Q,
      (F p).card ≤
        min (Q.filter (fun u => capScore O a u < capScore O a p)).card
          (Q.filter (fun v => capScore O a p < capScore O a v)).card := by
    intro p hpQ
    have hpA : p ∈ A := (mem_filter.mp hpQ).1
    apply le_min
    · refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro xz hxz
        simp only [F, B, E, mem_filter, mem_product, mem_coe] at hxz
        have hbet := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          hxz.1.1.1.1 hxz.1.1.1.2 hpA hxz.1.1.2 hxz.2.2
        exact mem_filter.mpr ⟨hxz.1.1.1.1, hbet.2.1⟩
      · intro xz1 h1 xz2 h2 hfst
        simp only [F, B, E, mem_filter, mem_product, mem_coe] at h1 h2
        have hb1 := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          h1.1.1.1.1 h1.1.1.1.2 hpA h1.1.1.2 h1.2.2
        have hb2 := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          h2.1.1.1.1 h2.1.1.1.2 hpA h2.1.1.2 h2.2.2
        have hd_eq : dist p xz1.2 = dist p xz2.2 := by
          rw [← h1.2.1, hfst, h2.2.1]
        have hsnd : xz1.2 = xz2.2 := by
          by_contra hne
          have hsc_ne : capScore O a xz1.2 ≠ capScore O a xz2.2 :=
            fun h => hne (hinj h1.1.1.1.2 h2.1.1.1.2 h)
          rcases lt_or_gt_of_ne hsc_ne with hlt | hgt
          · have := (cap_dist_lt hA hD haA hbA hab hle hOmem haD hbD hOab
              hpQ h1.1.1.1.2 h2.1.1.1.2 hb1.2.2 hlt).1
            linarith
          · have := (cap_dist_lt hA hD haA hbA hab hle hOmem haD hbD hOab
              hpQ h2.1.1.1.2 h1.1.1.1.2 hb2.2.2 hgt).1
            linarith
        exact Prod.ext hfst hsnd
    · refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro xz hxz
        simp only [F, B, E, mem_filter, mem_product, mem_coe] at hxz
        have hbet := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          hxz.1.1.1.1 hxz.1.1.1.2 hpA hxz.1.1.2 hxz.2.2
        exact mem_filter.mpr ⟨hxz.1.1.1.2, hbet.2.2⟩
      · intro xz1 h1 xz2 h2 hsnd
        simp only [F, B, E, mem_filter, mem_product, mem_coe] at h1 h2
        have hb1 := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          h1.1.1.1.1 h1.1.1.1.2 hpA h1.1.1.2 h1.2.2
        have hb2 := cap_witness_in_between hA hD haA hbA hab hle hOmem haD hbD hOab
          h2.1.1.1.1 h2.1.1.1.2 hpA h2.1.1.2 h2.2.2
        have hd_eq : dist p xz1.1 = dist p xz2.1 := by
          rw [h1.2.1, hsnd, ← h2.2.1]
        have hfst : xz1.1 = xz2.1 := by
          by_contra hne
          have hsc_ne : capScore O a xz1.1 ≠ capScore O a xz2.1 :=
            fun h => hne (hinj h1.1.1.1.1 h2.1.1.1.1 h)
          rcases lt_or_gt_of_ne hsc_ne with hlt | hgt
          · have := (cap_dist_lt hA hD haA hbA hab hle hOmem haD hbD hOab
              h1.1.1.1.1 h2.1.1.1.1 hpQ hlt hb2.2.1).2
            linarith
          · have := (cap_dist_lt hA hD haA hbA hab hle hOmem haD hbD hOab
              h2.1.1.1.1 h1.1.1.1.1 hpQ hgt hb1.2.1).2
            linarith
        exact Prod.ext hfst hsnd
  have hB_le : 4 * B.card ≤ (Q.card - 1) ^ 2 := by
    have h1 : B.card ≤ ∑ p ∈ Q, (F p).card := le_trans (card_le_card hB_sub) card_biUnion_le
    have h2 : ∑ p ∈ Q, (F p).card ≤
        ∑ p ∈ Q, min (Q.filter (fun u => capScore O a u < capScore O a p)).card
          (Q.filter (fun v => capScore O a p < capScore O a v)).card :=
      Finset.sum_le_sum hF_le
    rw [sum_rank_min Q (capScore O a) hinj] at h2
    have h3 := sum_min_range_bound Q.card (by omega)
    omega
  have hchoose : 2 * Q.card.choose 2 = Q.card * (Q.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self Q.card).two_dvd
  zify [show 1 ≤ Q.card by omega] at hB_le hchoose hE_card hE_split hGE_le hQge2 ⊢
  nlinarith

lemma cap_inter_eq_singleton {O u v w x : Plane} {D : ℝ}
    (huD : normSq (u - O) = D) (hvD : normSq (v - O) = D) (hwD : normSq (w - O) = D)
    (hxD : normSq (x - O) ≤ D) (hor : 0 < orient u v w)
    (h1 : orient u v x ≤ 0) (h2 : orient v w x ≤ 0) : x = v := by
  have hcr_dot : orient u v w * dot (x - v) (v - O) =
      (-orient u v x) * dot (v - w) (v - O) + (-orient v w x) * dot (v - u) (v - O) := by
    unfold orient cross dot
    change ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) *
        ((x 0 - v 0) * (v 0 - O 0) + (x 1 - v 1) * (v 1 - O 1)) =
      (-((v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0))) *
        ((v 0 - w 0) * (v 0 - O 0) + (v 1 - w 1) * (v 1 - O 1)) +
      (-((w 0 - v 0) * (x 1 - v 1) - (w 1 - v 1) * (x 0 - v 0))) *
        ((v 0 - u 0) * (v 0 - O 0) + (v 1 - u 1) * (v 1 - O 1))
    ring
  have hdv_w : 2 * dot (v - w) (v - O) = normSq (v - w) := by
    have : 2 * dot (v - w) (v - O) = normSq (v - O) + normSq (v - w) - normSq (w - O) := by
      unfold normSq dot
      change 2 * ((v 0 - w 0) * (v 0 - O 0) + (v 1 - w 1) * (v 1 - O 1)) =
        ((v 0 - O 0) * (v 0 - O 0) + (v 1 - O 1) * (v 1 - O 1)) +
        ((v 0 - w 0) * (v 0 - w 0) + (v 1 - w 1) * (v 1 - w 1)) -
        ((w 0 - O 0) * (w 0 - O 0) + (w 1 - O 1) * (w 1 - O 1))
      ring
    linarith
  have hdv_u : 2 * dot (v - u) (v - O) = normSq (v - u) := by
    have : 2 * dot (v - u) (v - O) = normSq (v - O) + normSq (v - u) - normSq (u - O) := by
      unfold normSq dot
      change 2 * ((v 0 - u 0) * (v 0 - O 0) + (v 1 - u 1) * (v 1 - O 1)) =
        ((v 0 - O 0) * (v 0 - O 0) + (v 1 - O 1) * (v 1 - O 1)) +
        ((v 0 - u 0) * (v 0 - u 0) + (v 1 - u 1) * (v 1 - u 1)) -
        ((u 0 - O 0) * (u 0 - O 0) + (u 1 - O 1) * (u 1 - O 1))
      ring
    linarith
  have hdot_nn : 0 ≤ dot (x - v) (v - O) := by
    have hnn1 : 0 ≤ dot (v - w) (v - O) := by linarith [normSq_nonneg (v - w)]
    have hnn2 : 0 ≤ dot (v - u) (v - O) := by linarith [normSq_nonneg (v - u)]
    nlinarith
  have hexp : normSq (x - O) = normSq (x - v) + 2 * dot (x - v) (v - O) + normSq (v - O) := by
    unfold normSq dot
    change (x 0 - O 0) * (x 0 - O 0) + (x 1 - O 1) * (x 1 - O 1) =
      ((x 0 - v 0) * (x 0 - v 0) + (x 1 - v 1) * (x 1 - v 1)) +
      2 * ((x 0 - v 0) * (v 0 - O 0) + (x 1 - v 1) * (v 1 - O 1)) +
      ((v 0 - O 0) * (v 0 - O 0) + (v 1 - O 1) * (v 1 - O 1))
    ring
  have hns0 : normSq (x - v) = 0 := le_antisymm (by linarith) (normSq_nonneg _)
  exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp hns0)

lemma three_cap_good_pairs {A : Finset Plane} (hA : ConvexPosition A)
    {O a b c : Plane} {D : ℝ} (hD : 0 < D)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D) (hcD : normSq (c - O) = D)
    (habc : 0 < orient a b c) (hOab : 0 < orient a b O)
    (hObc : 0 < orient b c O) (hOca : 0 < orient c a O) :
    A.card ^ 2 + 6 * A.card ≤ 12 * (goodPairsIn A A).card := by
  let Q1 := capSet A a b
  let Q2 := capSet A b c
  let Q3 := capSet A c a
  have hcover : Q1 ∪ Q2 ∪ Q3 = A := by
    ext x
    simp only [Q1, Q2, Q3, capSet, mem_union, mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_contra hnot
      push Not at hnot
      have h1 : 0 < orient a b x := hnot.1.1 hx
      have h2 : 0 < orient b c x := hnot.1.2 hx
      have h3 : 0 < orient c a x := hnot.2 hx
      have hxa : x ≠ a := fun h => by rw [h, orient_self1] at h1; exact lt_irrefl _ h1
      have hxb : x ≠ b := fun h => by rw [h, orient_self2] at h1; exact lt_irrefl _ h1
      have hxc : x ≠ c := fun h => by rw [h, orient_self2] at h2; exact lt_irrefl _ h2
      have hxbc : 0 < orient x b c := by rw [orient_cab]; exact h2
      have haxc : 0 < orient a x c := by rw [orient_cyclic, orient_cyclic]; exact h3
      exact not_in_triangle_of_convexPosition hA haA hbA hcA hx hxa hxb hxc
        hxbc.le haxc.le h1.le habc
  have h12 : Q1 ∩ Q2 = {b} := by
    ext x
    simp only [Q1, Q2, capSet, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hxA, h1⟩, ⟨_, h2⟩⟩
      exact cap_inter_eq_singleton haD hbD hcD (hle x hxA) habc h1 h2
    · rintro rfl
      exact ⟨⟨hbA, by rw [orient_self2]⟩, ⟨hbA, by rw [orient_self1]⟩⟩
  have h23 : Q2 ∩ Q3 = {c} := by
    ext x
    simp only [Q2, Q3, capSet, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hxA, h1⟩, ⟨_, h2⟩⟩
      exact cap_inter_eq_singleton hbD hcD haD (hle x hxA) (by rw [← orient_cyclic]; exact habc)
        h1 h2
    · rintro rfl
      exact ⟨⟨hcA, by rw [orient_self2]⟩, ⟨hcA, by rw [orient_self1]⟩⟩
  have h31 : Q3 ∩ Q1 = {a} := by
    ext x
    simp only [Q3, Q1, capSet, mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hxA, h1⟩, ⟨_, h2⟩⟩
      exact cap_inter_eq_singleton hcD haD hbD (hle x hxA) (by rw [orient_cab]; exact habc) h1 h2
    · rintro rfl
      exact ⟨⟨haA, by rw [orient_self2]⟩, ⟨haA, by rw [orient_self1]⟩⟩
  have hsum_card : Q1.card + Q2.card + Q3.card = A.card + 3 := by
    have hc1 := Finset.card_union_add_card_inter Q1 Q2
    have hc2 := Finset.card_union_add_card_inter (Q1 ∪ Q2) Q3
    have hint123 : (Q1 ∪ Q2) ∩ Q3 = {a, c} := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm Q1 Q3, h31, h23]
      ext x; simp
    rw [h12, card_singleton] at hc1
    rw [hcover, hint123, card_pair hca.symm] at hc2
    omega
  let G1 := goodPairsIn A Q1
  let G2 := goodPairsIn A Q2
  let G3 := goodPairsIn A Q3
  have hdisj_of_sing : ∀ (U V : Finset Plane) (p : Plane), U ∩ V = {p} →
      Disjoint (goodPairsIn A U) (goodPairsIn A V) := by
    intro U V p huv
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [goodPairsIn, mem_filter, mem_powersetCard] at he1 he2
    have hsub : e ⊆ {p} := by
      rw [← huv]
      exact Finset.subset_inter he1.1.1 he2.1.1
    have hle1 : e.card ≤ 1 := by simpa using card_le_card hsub
    omega
  have hd12 : Disjoint G1 G2 := hdisj_of_sing Q1 Q2 b h12
  have hd23 : Disjoint G2 G3 := hdisj_of_sing Q2 Q3 c h23
  have hd13 : Disjoint G1 G3 := hdisj_of_sing Q1 Q3 a (by rw [Finset.inter_comm]; exact h31)
  have hsubA : G1 ∪ G2 ∪ G3 ⊆ goodPairsIn A A := by
    intro e he
    simp only [G1, G2, G3, goodPairsIn, mem_union, mem_filter, mem_powersetCard] at he ⊢
    rcases he with (⟨⟨hs, hc⟩, ha⟩ | ⟨⟨hs, hc⟩, ha⟩) | ⟨⟨hs, hc⟩, ha⟩
    · exact ⟨⟨Subset.trans hs (filter_subset _ A), hc⟩, ha⟩
    · exact ⟨⟨Subset.trans hs (filter_subset _ A), hc⟩, ha⟩
    · exact ⟨⟨Subset.trans hs (filter_subset _ A), hc⟩, ha⟩
  have hG_sum : G1.card + G2.card + G3.card ≤ (goodPairsIn A A).card := by
    have h1 : (G1 ∪ G2).card = G1.card + G2.card := card_union_of_disjoint hd12
    have h2 : (G1 ∪ G2 ∪ G3).card = (G1 ∪ G2).card + G3.card :=
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)
    linarith [card_le_card hsubA]
  have hb1 := cap_good_pairs_bound hA hD haA hbA hab hle hOmem haD hbD hOab.le
  have hb2 := cap_good_pairs_bound hA hD hbA hcA hbc hle hOmem hbD hcD hObc.le
  have hb3 := cap_good_pairs_bound hA hD hcA haA hca hle hOmem hcD haD hOca.le
  zify at hsum_card hG_sum hb1 hb2 hb3 ⊢
  nlinarith [sq_nonneg ((Q1.card : ℤ) - Q2.card), sq_nonneg ((Q2.card : ℤ) - Q3.card),
    sq_nonneg ((Q3.card : ℤ) - Q1.card)]

lemma two_cap_good_pairs {A : Finset Plane} (h5 : 5 ≤ A.card) (hA : ConvexPosition A)
    {O a b : Plane} {D : ℝ} (hD : 0 < D)
    (hle : ∀ p ∈ A, normSq (p - O) ≤ D)
    (hOmem : O ∈ convexHull ℝ ((A.filter (fun p => normSq (p - O) = D) : Finset Plane) : Set Plane))
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≠ b)
    (haD : normSq (a - O) = D) (hbD : normSq (b - O) = D)
    (hOab : orient a b O = 0) (hOba : orient b a O = 0) :
    A.card ^ 2 + 6 * A.card ≤ 12 * (goodPairsIn A A).card := by
  let Q1 := capSet A a b
  let Q2 := capSet A b a
  have hcover : Q1 ∪ Q2 = A := by
    ext x
    simp only [Q1, Q2, capSet, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_or_gt (orient a b x) 0 with hle0 | hgt0
      · exact Or.inl ⟨hx, hle0⟩
      · exact Or.inr ⟨hx, by rw [orient_swap12]; linarith⟩
  have hinter : Q1 ∩ Q2 = {a, b} := by
    ext x
    simp only [Q1, Q2, capSet, mem_inter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hxA, h1⟩, ⟨_, h2⟩⟩
      rw [orient_swap12] at h2
      have h0 : orient a b x = 0 := by linarith
      by_contra hnot
      push Not at hnot
      exact not_collinear_of_convexPosition hA haA hbA hxA hab hnot.2.symm hnot.1 h0
    · rintro (rfl | rfl)
      · exact ⟨⟨haA, by rw [orient_self1]⟩, ⟨haA, by rw [orient_self2]⟩⟩
      · exact ⟨⟨hbA, by rw [orient_self2]⟩, ⟨hbA, by rw [orient_self1]⟩⟩
  have hsum_card : Q1.card + Q2.card = A.card + 2 := by
    have hc := Finset.card_union_add_card_inter Q1 Q2
    rw [hcover, hinter, card_pair hab] at hc
    omega
  let G1 := goodPairsIn A Q1
  let G2 := goodPairsIn A Q2
  have hG_inter : (G1 ∩ G2).card ≤ 1 := by
    have hsub : G1 ∩ G2 ⊆ {{a, b}} := by
      intro e he
      simp only [G1, G2, goodPairsIn, mem_inter, mem_filter, mem_powersetCard, mem_singleton]
        at he ⊢
      have hes : e ⊆ {a, b} := by
        rw [← hinter]
        exact Finset.subset_inter he.1.1.1 he.2.1.1
      exact Finset.eq_of_subset_of_card_le hes (by rw [card_pair hab, he.1.1.2])
    simpa using card_le_card hsub
  have hsubA : G1 ∪ G2 ⊆ goodPairsIn A A := by
    intro e he
    simp only [G1, G2, goodPairsIn, mem_union, mem_filter, mem_powersetCard] at he ⊢
    rcases he with ⟨⟨hs, hc⟩, ha⟩ | ⟨⟨hs, hc⟩, ha⟩
    · exact ⟨⟨Subset.trans hs (filter_subset _ A), hc⟩, ha⟩
    · exact ⟨⟨Subset.trans hs (filter_subset _ A), hc⟩, ha⟩
  have hG_sum : G1.card + G2.card ≤ (goodPairsIn A A).card + 1 := by
    have hc := Finset.card_union_add_card_inter G1 G2
    have hleA := card_le_card hsubA
    omega
  have hb1 := cap_good_pairs_bound hA hD haA hbA hab hle hOmem haD hbD (le_of_eq hOab.symm)
  have hb2 := cap_good_pairs_bound hA hD hbA haA hab.symm hle hOmem hbD haD (le_of_eq hOba.symm)
  zify at h5 hsum_card hG_sum hb1 hb2 ⊢
  nlinarith [sq_nonneg ((Q1.card : ℤ) - Q2.card)]

lemma good_pairs_lower_bound {A : Finset Plane} (h5 : 5 ≤ A.card) (hA : ConvexPosition A) :
    A.card ^ 2 + 6 * A.card ≤ 12 * (goodPairsIn A A).card := by
  obtain ⟨O, D, hD, hle, hOmem, hcases⟩ := sec_dichotomy (by omega) hA
  rcases hcases with ⟨a, haA, b, hbA, hab, haD, hbD, hOab, hOba⟩ |
    ⟨a, haA, b, hbA, c, hcA, hab, hbc, hca, haD, hbD, hcD, habc, hOab, hObc, hOca⟩
  · exact two_cap_good_pairs h5 hA hD hle hOmem haA hbA hab haD hbD hOab hOba
  · exact three_cap_good_pairs hA hD hle hOmem haA hbA hcA hab hbc hca haD hbD hcD
      habc hOab hObc hOca

noncomputable def isoscelesCount (A : Finset Plane) : ℕ :=
  ∑ e ∈ A.powersetCard 2, (apexes A e).card

lemma isoscelesCount_upper {A : Finset Plane} (hA : ConvexPosition A) :
    isoscelesCount A + (goodPairsIn A A).card ≤ A.card * (A.card - 1) := by
  have hcard_good :
      (goodPairsIn A A).card =
        ∑ e ∈ A.powersetCard 2, if (apexes A e).card ≤ 1 then 1 else 0 := by
    simp only [goodPairsIn, Finset.card_filter]
  have hsum_le :
      isoscelesCount A + (goodPairsIn A A).card ≤ ∑ _e ∈ A.powersetCard 2, 2 := by
    rw [isoscelesCount, hcard_good, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    rw [mem_powersetCard] at he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he.2
    have hle2 : (apexes A ({u, v} : Finset Plane)).card ≤ 2 := by
      rw [apexes_pair_eq huv]
      exact bisector_card_le_two hA (he.1 (by simp)) (he.1 (by simp)) huv
    split_ifs <;> omega
  have h2 : ∑ _e ∈ A.powersetCard 2, 2 = 2 * A.card.choose 2 := by
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  have hchoose : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
  omega

lemma isoscelesCount_eq_sum_points (A : Finset Plane) :
    isoscelesCount A =
      ∑ p ∈ A, ((A.powersetCard 2).filter (fun e => isApex p e)).card := by
  unfold isoscelesCount apexes
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

lemma two_mul_le_choose_two_add_three (m : ℕ) : 2 * m ≤ m.choose 2 + 3 := by
  have hchoose : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  by_cases hm : m = 0
  · subst hm; simp
  · zify [show 1 ≤ m by omega] at hchoose ⊢
    nlinarith [sq_nonneg ((m : ℤ) - 2)]

lemma point_isosceles_lower (A : Finset Plane) {p : Plane} (hp : p ∈ A) :
    2 * (A.card - 1) ≤
      ((A.powersetCard 2).filter (fun e => isApex p e)).card + 3 * (distancesFrom A p).card := by
  let Fr : ℝ → Finset Plane := fun r => (A.erase p).filter (fun b => dist p b = r)
  have hpart : ∑ r ∈ distancesFrom A p, (Fr r).card = (A.erase p).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun b hb => mem_image.mpr ⟨b, hb, rfl⟩)
  have hdisj : Set.PairwiseDisjoint (distancesFrom A p : Set ℝ)
      (fun r => (Fr r).powersetCard 2) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rw [mem_powersetCard] at he1 he2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have h1 := (mem_filter.mp (he1.1 hu)).2
    have h2 := (mem_filter.mp (he2.1 hu)).2
    exact hne (h1.symm.trans h2)
  have hsub : (distancesFrom A p).biUnion (fun r => (Fr r).powersetCard 2) ⊆
      (A.powersetCard 2).filter (fun e => isApex p e) := by
    intro e he
    obtain ⟨r, _, her⟩ := mem_biUnion.mp he
    rw [mem_powersetCard] at her
    rw [mem_filter, mem_powersetCard]
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp her.2
    have huF : u ∈ Fr r := her.1 (by simp)
    have hvF : v ∈ Fr r := her.1 (by simp)
    refine ⟨⟨?_, card_pair huv⟩, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_erase.mp (mem_filter.mp huF).1).2
      · exact (mem_erase.mp (mem_filter.mp hvF).1).2
    · rw [isApex_pair_iff huv]
      exact (mem_filter.mp huF).2.trans (mem_filter.mp hvF).2.symm
  have hcard_bi :
      ∑ r ∈ distancesFrom A p, (Fr r).card.choose 2 ≤
        ((A.powersetCard 2).filter (fun e => isApex p e)).card := by
    have h1 := card_le_card hsub
    rw [Finset.card_biUnion hdisj] at h1
    simpa [Finset.card_powersetCard] using h1
  have hsum_ineq :
      ∑ r ∈ distancesFrom A p, 2 * (Fr r).card ≤
        ∑ r ∈ distancesFrom A p, ((Fr r).card.choose 2 + 3) :=
    Finset.sum_le_sum fun r _ => two_mul_le_choose_two_add_three (Fr r).card
  rw [← Finset.mul_sum, hpart, card_erase_of_mem hp, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_comm (distancesFrom A p).card 3] at hsum_ineq
  omega

lemma large_cases {A : Finset Plane} (h5 : 5 ≤ A.card) (hA : ConvexPosition A) :
    ∃ a ∈ A, 13 * A.card ≤ 36 * (distancesFrom A a).card + 6 := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun p => (distancesFrom A p).card) hAne
  refine ⟨a, haA, ?_⟩
  let k := (distancesFrom A a).card
  have hlow : 2 * A.card * (A.card - 1) ≤ isoscelesCount A + 3 * A.card * k := by
    have hsum := Finset.sum_le_sum fun p hp => point_isosceles_lower A hp
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← isoscelesCount_eq_sum_points,
      ← Finset.mul_sum] at hsum
    have hk_le : ∑ p ∈ A, (distancesFrom A p).card ≤ A.card * k := by
      calc ∑ p ∈ A, (distancesFrom A p).card
          ≤ ∑ _p ∈ A, k := Finset.sum_le_sum fun p hp => hmax p hp
        _ = A.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : A.card * (2 * (A.card - 1)) = 2 * A.card * (A.card - 1) := by ring
    have h3k : 3 * (A.card * k) = 3 * A.card * k := by ring
    omega
  have hup := isoscelesCount_upper hA
  have hgood := good_pairs_lower_bound h5 hA
  zify [show 1 ≤ A.card by omega] at h5 hlow hup hgood ⊢
  nlinarith

end ErdosConvexPolygonVertexDistancesLower

theorem BR.solution : Boundless.Problems.Curated.ErdosConvexPolygonVertexDistances.Lower := by
  intro A h2 hA
  by_cases h4 : A.card ≤ 4
  · exact ErdosConvexPolygonVertexDistancesLower.small_cases h2 h4
  · exact ErdosConvexPolygonVertexDistancesLower.large_cases (by omega) hA
