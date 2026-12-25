import Boundless.Problems.Curated.ErdosRareDistances
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Boundless.Problems.Curated.ErdosRareDistances

private theorem dist_sq_coord (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem no_K23 {u v a b c : Plane} {D : ℝ}
    (huv : u ≠ v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hau : dist a u ^ 2 = D) (hav : dist a v ^ 2 = D)
    (hbu : dist b u ^ 2 = D) (hbv : dist b v ^ 2 = D)
    (hcu : dist c u ^ 2 = D) (hcv : dist c v ^ 2 = D) : False := by
  have huv_pos : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [← dist_sq_coord]
    exact sq_pos_of_pos (dist_pos.mpr huv)
  rw [dist_sq_coord] at hau hav hbu hbv hcu hcv
  set dx := u 0 - v 0
  set dy := u 1 - v 1
  have hperp_b : dx * (b 0 - a 0) + dy * (b 1 - a 1) = 0 := by
    have : (b 0 - u 0) ^ 2 + (b 1 - u 1) ^ 2 - ((b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2) -
        ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2 - ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2)) = 0 := by
      linarith
    have hid : (b 0 - u 0) ^ 2 + (b 1 - u 1) ^ 2 - ((b 0 - v 0) ^ 2 + (b 1 - v 1) ^ 2) -
        ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2 - ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2)) =
        -2 * (dx * (b 0 - a 0) + dy * (b 1 - a 1)) := by
      dsimp only [dx, dy]; ring
    linarith
  have hperp_c : dx * (c 0 - a 0) + dy * (c 1 - a 1) = 0 := by
    have : (c 0 - u 0) ^ 2 + (c 1 - u 1) ^ 2 - ((c 0 - v 0) ^ 2 + (c 1 - v 1) ^ 2) -
        ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2 - ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2)) = 0 := by
      linarith
    have hid : (c 0 - u 0) ^ 2 + (c 1 - u 1) ^ 2 - ((c 0 - v 0) ^ 2 + (c 1 - v 1) ^ 2) -
        ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2 - ((a 0 - v 0) ^ 2 + (a 1 - v 1) ^ 2)) =
        -2 * (dx * (c 0 - a 0) + dy * (c 1 - a 1)) := by
      dsimp only [dx, dy]; ring
    linarith
  by_cases hdx : dx = 0
  · have hdy : dy ≠ 0 := by
      intro h; rw [hdx, h] at huv_pos; norm_num at huv_pos
    rw [hdx, zero_mul, zero_add] at hperp_b hperp_c
    have hb1 : b 1 = a 1 := by
      have := (mul_eq_zero.mp hperp_b).resolve_left hdy; linarith
    have hc1 : c 1 = a 1 := by
      have := (mul_eq_zero.mp hperp_c).resolve_left hdy; linarith
    have hb0_ne : b 0 ≠ a 0 := fun h => hab (plane_ext h.symm hb1.symm)
    have hc0_ne : c 0 ≠ a 0 := fun h => hac (plane_ext h.symm hc1.symm)
    have hsq_b : (b 0 - a 0) * (b 0 + a 0 - 2 * u 0) = 0 := by
      have : (b 0 - u 0) ^ 2 - (a 0 - u 0) ^ 2 = 0 := by rw [hb1] at hbu; linarith
      linarith
    have hsq_c : (c 0 - a 0) * (c 0 + a 0 - 2 * u 0) = 0 := by
      have : (c 0 - u 0) ^ 2 - (a 0 - u 0) ^ 2 = 0 := by rw [hc1] at hcu; linarith
      linarith
    have hba : b 0 + a 0 - 2 * u 0 = 0 :=
      (mul_eq_zero.mp hsq_b).resolve_left (sub_ne_zero.mpr hb0_ne)
    have hca : c 0 + a 0 - 2 * u 0 = 0 :=
      (mul_eq_zero.mp hsq_c).resolve_left (sub_ne_zero.mpr hc0_ne)
    exact hbc (plane_ext (by linarith) (by linarith))
  · have hb_x : dx * b 0 = dx * a 0 - dy * (b 1 - a 1) := by linarith
    have hc_x : dx * c 0 = dx * a 0 - dy * (c 1 - a 1) := by linarith
    have hb1_ne : b 1 ≠ a 1 := by
      intro h
      rw [h, sub_self, mul_zero, sub_zero] at hb_x
      have hb0 : b 0 = a 0 := mul_left_cancel₀ hdx hb_x
      exact hab (plane_ext hb0.symm h.symm)
    have hc1_ne : c 1 ≠ a 1 := by
      intro h
      rw [h, sub_self, mul_zero, sub_zero] at hc_x
      have hc0 : c 0 = a 0 := mul_left_cancel₀ hdx hc_x
      exact hac (plane_ext hc0.symm h.symm)
    have hbc1_ne : b 1 ≠ c 1 := by
      intro h
      have h0 : dx * b 0 = dx * c 0 := by rw [hb_x, hc_x, h]
      exact hbc (plane_ext (mul_left_cancel₀ hdx h0) h)
    have hqb : (b 1 - a 1) * ((dx ^ 2 + dy ^ 2) * b 1 + (dx ^ 2 - dy ^ 2) * a 1 -
        2 * dx ^ 2 * u 1 + 2 * dx * dy * (u 0 - a 0)) = 0 := by
      have hdiff : dx ^ 2 * ((b 0 - u 0) ^ 2 + (b 1 - u 1) ^ 2 -
          ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2)) = 0 := by
        rw [hbu, hau, sub_self, mul_zero]
      have hid : dx ^ 2 * ((b 0 - u 0) ^ 2 + (b 1 - u 1) ^ 2 -
          ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2)) =
          (dx * b 0 - dx * u 0) ^ 2 - (dx * a 0 - dx * u 0) ^ 2 +
          dx ^ 2 * ((b 1 - u 1) ^ 2 - (a 1 - u 1) ^ 2) := by ring
      rw [hid, hb_x] at hdiff
      linarith
    have hqc : (c 1 - a 1) * ((dx ^ 2 + dy ^ 2) * c 1 + (dx ^ 2 - dy ^ 2) * a 1 -
        2 * dx ^ 2 * u 1 + 2 * dx * dy * (u 0 - a 0)) = 0 := by
      have hdiff : dx ^ 2 * ((c 0 - u 0) ^ 2 + (c 1 - u 1) ^ 2 -
          ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2)) = 0 := by
        rw [hcu, hau, sub_self, mul_zero]
      have hid : dx ^ 2 * ((c 0 - u 0) ^ 2 + (c 1 - u 1) ^ 2 -
          ((a 0 - u 0) ^ 2 + (a 1 - u 1) ^ 2)) =
          (dx * c 0 - dx * u 0) ^ 2 - (dx * a 0 - dx * u 0) ^ 2 +
          dx ^ 2 * ((c 1 - u 1) ^ 2 - (a 1 - u 1) ^ 2) := by ring
      rw [hid, hc_x] at hdiff
      linarith
    have hlin_b := (mul_eq_zero.mp hqb).resolve_left (sub_ne_zero.mpr hb1_ne)
    have hlin_c := (mul_eq_zero.mp hqc).resolve_left (sub_ne_zero.mpr hc1_ne)
    have hsub : (dx ^ 2 + dy ^ 2) * (b 1 - c 1) = 0 := by linarith
    have := (mul_eq_zero.mp hsub).resolve_left (ne_of_gt huv_pos)
    exact hbc1_ne (sub_eq_zero.mp this)

private def gramDet (e01 e02 e03 e12 e13 e23 : ℝ) : ℝ :=
  let m11 := 2 * e01
  let m22 := 2 * e02
  let m33 := 2 * e03
  let m12 := e01 + e02 - e12
  let m13 := e01 + e03 - e13
  let m23 := e02 + e03 - e23
  m11 * (m22 * m33 - m23 * m23) -
    m12 * (m12 * m33 - m23 * m13) +
    m13 * (m12 * m23 - m22 * m13)

private theorem gramDet_zero (p0 p1 p2 p3 : Plane) :
    gramDet (dist p0 p1 ^ 2) (dist p0 p2 ^ 2) (dist p0 p3 ^ 2)
      (dist p1 p2 ^ 2) (dist p1 p3 ^ 2) (dist p2 p3 ^ 2) = 0 := by
  unfold gramDet
  simp only [dist_sq_coord]
  ring

private theorem gramDet_scale (c e01 e02 e03 e12 e13 e23 : ℝ) :
    gramDet (c * e01) (c * e02) (c * e03) (c * e12) (c * e13) (c * e23) =
      c ^ 3 * gramDet e01 e02 e03 e12 e13 e23 := by
  unfold gramDet
  ring

private abbrev P3 := ℤ × ℤ × ℤ × ℤ

private def p3Add (a b : P3) : P3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def p3Sub (a b : P3) : P3 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

private def p3Mul (a b : P3) : P3 :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

private def evalP3 (p : P3) (r : ℝ) : ℝ :=
  (p.1 : ℝ) + (p.2.1 : ℝ) * r + (p.2.2.1 : ℝ) * r ^ 2 + (p.2.2.2 : ℝ) * r ^ 3

private def ePoly (b : Bool) : P3 := if b then (1, 0, 0, 0) else (0, 1, 0, 0)

private def gramPolyB (b01 b02 b03 b12 b13 b23 : Bool) : P3 :=
  let e01 := ePoly b01
  let e02 := ePoly b02
  let e03 := ePoly b03
  let e12 := ePoly b12
  let e13 := ePoly b13
  let e23 := ePoly b23
  let m11 := p3Add e01 e01
  let m22 := p3Add e02 e02
  let m33 := p3Add e03 e03
  let m12 := p3Sub (p3Add e01 e02) e12
  let m13 := p3Sub (p3Add e01 e03) e13
  let m23 := p3Sub (p3Add e02 e03) e23
  let t1 := p3Mul m11 (p3Sub (p3Mul m22 m33) (p3Mul m23 m23))
  let t2 := p3Mul m12 (p3Sub (p3Mul m12 m33) (p3Mul m23 m13))
  let t3 := p3Mul m13 (p3Sub (p3Mul m12 m23) (p3Mul m22 m13))
  p3Add (p3Sub t1 t2) t3

private def gramPoly6 (m : Nat) : P3 :=
  gramPolyB (m.testBit 0) (m.testBit 1) (m.testBit 2)
    (m.testBit 3) (m.testBit 4) (m.testBit 5)

private theorem evalP3_add (a b : P3) (r : ℝ) :
    evalP3 (p3Add a b) r = evalP3 a r + evalP3 b r := by
  unfold evalP3 p3Add; push_cast; ring

private theorem evalP3_sub (a b : P3) (r : ℝ) :
    evalP3 (p3Sub a b) r = evalP3 a r - evalP3 b r := by
  unfold evalP3 p3Sub; push_cast; ring

private theorem evalP3_mul_lin_lin (a b : P3) (r : ℝ)
    (ha2 : a.2.2.1 = 0) (ha3 : a.2.2.2 = 0) (hb2 : b.2.2.1 = 0) (hb3 : b.2.2.2 = 0) :
    evalP3 (p3Mul a b) r = evalP3 a r * evalP3 b r := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  dsimp only at ha2 ha3 hb2 hb3
  subst ha2 ha3 hb2 hb3
  unfold evalP3 p3Mul; push_cast; ring

private theorem evalP3_mul_lin_quad (a b : P3) (r : ℝ)
    (ha2 : a.2.2.1 = 0) (ha3 : a.2.2.2 = 0) (hb3 : b.2.2.2 = 0) :
    evalP3 (p3Mul a b) r = evalP3 a r * evalP3 b r := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  dsimp only at ha2 ha3 hb3
  subst ha2 ha3 hb3
  unfold evalP3 p3Mul; push_cast; ring

private theorem evalP3_ePoly (b : Bool) (r : ℝ) :
    evalP3 (ePoly b) r = if b then 1 else r := by
  cases b <;> simp [ePoly, evalP3]

private theorem evalP3_gramPolyB (b01 b02 b03 b12 b13 b23 : Bool) (r : ℝ) :
    evalP3 (gramPolyB b01 b02 b03 b12 b13 b23) r =
      gramDet (if b01 then 1 else r) (if b02 then 1 else r) (if b03 then 1 else r)
        (if b12 then 1 else r) (if b13 then 1 else r) (if b23 then 1 else r) := by
  unfold gramPolyB gramDet
  have hlin : ∀ b : Bool, (ePoly b).2.2.1 = 0 ∧ (ePoly b).2.2.2 = 0 := by
    intro b; cases b <;> simp [ePoly]
  have hadd_lin : ∀ a b : P3, a.2.2.1 = 0 → a.2.2.2 = 0 → b.2.2.1 = 0 → b.2.2.2 = 0 →
      (p3Add a b).2.2.1 = 0 ∧ (p3Add a b).2.2.2 = 0 := by
    intro a b h1 h2 h3 h4; simp [p3Add, h1, h2, h3, h4]
  have hsub_lin : ∀ a b : P3, a.2.2.1 = 0 → a.2.2.2 = 0 → b.2.2.1 = 0 → b.2.2.2 = 0 →
      (p3Sub a b).2.2.1 = 0 ∧ (p3Sub a b).2.2.2 = 0 := by
    intro a b h1 h2 h3 h4; simp [p3Sub, h1, h2, h3, h4]
  have hmul_quad : ∀ a b : P3, a.2.2.1 = 0 → a.2.2.2 = 0 → b.2.2.1 = 0 → b.2.2.2 = 0 →
      (p3Mul a b).2.2.2 = 0 := by
    intro a b h1 h2 h3 h4; simp [p3Mul, h1, h2, h3, h4]
  have hsub_quad : ∀ a b : P3, a.2.2.2 = 0 → b.2.2.2 = 0 → (p3Sub a b).2.2.2 = 0 := by
    intro a b h1 h2; simp [p3Sub, h1, h2]
  set e01 := ePoly b01
  set e02 := ePoly b02
  set e03 := ePoly b03
  set e12 := ePoly b12
  set e13 := ePoly b13
  set e23 := ePoly b23
  have hm11 := hadd_lin e01 e01 (hlin b01).1 (hlin b01).2 (hlin b01).1 (hlin b01).2
  have hm22 := hadd_lin e02 e02 (hlin b02).1 (hlin b02).2 (hlin b02).1 (hlin b02).2
  have hm33 := hadd_lin e03 e03 (hlin b03).1 (hlin b03).2 (hlin b03).1 (hlin b03).2
  have ha12 := hadd_lin e01 e02 (hlin b01).1 (hlin b01).2 (hlin b02).1 (hlin b02).2
  have ha13 := hadd_lin e01 e03 (hlin b01).1 (hlin b01).2 (hlin b03).1 (hlin b03).2
  have ha23 := hadd_lin e02 e03 (hlin b02).1 (hlin b02).2 (hlin b03).1 (hlin b03).2
  have hm12 := hsub_lin _ e12 ha12.1 ha12.2 (hlin b12).1 (hlin b12).2
  have hm13 := hsub_lin _ e13 ha13.1 ha13.2 (hlin b13).1 (hlin b13).2
  have hm23 := hsub_lin _ e23 ha23.1 ha23.2 (hlin b23).1 (hlin b23).2
  rw [evalP3_add, evalP3_sub]
  rw [evalP3_mul_lin_quad _ _ r hm11.1 hm11.2
        (hsub_quad _ _ (hmul_quad _ _ hm22.1 hm22.2 hm33.1 hm33.2)
          (hmul_quad _ _ hm23.1 hm23.2 hm23.1 hm23.2))]
  rw [evalP3_mul_lin_quad _ _ r hm12.1 hm12.2
        (hsub_quad _ _ (hmul_quad _ _ hm12.1 hm12.2 hm33.1 hm33.2)
          (hmul_quad _ _ hm23.1 hm23.2 hm13.1 hm13.2))]
  rw [evalP3_mul_lin_quad _ _ r hm13.1 hm13.2
        (hsub_quad _ _ (hmul_quad _ _ hm12.1 hm12.2 hm23.1 hm23.2)
          (hmul_quad _ _ hm22.1 hm22.2 hm13.1 hm13.2))]
  rw [evalP3_sub (p3Mul _ _), evalP3_sub (p3Mul _ _), evalP3_sub (p3Mul _ _)]
  rw [evalP3_mul_lin_lin _ _ r hm22.1 hm22.2 hm33.1 hm33.2]
  rw [evalP3_mul_lin_lin _ _ r hm23.1 hm23.2 hm23.1 hm23.2]
  rw [evalP3_mul_lin_lin _ _ r hm12.1 hm12.2 hm33.1 hm33.2]
  rw [evalP3_mul_lin_lin _ _ r hm23.1 hm23.2 hm13.1 hm13.2]
  rw [evalP3_mul_lin_lin _ _ r hm12.1 hm12.2 hm23.1 hm23.2]
  rw [evalP3_mul_lin_lin _ _ r hm22.1 hm22.2 hm13.1 hm13.2]
  simp only [evalP3_add, evalP3_sub, e01, e02, e03, e12, e13, e23, evalP3_ePoly]
  ring

private def clsOfPoly (p : P3) : Nat :=
  if p == (-2, 6, 0, 0) || p == (0, -2, 6, 0) then 1
  else if p == (0, 6, -2, 0) || p == (0, 0, 6, -2) then 2
  else if p == (-4, 8, 0, 0) then 3
  else if p == (0, 0, 8, -4) then 4
  else if p == (-2, 8, -2, 0) || p == (0, -2, 8, -2) then 5
  else if p == (-2, 4, 4, -2) then 6
  else 0

private def isKnownPoly (p : P3) : Bool :=
  p == (4, 0, 0, 0) || p == (0, 0, 0, 4) ||
  p == (-2, 6, 0, 0) || p == (0, -2, 6, 0) ||
  p == (0, 6, -2, 0) || p == (0, 0, 6, -2) ||
  p == (-4, 8, 0, 0) || p == (0, 0, 8, -4) ||
  p == (-2, 8, -2, 0) || p == (0, -2, 8, -2) ||
  p == (-2, 4, 4, -2)

private def cls4 (m : Nat) : Nat := clsOfPoly (gramPoly6 m)

private def rootCond (c : Nat) (r : ℝ) : Prop :=
  match c with
  | 1 => 3 * r - 1 = 0
  | 2 => r - 3 = 0
  | 3 => 2 * r - 1 = 0
  | 4 => r - 2 = 0
  | 5 => r ^ 2 - 4 * r + 1 = 0
  | 6 => r ^ 2 - 3 * r + 1 = 0
  | _ => False

private theorem rootCond_inj {c1 c2 : Nat} {r : ℝ}
    (h1 : rootCond c1 r) (h2 : rootCond c2 r) : c1 = c2 := by
  match c1, c2 with
  | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
  | 0, _ | _, 0 | _ + 7, _ | _, _ + 7 => exact False.elim (by first | exact h1 | exact h2)
  | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
  | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
  | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
  | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 =>
    simp only [rootCond] at h1 h2
    nlinarith

private theorem root_of_knownPoly {p : P3} {r : ℝ}
    (hk : isKnownPoly p = true) (hr : 0 < r) (h0 : evalP3 p r = 0) :
    rootCond (clsOfPoly p) r := by
  unfold isKnownPoly at hk
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with ((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · simp only [evalP3, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at h0
    linarith
  · simp only [evalP3, Int.cast_ofNat, Int.cast_zero, zero_mul, zero_add] at h0
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    linarith
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢; linarith
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : 2 * r * (3 * r - 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : -2 * r * (r - 3) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : -2 * r ^ 2 * (r - 3) = 0 := by linarith
    have hr2 : -2 * r ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left hr2
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢; linarith
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : -4 * r ^ 2 * (r - 2) = 0 := by linarith
    have hr2 : -4 * r ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left hr2
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢; linarith
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : -2 * r * (r ^ 2 - 4 * r + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  · simp only [clsOfPoly, rootCond, evalP3] at h0 ⊢
    norm_num at h0 ⊢
    have : -2 * (r + 1) * (r ^ 2 - 3 * r + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)

private def allCount (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, d + 1 => f lo && allCount f (lo + 1) d

private theorem allCount_true {f : Nat → Bool} :
    ∀ {lo d}, allCount f lo d = true → ∀ n, lo ≤ n → n < lo + d → f n = true
  | _, 0, _, _, _, _ => by omega
  | lo, d + 1, h, n, hlo, hhi => by
    simp only [allCount, Bool.and_eq_true] at h
    by_cases hEq : n = lo
    · subst hEq; exact h.1
    · exact allCount_true h.2 n (by omega) (by omega)

private theorem all64_known :
    allCount (fun m => isKnownPoly (gramPoly6 m)) 0 64 = true := by decide

private def cls4Fast (m : Nat) : Nat :=
  if m < 32 then
    if m < 16 then
      if m < 8 then
        if m < 4 then
          if m < 2 then
            if m = 0 then 0 else 1
          else
            if m = 2 then 1 else 5
        else
          if m < 6 then
            if m = 4 then 1 else 5
          else
            if m = 6 then 5 else 2
      else
        if m < 12 then
          if m < 10 then
            if m = 8 then 1 else 5
          else
            if m = 10 then 5 else 1
        else
          if m < 14 then
            if m = 12 then 3 else 6
          else
            if m = 14 then 6 else 5
    else
      if m < 24 then
        if m < 20 then
          if m < 18 then
            if m = 16 then 1 else 5
          else
            if m = 18 then 3 else 6
        else
          if m < 22 then
            if m = 20 then 5 else 1
          else
            if m = 22 then 6 else 5
      else
        if m < 28 then
          if m < 26 then
            if m = 24 then 5 else 2
          else
            if m = 26 then 6 else 5
        else
          if m < 30 then
            if m = 28 then 6 else 5
          else
            if m = 30 then 4 else 2
  else
    if m < 48 then
      if m < 40 then
        if m < 36 then
          if m < 34 then
            if m = 32 then 1 else 3
          else
            if m = 34 then 5 else 6
        else
          if m < 38 then
            if m = 36 then 5 else 6
          else
            if m = 38 then 1 else 5
      else
        if m < 44 then
          if m < 42 then
            if m = 40 then 5 else 6
          else
            if m = 42 then 2 else 5
        else
          if m < 46 then
            if m = 44 then 6 else 4
          else
            if m = 46 then 5 else 2
    else
      if m < 56 then
        if m < 52 then
          if m < 50 then
            if m = 48 then 5 else 6
          else
            if m = 50 then 6 else 4
        else
          if m < 54 then
            if m = 52 then 2 else 5
          else
            if m = 54 then 5 else 2
      else
        if m < 60 then
          if m < 58 then
            if m = 56 then 1 else 5
          else
            if m = 58 then 5 else 2
        else
          if m < 62 then
            if m = 60 then 5 else 2
          else
            if m = 62 then 2 else 0

private theorem cls4Fast_eq_cls4_all :
    allCount (fun m => cls4Fast m == cls4 m) 0 64 = true := by decide

private theorem cls4Fast_eq_cls4 {m : Nat} (hm : m < 64) : cls4Fast m = cls4 m := by
  have h := allCount_true cls4Fast_eq_cls4_all m (Nat.zero_le _) hm
  exact beq_iff_eq.mp h

private theorem mask6_from_bools (b0 b1 b2 b3 b4 b5 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    m < 64 ∧ m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧
      m.testBit 3 = b3 ∧ m.testBit 4 = b4 ∧ m.testBit 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem no_equidistant_4 {p0 p1 p2 p3 : Plane} {d : ℝ} (hd : 0 < d)
    (h01 : dist p0 p1 = d) (h02 : dist p0 p2 = d) (h03 : dist p0 p3 = d)
    (h12 : dist p1 p2 = d) (h13 : dist p1 p3 = d) (h23 : dist p2 p3 = d) : False := by
  have hz := gramDet_zero p0 p1 p2 p3
  rw [h01, h02, h03, h12, h13, h23] at hz
  have hsc : gramDet (d ^ 2) (d ^ 2) (d ^ 2) (d ^ 2) (d ^ 2) (d ^ 2) =
      (d ^ 2) ^ 3 * gramDet 1 1 1 1 1 1 := by
    have := gramDet_scale (d ^ 2) 1 1 1 1 1 1
    simpa only [mul_one] using this
  rw [hsc] at hz
  have hg : gramDet 1 1 1 1 1 1 = 4 := by unfold gramDet; ring
  rw [hg] at hz
  have hpos : 0 < (d ^ 2) ^ 3 := pow_pos (sq_pos_of_pos hd) 3
  linarith

private theorem four_pt_two_dist_root {p0 p1 p2 p3 : Plane} {d1 d2 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    {b01 b02 b03 b12 b13 b23 : Bool}
    (h01 : dist p0 p1 = if b01 then d1 else d2)
    (h02 : dist p0 p2 = if b02 then d1 else d2)
    (h03 : dist p0 p3 = if b03 then d1 else d2)
    (h12 : dist p1 p2 = if b12 then d1 else d2)
    (h13 : dist p1 p3 = if b13 then d1 else d2)
    (h23 : dist p2 p3 = if b23 then d1 else d2) :
    rootCond (cls4 ((if b01 then 1 else 0) + (if b02 then 2 else 0) +
      (if b03 then 4 else 0) + (if b12 then 8 else 0) +
      (if b13 then 16 else 0) + (if b23 then 32 else 0))) ((d2 / d1) ^ 2) := by
  set r := (d2 / d1) ^ 2
  have hr : 0 < r := sq_pos_of_pos (div_pos hd2 hd1)
  have hsq : ∀ b : Bool, (if b then d1 else d2) ^ 2 = d1 ^ 2 * (if b then 1 else r) := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, r]
      have hd1ne : d1 ≠ 0 := ne_of_gt hd1
      field_simp [hd1ne]
    · simp
  have hz := gramDet_zero p0 p1 p2 p3
  rw [h01, h02, h03, h12, h13, h23, hsq b01, hsq b02, hsq b03, hsq b12, hsq b13, hsq b23,
      gramDet_scale] at hz
  have hpos : (d1 ^ 2) ^ 3 ≠ 0 := ne_of_gt (pow_pos (sq_pos_of_pos hd1) 3)
  have hg0 : gramDet (if b01 then 1 else r) (if b02 then 1 else r) (if b03 then 1 else r)
      (if b12 then 1 else r) (if b13 then 1 else r) (if b23 then 1 else r) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hpos
  have heval : evalP3 (gramPolyB b01 b02 b03 b12 b13 b23) r = 0 := by
    rw [evalP3_gramPolyB]; exact hg0
  have hm := mask6_from_bools b01 b02 b03 b12 b13 b23
  set m := (if b01 then 1 else 0) + (if b02 then 2 else 0) + (if b03 then 4 else 0) +
    (if b12 then 8 else 0) + (if b13 then 16 else 0) + (if b23 then 32 else 0)
  have hgp : gramPoly6 m = gramPolyB b01 b02 b03 b12 b13 b23 := by
    unfold gramPoly6
    rw [hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]
  have hk : isKnownPoly (gramPoly6 m) = true := allCount_true all64_known m (Nat.zero_le _) hm.1
  unfold cls4
  rw [hgp] at hk ⊢
  exact root_of_knownPoly hk hr heval

private def pairIdx5 (i j : Nat) : Nat :=
  if i == 0 then j - 1
  else if i == 1 then j + 2
  else if i == 2 then j + 4
  else 9

private def edgeBit5 (m i j : Nat) : Bool :=
  if i < j then m.testBit (pairIdx5 i j)
  else if j < i then m.testBit (pairIdx5 j i)
  else false

private def subMask4 (m v0 v1 v2 v3 : Nat) : Nat :=
  (if edgeBit5 m v0 v1 then 1 else 0) +
  (if edgeBit5 m v0 v2 then 2 else 0) +
  (if edgeBit5 m v0 v3 then 4 else 0) +
  (if edgeBit5 m v1 v2 then 8 else 0) +
  (if edgeBit5 m v1 v3 then 16 else 0) +
  (if edgeBit5 m v2 v3 then 32 else 0)

private def cnBit (m : Nat) (t : Bool) (u v k : Nat) : Nat :=
  if u != k && v != k && edgeBit5 m k u == t && edgeBit5 m k v == t then 1 else 0

private def cn5 (m : Nat) (t : Bool) (u v : Nat) : Nat :=
  cnBit m t u v 0 + cnBit m t u v 1 + cnBit m t u v 2 + cnBit m t u v 3 + cnBit m t u v 4

private def hasK23Dir (m : Nat) (target : Bool) : Bool :=
  !(allCount (fun u =>
    allCount (fun v => decide (cn5 m target u v < 3)) (u + 1) (4 - u)) 0 5)

private def deg5 (m i : Nat) : Nat :=
  (if i != 0 && edgeBit5 m i 0 then 1 else 0) +
  (if i != 1 && edgeBit5 m i 1 then 1 else 0) +
  (if i != 2 && edgeBit5 m i 2 then 1 else 0) +
  (if i != 3 && edgeBit5 m i 3 then 1 else 0) +
  (if i != 4 && edgeBit5 m i 4 then 1 else 0)

private theorem subMask4_lt64 (m v0 v1 v2 v3 : Nat) : subMask4 m v0 v1 v2 v3 < 64 := by
  unfold subMask4
  have h1 : (if edgeBit5 m v0 v1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if edgeBit5 m v0 v2 then 2 else 0) ≤ 2 := by split_ifs <;> omega
  have h3 : (if edgeBit5 m v0 v3 then 4 else 0) ≤ 4 := by split_ifs <;> omega
  have h4 : (if edgeBit5 m v1 v2 then 8 else 0) ≤ 8 := by split_ifs <;> omega
  have h5 : (if edgeBit5 m v1 v3 then 16 else 0) ≤ 16 := by split_ifs <;> omega
  have h6 : (if edgeBit5 m v2 v3 then 32 else 0) ≤ 32 := by split_ifs <;> omega
  omega

private def valid5 (m : Nat) : Bool :=
  let c0 := cls4Fast (subMask4 m 1 2 3 4)
  let c1 := cls4Fast (subMask4 m 0 2 3 4)
  let c2 := cls4Fast (subMask4 m 0 1 3 4)
  let c3 := cls4Fast (subMask4 m 0 1 2 4)
  let c4 := cls4Fast (subMask4 m 0 1 2 3)
  !hasK23Dir m true && !hasK23Dir m false &&
  decide (c0 ≠ 0) && (c1 == c0) && (c2 == c0) && (c3 == c0) && (c4 == c0)

private def isC5Mask (m : Nat) : Bool :=
  (cls4Fast (subMask4 m 1 2 3 4) == 6) &&
  (deg5 m 0 == 2) && (deg5 m 1 == 2) && (deg5 m 2 == 2) && (deg5 m 3 == 2) && (deg5 m 4 == 2)

private def checkBlock64 (b : Nat) : Bool :=
  allCount (fun k => !valid5 (64 * b + k) || isC5Mask (64 * b + k)) 0 64

private theorem valid5_implies_isC5Mask {m : Nat} (hm : m < 1024) :
    (!valid5 m || isC5Mask m) = true := by
  have h0 : checkBlock64 0 = true := by decide
  have h1 : checkBlock64 1 = true := by decide
  have h2 : checkBlock64 2 = true := by decide
  have h3 : checkBlock64 3 = true := by decide
  have h4 : checkBlock64 4 = true := by decide
  have h5 : checkBlock64 5 = true := by decide
  have h6 : checkBlock64 6 = true := by decide
  have h7 : checkBlock64 7 = true := by decide
  have h8 : checkBlock64 8 = true := by decide
  have h9 : checkBlock64 9 = true := by decide
  have h10 : checkBlock64 10 = true := by decide
  have h11 : checkBlock64 11 = true := by decide
  have h12 : checkBlock64 12 = true := by decide
  have h13 : checkBlock64 13 = true := by decide
  have h14 : checkBlock64 14 = true := by decide
  have h15 : checkBlock64 15 = true := by decide
  have hb : checkBlock64 (m / 64) = true := by
    match hq : m / 64 with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
    | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
    | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
    | _ + 16 => omega
  have hk := allCount_true hb (m % 64) (Nat.zero_le _) (by omega)
  have heq : 64 * (m / 64) + m % 64 = m := Nat.div_add_mod m 64
  rwa [heq] at hk

private theorem edgeBit5_symm (m a b : Nat) (h1 : ¬ (a < b)) (h2 : b < a) :
    edgeBit5 m a b = edgeBit5 m b a := by
  unfold edgeBit5
  simp only [h1, h2, ↓reduceIte]

private theorem exists_mask5 (e : Fin 5 → Fin 5 → Bool) (he_symm : ∀ i j, e i j = e j i) :
    ∃ m : Nat, m < 1024 ∧ ∀ i j : Fin 5, i ≠ j → edgeBit5 m i.val j.val = e i j := by
  let b2n (b : Bool) : Nat := if b then 1 else 0
  let m : Nat :=
    b2n (e 0 1) + 2 * (b2n (e 0 2) + 2 * (b2n (e 0 3) + 2 * (b2n (e 0 4) +
    2 * (b2n (e 1 2) + 2 * (b2n (e 1 3) + 2 * (b2n (e 1 4) + 2 * (b2n (e 2 3) +
    2 * (b2n (e 2 4) + 2 * b2n (e 3 4)))))))))
  have hb2n_le : ∀ b : Bool, b2n b ≤ 1 := by intro b; cases b <;> decide
  have hm_lt : m < 1024 := by
    have h0 := hb2n_le (e 0 1); have h1 := hb2n_le (e 0 2); have h2 := hb2n_le (e 0 3)
    have h3 := hb2n_le (e 0 4); have h4 := hb2n_le (e 1 2); have h5 := hb2n_le (e 1 3)
    have h6 := hb2n_le (e 1 4); have h7 := hb2n_le (e 2 3); have h8 := hb2n_le (e 2 4)
    have h9 := hb2n_le (e 3 4)
    dsimp only [m]; omega
  have hbit0 : ∀ (b : Bool) (x : Nat), (b2n b + 2 * x).testBit 0 = b := by
    intro b x; cases b <;> simp [b2n, Nat.testBit_zero]
  have hbits : ∀ (b : Bool) (x n : Nat), (b2n b + 2 * x).testBit (n + 1) = x.testBit n := by
    intro b x n
    cases b
    · simp [b2n, Nat.testBit_succ]
    · simp [b2n, Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hbit_self : ∀ b : Bool, (b2n b).testBit 0 = b := by
    intro b; cases b <;> decide
  have hm0 : m.testBit 0 = e 0 1 := hbit0 _ _
  have hm1 : m.testBit 1 = e 0 2 := by dsimp only [m]; rw [hbits, hbit0]
  have hm2 : m.testBit 2 = e 0 3 := by dsimp only [m]; rw [hbits, hbits, hbit0]
  have hm3 : m.testBit 3 = e 0 4 := by dsimp only [m]; rw [hbits, hbits, hbits, hbit0]
  have hm4 : m.testBit 4 = e 1 2 := by dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbit0]
  have hm5 : m.testBit 5 = e 1 3 := by dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbits, hbit0]
  have hm6 : m.testBit 6 = e 1 4 := by
    dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbits, hbits, hbit0]
  have hm7 : m.testBit 7 = e 2 3 := by
    dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbit0]
  have hm8 : m.testBit 8 = e 2 4 := by
    dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbit0]
  have hm9 : m.testBit 9 = e 3 4 := by
    dsimp only [m]; rw [hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbits, hbit_self]
  refine ⟨m, hm_lt, ?_⟩
  have hbit_lt : ∀ i j : Fin 5, i.val < j.val → edgeBit5 m i.val j.val = e i j := by
    intro i j hlt
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    dsimp only at hlt ⊢
    match iv, jv with
    | 0, 1 => exact hm0
    | 0, 2 => exact hm1
    | 0, 3 => exact hm2
    | 0, 4 => exact hm3
    | 1, 2 => exact hm4
    | 1, 3 => exact hm5
    | 1, 4 => exact hm6
    | 2, 3 => exact hm7
    | 2, 4 => exact hm8
    | 3, 4 => exact hm9
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, _ | _ + 5, _ | _, _ + 5 => omega
  intro i j hij
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  by_cases hlt : i.val < j.val
  · exact hbit_lt i j hlt
  · have hgt : j.val < i.val := by omega
    rw [edgeBit5_symm m i.val j.val hlt hgt, hbit_lt j i hgt, he_symm]

private theorem five_pt_two_dist_C5 (f : Fin 5 → Plane) (hf : Function.Injective f)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd12 : d1 ≠ d2)
    (hdist : ∀ i j : Fin 5, i ≠ j → dist (f i) (f j) = d1 ∨ dist (f i) (f j) = d2) :
    ((d2 / d1) ^ 2) ^ 2 - 3 * ((d2 / d1) ^ 2) + 1 = 0 ∧
    ∀ i : Fin 5,
      (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ dist (f i) (f j) = d1)).card = 2 := by
  classical
  let e : Fin 5 → Fin 5 → Bool := fun i j => decide (dist (f i) (f j) = d1)
  have he_symm : ∀ i j, e i j = e j i := by
    intro i j; simp [e, dist_comm]
  have he_dist : ∀ i j, i ≠ j → dist (f i) (f j) = if e i j then d1 else d2 := by
    intro i j hij
    rcases hdist i j hij with h1 | h2
    · simp [e, h1]
    · have hne : dist (f i) (f j) ≠ d1 := by rw [h2]; exact hd12.symm
      simp only [e, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, h2]
  rcases exists_mask5 e he_symm with ⟨m, hm_lt, hbit_eq⟩
  have hsub_root : ∀ (a b c d : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      rootCond (cls4 (subMask4 m a.val b.val c.val d.val)) ((d2 / d1) ^ 2) := by
    intro a b c d hab hac had hbc hbd hcd
    unfold subMask4
    rw [hbit_eq a b hab, hbit_eq a c hac, hbit_eq a d had,
        hbit_eq b c hbc, hbit_eq b d hbd, hbit_eq c d hcd]
    exact four_pt_two_dist_root hd1 hd2
      (he_dist a b hab) (he_dist a c hac) (he_dist a d had)
      (he_dist b c hbc) (he_dist b d hbd) (he_dist c d hcd)
  have hr0 : rootCond (cls4 (subMask4 m 1 2 3 4)) ((d2 / d1) ^ 2) := hsub_root 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr1 : rootCond (cls4 (subMask4 m 0 2 3 4)) ((d2 / d1) ^ 2) := hsub_root 0 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr2 : rootCond (cls4 (subMask4 m 0 1 3 4)) ((d2 / d1) ^ 2) := hsub_root 0 1 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr3 : rootCond (cls4 (subMask4 m 0 1 2 4)) ((d2 / d1) ^ 2) := hsub_root 0 1 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr4 : rootCond (cls4 (subMask4 m 0 1 2 3)) ((d2 / d1) ^ 2) := hsub_root 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc0_ne : cls4 (subMask4 m 1 2 3 4) ≠ 0 := by
    intro h; rw [h] at hr0; exact hr0
  have hc1_eq : cls4 (subMask4 m 0 2 3 4) = cls4 (subMask4 m 1 2 3 4) := rootCond_inj hr1 hr0
  have hc2_eq : cls4 (subMask4 m 0 1 3 4) = cls4 (subMask4 m 1 2 3 4) := rootCond_inj hr2 hr0
  have hc3_eq : cls4 (subMask4 m 0 1 2 4) = cls4 (subMask4 m 1 2 3 4) := rootCond_inj hr3 hr0
  have hc4_eq : cls4 (subMask4 m 0 1 2 3) = cls4 (subMask4 m 1 2 3 4) := rootCond_inj hr4 hr0
  have hallCount_of_forall : ∀ (g : Nat → Bool) (lo d : Nat),
      (∀ n, lo ≤ n → n < lo + d → g n = true) → allCount g lo d = true := by
    intro g lo d
    induction d generalizing lo with
    | zero => intro _; rfl
    | succ d ih =>
      intro h
      simp only [allCount, Bool.and_eq_true]
      exact ⟨h lo (le_refl _) (by omega),
        ih (lo + 1) fun n h1 h2 => h n (by omega) (by omega)⟩
  have hno_k23 : ∀ target : Bool, hasK23Dir m target = false := by
    intro target
    unfold hasK23Dir
    rw [Bool.not_eq_false']
    suffices hall : ∀ u : Fin 5, ∀ v : Fin 5, u.val < v.val → cn5 m target u.val v.val < 3 by
      refine hallCount_of_forall _ 0 5 fun u _ hu => ?_
      refine hallCount_of_forall _ (u + 1) (4 - u) fun v hv1 hv2 => ?_
      have hu5 : u < 5 := by omega
      have hv5 : v < 5 := by omega
      have huv : (⟨u, hu5⟩ : Fin 5).val < (⟨v, hv5⟩ : Fin 5).val := by dsimp only; omega
      exact decide_eq_true (hall ⟨u, hu5⟩ ⟨v, hv5⟩ huv)
    intro u v huv
    by_contra hge
    have huv_ne : u ≠ v := fun h => by subst h; omega
    let S := Finset.univ.filter fun w : Fin 5 =>
      w ≠ u ∧ w ≠ v ∧ edgeBit5 m w.val u.val = target ∧ edgeBit5 m w.val v.val = target
    have hcard_eq : cn5 m target u.val v.val = S.card := by
      dsimp only [S]
      rw [Finset.card_filter, Fin.sum_univ_five]
      unfold cn5 cnBit
      have hterm : ∀ w : Fin 5,
          (if (u.val != w.val && v.val != w.val &&
              edgeBit5 m w.val u.val == target && edgeBit5 m w.val v.val == target) = true
            then 1 else 0) =
          (if w ≠ u ∧ w ≠ v ∧ edgeBit5 m w.val u.val = target ∧
              edgeBit5 m w.val v.val = target then 1 else 0) := by
        intro w
        have hiff : ((u.val != w.val && v.val != w.val &&
              edgeBit5 m w.val u.val == target && edgeBit5 m w.val v.val == target) = true) ↔
            (w ≠ u ∧ w ≠ v ∧ edgeBit5 m w.val u.val = target ∧
              edgeBit5 m w.val v.val = target) := by
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            exact ⟨fun h => h1 (congrArg Fin.val h.symm),
              fun h => h2 (congrArg Fin.val h.symm), h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            exact ⟨⟨⟨fun h => h1 (Fin.ext h.symm), fun h => h2 (Fin.ext h.symm)⟩, h3⟩, h4⟩
        exact if_congr hiff rfl rfl
      rw [← hterm 0, ← hterm 1, ← hterm 2, ← hterm 3, ← hterm 4]
      rfl
    have hS_ge3 : 3 ≤ S.card := by rw [← hcard_eq]; omega
    rcases Finset.exists_subset_card_eq hS_ge3 with ⟨T, hTS, hT3⟩
    rcases Finset.card_eq_three.mp hT3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha := Finset.mem_filter.mp (hTS (by simp : a ∈ ({a, b, c} : Finset (Fin 5))))
    have hb := Finset.mem_filter.mp (hTS (by simp : b ∈ ({a, b, c} : Finset (Fin 5))))
    have hc := Finset.mem_filter.mp (hTS (by simp : c ∈ ({a, b, c} : Finset (Fin 5))))
    have hd_eq : ∀ w x : Fin 5, w ≠ x → edgeBit5 m w.val x.val = target →
        dist (f w) (f x) ^ 2 = (if target then d1 else d2) ^ 2 := by
      intro w x hwx hwt
      rw [hbit_eq w x hwx] at hwt
      rw [he_dist w x hwx, hwt]
    exact no_K23 (hf.ne huv_ne) (hf.ne hab) (hf.ne hac) (hf.ne hbc)
      (hd_eq a u ha.2.1 ha.2.2.2.1) (hd_eq a v ha.2.2.1 ha.2.2.2.2)
      (hd_eq b u hb.2.1 hb.2.2.2.1) (hd_eq b v hb.2.2.1 hb.2.2.2.2)
      (hd_eq c u hc.2.1 hc.2.2.2.1) (hd_eq c v hc.2.2.1 hc.2.2.2.2)
  have hval : valid5 m = true := by
    unfold valid5
    rw [cls4Fast_eq_cls4 (subMask4_lt64 m 1 2 3 4),
        cls4Fast_eq_cls4 (subMask4_lt64 m 0 2 3 4),
        cls4Fast_eq_cls4 (subMask4_lt64 m 0 1 3 4),
        cls4Fast_eq_cls4 (subMask4_lt64 m 0 1 2 4),
        cls4Fast_eq_cls4 (subMask4_lt64 m 0 1 2 3)]
    simp only [hno_k23 true, hno_k23 false, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨hc0_ne, hc1_eq⟩, hc2_eq⟩, hc3_eq⟩, hc4_eq⟩
  have hcheck := valid5_implies_isC5Mask hm_lt
  simp only [hval, Bool.not_true, Bool.false_or] at hcheck
  unfold isC5Mask at hcheck
  rw [cls4Fast_eq_cls4 (subMask4_lt64 m 1 2 3 4)] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hc6, hd0⟩, hd1d⟩, hd2d⟩, hd3d⟩, hd4d⟩
  refine ⟨?_, ?_⟩
  · rw [hc6] at hr0
    exact hr0
  · intro i
    have hcard : (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ dist (f i) (f j) = d1)).card =
        deg5 m i.val := by
      rw [Finset.card_filter, Fin.sum_univ_five]
      unfold deg5
      have hterm : ∀ j : Fin 5,
          (if j ≠ i ∧ dist (f i) (f j) = d1 then 1 else 0) =
          (if (i.val != j.val && edgeBit5 m i.val j.val) = true then 1 else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          have hvalne : i.val ≠ j.val := Fin.val_ne_of_ne hij
          simp only [hji, ne_eq, not_false_eq_true, true_and, hbit_eq i j hij,
            Bool.and_eq_true, bne_iff_ne, hvalne, e, decide_eq_true_eq]
      rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
      rfl
    rw [hcard]
    fin_cases i
    · exact hd0
    · exact hd1d
    · exact hd2d
    · exact hd3d
    · exact hd4d

private def plt (p q : Plane) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private theorem plt_asym {p q : Plane} (h1 : plt p q) (h2 : plt q p) : False := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> linarith

private theorem plt_total {p q : Plane} (hne : p ≠ q) : plt p q ∨ plt q p := by
  by_cases h0 : p 0 < q 0
  · exact Or.inl (Or.inl h0)
  · by_cases h0' : q 0 < p 0
    · exact Or.inr (Or.inl h0')
    · have heq0 : p 0 = q 0 := le_antisymm (not_lt.mp h0') (not_lt.mp h0)
      by_cases h1 : p 1 < q 1
      · exact Or.inl (Or.inr ⟨heq0, h1⟩)
      · by_cases h1' : q 1 < p 1
        · exact Or.inr (Or.inr ⟨heq0.symm, h1'⟩)
        · have heq1 : p 1 = q 1 := le_antisymm (not_lt.mp h1') (not_lt.mp h1)
          exact absurd (plane_ext heq0 heq1) hne

private theorem orderedMult_even (X : Finset Plane) (d : ℝ) : Even (orderedMult X d) := by
  classical
  let S := X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d)
  let Slt := S.filter (fun p => plt p.1 p.2)
  let Sgt := S.filter (fun p => plt p.2 p.1)
  have hunion : S = Slt ∪ Sgt := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
      rcases plt_total hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact plt_asym (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : Sgt = Slt.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Sgt, Slt, S, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨⟨⟨ha, hb, hab⟩, hd⟩, hlt⟩
      exact ⟨b, a, ⟨⟨⟨hb, ha, hab.symm⟩, by rw [dist_comm]; exact hd⟩, hlt⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨⟨hx, hy, hxy⟩, hd⟩, hlt⟩, heq⟩
      cases heq
      exact ⟨⟨⟨hy, hx, hxy.symm⟩, by rw [dist_comm]; exact hd⟩, hlt⟩
  have hcard : S.card = Slt.card + Slt.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hswap,
        Finset.card_image_of_injective _ Prod.swap_injective]
  exact ⟨Slt.card, hcard⟩

private theorem orderedMult_five_two_dist (X : Finset Plane) (hcard : X.card = 5)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd12 : d1 ≠ d2)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = d1 ∨ dist x y = d2) :
    orderedMult X d1 = 10 ∧ ((d2 / d1) ^ 2) ^ 2 - 3 * ((d2 / d1) ^ 2) + 1 = 0 ∧
    ∀ x ∈ X, (X.filter (fun y => y ≠ x ∧ dist x y = d1)).card = 2 := by
  classical
  let e : X ≃ Fin 5 := X.equivFinOfCardEq hcard
  let f : Fin 5 → Plane := fun i => (e.symm i).val
  have hf_inj : Function.Injective f := fun i j h => e.symm.injective (Subtype.ext h)
  have hf_mem : ∀ i, f i ∈ X := fun i => (e.symm i).property
  have hres := five_pt_two_dist_C5 f hf_inj hd1 hd2 hd12 fun i j hij =>
    hdist (f i) (hf_mem i) (f j) (hf_mem j) (hf_inj.ne hij)
  have hdeg : ∀ x ∈ X, (X.filter (fun y => y ≠ x ∧ dist x y = d1)).card = 2 := by
    intro x hx
    let i := e ⟨x, hx⟩
    have hfi : f i = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    have hbij : (X.filter (fun y => y ≠ x ∧ dist x y = d1)).card =
        (Finset.univ.filter (fun j : Fin 5 => j ≠ i ∧ dist (f i) (f j) = d1)).card := by
      refine Finset.card_bij (fun y hy => e ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro heq
          have : (⟨y, hy.1⟩ : X) = ⟨x, hx⟩ := e.injective heq
          exact hy.2.1 (congrArg Subtype.val this)
        · rw [hfi]
          have hfy : f (e ⟨y, hy.1⟩) = y := congrArg Subtype.val (e.symm_apply_apply ⟨y, hy.1⟩)
          rw [hfy]; exact hy.2.2
      · intro y1 hy1 y2 hy2 heq
        have := e.injective heq
        exact congrArg Subtype.val this
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨f j, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hf_mem j, ?_, ?_⟩
          · rw [← hfi]; exact hf_inj.ne hj.2.1
          · rw [← hfi]; exact hj.2.2
        · exact e.apply_symm_apply j
    rw [hbij, hres.2 i]
  have hmult : orderedMult X d1 = 10 := by
    unfold orderedMult
    have hfib : (X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d1)).card =
        ∑ x ∈ X, (X.filter (fun y => y ≠ x ∧ dist x y = d1)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨hp.1.1.2.1, Ne.symm (hp.2 ▸ hp.1.1.2.2), hp.2 ▸ hp.1.2⟩
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) heq
        · intro y hy
          simp only [Finset.mem_filter] at hy
          exact ⟨(x, y), by simp [Finset.mem_offDiag, hx, hy.1, Ne.symm hy.2.1, hy.2.2], rfl⟩
      · intro p hp
        exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
    rw [hfib, Finset.sum_congr rfl hdeg, Finset.sum_const, hcard]
    decide
  exact ⟨hmult, hres.1, hdeg⟩

private theorem collinear_eq_dist_ratio {w0 w1 w2 u v : Plane} {d1 d2 : ℝ}
    (huv : u ≠ v) (hw02 : w0 ≠ w2)
    (h01 : dist w0 w1 = d1) (h12 : dist w1 w2 = d1) (h02 : dist w0 w2 = d2)
    (hu0 : dist u w0 = dist v w0) (hu1 : dist u w1 = dist v w1) (hu2 : dist u w2 = dist v w2) :
    d2 ^ 2 = 4 * d1 ^ 2 := by
  have huv_pos : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [← dist_sq_coord]; exact sq_pos_of_pos (dist_pos.mpr huv)
  have hsq0 : dist u w0 ^ 2 = dist v w0 ^ 2 := by rw [hu0]
  have hsq1 : dist u w1 ^ 2 = dist v w1 ^ 2 := by rw [hu1]
  have hsq2 : dist u w2 ^ 2 = dist v w2 ^ 2 := by rw [hu2]
  rw [dist_sq_coord, dist_sq_coord] at hsq0 hsq1 hsq2
  set dx := u 0 - v 0
  set dy := u 1 - v 1
  set ax := w0 0 - w1 0
  set ay := w0 1 - w1 1
  set bx := w2 0 - w1 0
  set by_ := w2 1 - w1 1
  have hp1 : dx * ax + dy * ay = 0 := by
    have : ((u 0 - w0 0) ^ 2 + (u 1 - w0 1) ^ 2 - ((v 0 - w0 0) ^ 2 + (v 1 - w0 1) ^ 2)) -
        ((u 0 - w1 0) ^ 2 + (u 1 - w1 1) ^ 2 - ((v 0 - w1 0) ^ 2 + (v 1 - w1 1) ^ 2)) = 0 := by
      linarith
    have hid : ((u 0 - w0 0) ^ 2 + (u 1 - w0 1) ^ 2 - ((v 0 - w0 0) ^ 2 + (v 1 - w0 1) ^ 2)) -
        ((u 0 - w1 0) ^ 2 + (u 1 - w1 1) ^ 2 - ((v 0 - w1 0) ^ 2 + (v 1 - w1 1) ^ 2)) =
        -2 * (dx * ax + dy * ay) := by
      dsimp only [dx, dy, ax, ay]; ring
    linarith
  have hp2 : dx * bx + dy * by_ = 0 := by
    have : ((u 0 - w2 0) ^ 2 + (u 1 - w2 1) ^ 2 - ((v 0 - w2 0) ^ 2 + (v 1 - w2 1) ^ 2)) -
        ((u 0 - w1 0) ^ 2 + (u 1 - w1 1) ^ 2 - ((v 0 - w1 0) ^ 2 + (v 1 - w1 1) ^ 2)) = 0 := by
      linarith
    have hid : ((u 0 - w2 0) ^ 2 + (u 1 - w2 1) ^ 2 - ((v 0 - w2 0) ^ 2 + (v 1 - w2 1) ^ 2)) -
        ((u 0 - w1 0) ^ 2 + (u 1 - w1 1) ^ 2 - ((v 0 - w1 0) ^ 2 + (v 1 - w1 1) ^ 2)) =
        -2 * (dx * bx + dy * by_) := by
      dsimp only [dx, dy, bx, by_]; ring
    linarith
  have hcross : ax * by_ - ay * bx = 0 := by
    have h1 : dx * (ax * by_ - ay * bx) = 0 := by
      have : dx * (ax * by_ - ay * bx) = by_ * (dx * ax + dy * ay) - ay * (dx * bx + dy * by_) := by
        ring
      rw [this, hp1, hp2]; ring
    have h2 : dy * (ax * by_ - ay * bx) = 0 := by
      have : dy * (ax * by_ - ay * bx) = ax * (dx * bx + dy * by_) - bx * (dx * ax + dy * ay) := by
        ring
      rw [this, hp1, hp2]; ring
    have h3 : (dx ^ 2 + dy ^ 2) * (ax * by_ - ay * bx) = 0 := by
      have : (dx ^ 2 + dy ^ 2) * (ax * by_ - ay * bx) =
          dx * (dx * (ax * by_ - ay * bx)) + dy * (dy * (ax * by_ - ay * bx)) := by ring
      rw [this, h1, h2]; ring
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt huv_pos)
  have ha_sq : ax ^ 2 + ay ^ 2 = d1 ^ 2 := by
    rw [← h01, dist_sq_coord]
  have hb_sq : bx ^ 2 + by_ ^ 2 = d1 ^ 2 := by
    have : dist w1 w2 ^ 2 = bx ^ 2 + by_ ^ 2 := by
      rw [dist_sq_coord]; dsimp only [bx, by_]; ring
    rw [← this, h12]
  have hdot_sq : (ax * bx + ay * by_) ^ 2 = (d1 ^ 2) ^ 2 := by
    have hid : (ax * bx + ay * by_) ^ 2 + (ax * by_ - ay * bx) ^ 2 =
        (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2) := by ring
    rw [hcross, ha_sq, hb_sq] at hid
    linarith
  have hdiff_sq : (ax - bx) ^ 2 + (ay - by_) ^ 2 = d2 ^ 2 := by
    have : dist w0 w2 ^ 2 = (ax - bx) ^ 2 + (ay - by_) ^ 2 := by
      rw [dist_sq_coord]; dsimp only [ax, ay, bx, by_]; ring
    rw [← this, h02]
  have hw02_pos : 0 < (ax - bx) ^ 2 + (ay - by_) ^ 2 := by
    rw [hdiff_sq, ← h02]
    exact sq_pos_of_pos (dist_pos.mpr hw02)
  have hfac : (ax * bx + ay * by_ - d1 ^ 2) * (ax * bx + ay * by_ + d1 ^ 2) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · have : (ax - bx) ^ 2 + (ay - by_) ^ 2 = 0 := by
      have hid : (ax - bx) ^ 2 + (ay - by_) ^ 2 =
          (ax ^ 2 + ay ^ 2) + (bx ^ 2 + by_ ^ 2) - 2 * (ax * bx + ay * by_) := by ring
      linarith
    linarith
  · have hid : (ax - bx) ^ 2 + (ay - by_) ^ 2 =
        (ax ^ 2 + ay ^ 2) + (bx ^ 2 + by_ ^ 2) - 2 * (ax * bx + ay * by_) := by ring
    linarith

private theorem no_one_dist_ge4 (X : Finset Plane) (hcard : 4 ≤ X.card) (d : ℝ)
    (hall : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = d) : False := by
  classical
  rcases Finset.exists_subset_card_eq hcard with ⟨S, hSX, hScard⟩
  let e : S ≃ Fin 4 := S.equivFinOfCardEq hScard
  let p : Fin 4 → Plane := fun i => (e.symm i).val
  have hp_inj : Function.Injective p := fun i j h => e.symm.injective (Subtype.ext h)
  have hp_mem : ∀ i, p i ∈ X := fun i => hSX (e.symm i).property
  have hdist : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) = d := fun i j hij =>
    hall (p i) (hp_mem i) (p j) (hp_mem j) (hp_inj.ne hij)
  have hd : 0 < d := by
    rw [← hdist 0 1 (by decide)]
    exact dist_pos.mpr (hp_inj.ne (by decide))
  exact no_equidistant_4 hd
    (hdist 0 1 (by decide)) (hdist 0 2 (by decide)) (hdist 0 3 (by decide))
    (hdist 1 2 (by decide)) (hdist 1 3 (by decide)) (hdist 2 3 (by decide))

private theorem sum_orderedMult_eq_offDiag (X : Finset Plane) :
    let D := X.offDiag.image (fun p : Plane × Plane => dist p.1 p.2)
    ∑ d ∈ D, orderedMult X d = X.offDiag.card := by
  classical
  dsimp only
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Plane × Plane => dist p.1 p.2)
      (t := X.offDiag.image (fun p : Plane × Plane => dist p.1 p.2))]
  · rfl
  · intro p hp; exact Finset.mem_image_of_mem _ hp

private theorem mem_distSet_pos_mult {X : Finset Plane} {d : ℝ}
    (hd : d ∈ X.offDiag.image (fun p : Plane × Plane => dist p.1 p.2)) :
    0 < d ∧ 0 < orderedMult X d := by
  classical
  rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  refine ⟨dist_pos.mpr hne, ?_⟩
  unfold orderedMult
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

private theorem six_pt_no_two_dist (X : Finset Plane) (hcard : X.card = 6)
    {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd12 : d1 ≠ d2)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = d1 ∨ dist x y = d2) : False := by
  classical
  have hsum_er : ∑ z ∈ X, orderedMult (X.erase z) d1 = 60 := by
    have heach : ∀ z ∈ X, orderedMult (X.erase z) d1 = 10 := by
      intro z hz
      have hcz : (X.erase z).card = 5 := by rw [Finset.card_erase_of_mem hz, hcard]
      exact (orderedMult_five_two_dist (X.erase z) hcz hd1 hd2 hd12 fun x hx y hy hxy =>
        hdist x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy).1
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hcard]
    decide
  have hdc : ∑ z ∈ X, orderedMult (X.erase z) d1 = 4 * orderedMult X d1 := by
    unfold orderedMult
    let E := X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d1)
    have h1 : ∀ z ∈ X, ((X.erase z).offDiag.filter (fun p => dist p.1 p.2 = d1)).card =
        (E.filter (fun p => z ≠ p.1 ∧ z ≠ p.2)).card := by
      intro z _
      congr 1
      ext p
      simp only [E, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase]
      tauto
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ p ∈ E, (∑ z ∈ X, if z ≠ p.1 ∧ z ≠ p.2 then 1 else 0) = 4 := by
      intro p hp
      have hp_off := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_offDiag.mp hp_off with ⟨hp1, hp2, hne⟩
      rw [← Finset.card_filter]
      have hfilt : X.filter (fun z => z ≠ p.1 ∧ z ≠ p.2) = (X.erase p.1).erase p.2 := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hp2⟩),
          Finset.card_erase_of_mem hp1, hcard]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_filter]
  rcases orderedMult_even X d1 with ⟨k, hk⟩
  omega

private theorem six_pt_no_771 (X : Finset Plane) (hcard : X.card = 6)
    {d1 d2 d3 : ℝ} (hd1 : 0 < d1) (hd2 : 0 < d2) (hd12 : d1 ≠ d2)
    (hm3 : orderedMult X d3 = 2)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = d1 ∨ dist x y = d2 ∨ dist x y = d3) :
    False := by
  classical
  have hpos3 : 0 < orderedMult X d3 := by omega
  unfold orderedMult at hpos3 hm3
  rcases Finset.card_pos.mp hpos3 with ⟨⟨u, v⟩, huv_mem⟩
  rw [Finset.mem_filter, Finset.mem_offDiag] at huv_mem
  rcases huv_mem with ⟨⟨huX, hvX, huv_ne⟩, huv_d3⟩
  have hvu_mem : (v, u) ∈ X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d3) := by
    rw [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨hvX, huX, huv_ne.symm⟩, by rw [dist_comm]; exact huv_d3⟩
  have hpair_eq : X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d3) =
      {(u, v), (v, u)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huX, hvX, huv_ne⟩, huv_d3⟩
      · exact hvu_mem
    · rw [hm3, Finset.card_pair]
      intro h; exact huv_ne (congrArg Prod.fst h)
  have hno_other_d3 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hxy hnot
    rcases hdist x hx y hy hxy with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      have hmem : (x, y) ∈ X.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = d3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, h3⟩
      rw [hpair_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      exact hnot hmem
  let Xu := X.erase v
  let Xv := X.erase u
  have hXu_card : Xu.card = 5 := by rw [Finset.card_erase_of_mem hvX, hcard]
  have hXv_card : Xv.card = 5 := by rw [Finset.card_erase_of_mem huX, hcard]
  have hXu_2 : ∀ x ∈ Xu, ∀ y ∈ Xu, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hxy
    rw [Finset.mem_erase] at hx hy
    exact hno_other_d3 x hx.2 y hy.2 hxy
      (by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> [exact hy.1 rfl; exact hx.1 rfl])
  have hXv_2 : ∀ x ∈ Xv, ∀ y ∈ Xv, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
    intro x hx y hy hxy
    rw [Finset.mem_erase] at hx hy
    exact hno_other_d3 x hx.2 y hy.2 hxy
      (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> [exact hx.1 rfl; exact hy.1 rfl])
  rcases orderedMult_five_two_dist Xu hXu_card hd1 hd2 hd12 hXu_2 with ⟨_, hr_eq, hdeg_u⟩
  rcases orderedMult_five_two_dist Xv hXv_card hd1 hd2 hd12 hXv_2 with ⟨_, _, hdeg_v⟩
  let W := (X.erase u).erase v
  have hW_card : W.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, hvX⟩),
        Finset.card_erase_of_mem huX, hcard]
  have hW_sub_Xu : ∀ w ∈ W, w ∈ Xu ∧ w ≠ u := by
    intro w hw
    simp only [W, Xu, Finset.mem_erase] at hw ⊢
    exact ⟨⟨hw.1, hw.2.2⟩, hw.2.1⟩
  have hW_sub_Xv : ∀ w ∈ W, w ∈ Xv ∧ w ≠ v := by
    intro w hw
    simp only [W, Xv, Finset.mem_erase] at hw ⊢
    exact ⟨⟨hw.2.1, hw.2.2⟩, hw.1⟩
  have hW_deg_u : ∀ w ∈ W,
      (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card +
      (if dist w u = d1 then 1 else 0) = 2 := by
    intro w hw
    have h1 := hdeg_u w (hW_sub_Xu w hw).1
    have hXu_eq : Xu = insert u W := by
      ext z; simp only [Xu, W, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hzv, hzX⟩
        by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr ⟨hzv, hzu, hzX⟩
      · rintro (rfl | ⟨hzv, _, hzX⟩)
        · exact ⟨huv_ne, huX⟩
        · exact ⟨hzv, hzX⟩
    have hu_not_W : u ∉ W := by simp [W]
    rw [hXu_eq, Finset.filter_insert] at h1
    have hwu_ne : u ≠ w := Ne.symm (hW_sub_Xu w hw).2
    by_cases hdu : dist w u = d1
    · simp only [hwu_ne, ne_eq, not_false_eq_true, hdu, and_self, ↓reduceIte] at h1 ⊢
      have hnotm : u ∉ W.filter (fun y => y ≠ w ∧ dist w y = d1) :=
        fun hm => hu_not_W (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnotm] at h1
      exact h1
    · simp only [hwu_ne, ne_eq, not_false_eq_true, hdu, and_false, ↓reduceIte] at h1 ⊢
      omega
  have hW_deg_v : ∀ w ∈ W,
      (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card +
      (if dist w v = d1 then 1 else 0) = 2 := by
    intro w hw
    have h1 := hdeg_v w (hW_sub_Xv w hw).1
    have hXv_eq : Xv = insert v W := by
      ext z; simp only [Xv, W, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hzu, hzX⟩
        by_cases hzv : z = v
        · exact Or.inl hzv
        · exact Or.inr ⟨hzv, hzu, hzX⟩
      · rintro (rfl | ⟨_, hzu, hzX⟩)
        · exact ⟨huv_ne.symm, hvX⟩
        · exact ⟨hzu, hzX⟩
    have hv_not_W : v ∉ W := by simp [W]
    rw [hXv_eq, Finset.filter_insert] at h1
    have hwv_ne : v ≠ w := Ne.symm (hW_sub_Xv w hw).2
    by_cases hdv : dist w v = d1
    · simp only [hwv_ne, ne_eq, not_false_eq_true, hdv, and_self, ↓reduceIte] at h1 ⊢
      have hnotm : v ∉ W.filter (fun y => y ≠ w ∧ dist w y = d1) :=
        fun hm => hv_not_W (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnotm] at h1
      exact h1
    · simp only [hwv_ne, ne_eq, not_false_eq_true, hdv, and_false, ↓reduceIte] at h1 ⊢
      omega
  have huv_eq_W : ∀ w ∈ W, dist u w = dist v w := by
    intro w hw
    have h1 := hW_deg_u w hw
    have h2 := hW_deg_v w hw
    have hu_in := hXu_2 u (Finset.mem_erase.mpr ⟨huv_ne, huX⟩) w (hW_sub_Xu w hw).1
      (Ne.symm (hW_sub_Xu w hw).2)
    have hv_in := hXv_2 v (Finset.mem_erase.mpr ⟨huv_ne.symm, hvX⟩) w (hW_sub_Xv w hw).1
      (Ne.symm (hW_sub_Xv w hw).2)
    rw [dist_comm] at hu_in hv_in
    by_cases hdu : dist w u = d1
    · have hdv : dist w v = d1 := by
        by_contra h
        simp only [hdu, ↓reduceIte, h] at h1 h2; omega
      rw [dist_comm u w, dist_comm v w, hdu, hdv]
    · have hdv : dist w v ≠ d1 := by
        intro h
        simp only [hdu, ↓reduceIte, h] at h1 h2; omega
      have hu2 : dist w u = d2 := hu_in.resolve_left hdu
      have hv2 : dist w v = d2 := hv_in.resolve_left hdv
      rw [dist_comm u w, dist_comm v w, hu2, hv2]
  have hsum_degW : ∑ w ∈ W, (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card = 6 := by
    have hu_cnt : (W.filter (fun w => dist w u = d1)).card = 2 := by
      have hdu2 := hdeg_u u (Finset.mem_erase.mpr ⟨huv_ne, huX⟩)
      have hfilt : Xu.filter (fun y => y ≠ u ∧ dist u y = d1) =
          W.filter (fun w => dist w u = d1) := by
        ext z
        simp only [Xu, W, Finset.mem_filter, Finset.mem_erase, dist_comm]
        tauto
      rw [← hfilt]; exact hdu2
    have htot : ∑ w ∈ W, ((W.filter (fun y => y ≠ w ∧ dist w y = d1)).card +
        (if dist w u = d1 then 1 else 0)) = 8 := by
      rw [Finset.sum_congr rfl hW_deg_u, Finset.sum_const, hW_card]; decide
    rw [Finset.sum_add_distrib, ← Finset.card_filter, hu_cnt] at htot
    omega
  have hex_deg2 : ∃ w1 ∈ W, (W.filter (fun y => y ≠ w1 ∧ dist w1 y = d1)).card = 2 := by
    by_contra hall
    have hle1 : ∀ w ∈ W, (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card ≤ 1 := by
      intro w hw
      have h2 := hW_deg_u w hw
      have hne2 : (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card ≠ 2 := fun h => hall ⟨w, hw, h⟩
      split_ifs at h2 <;> omega
    have hsum_le : ∑ w ∈ W, (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card ≤ 4 := by
      calc ∑ w ∈ W, (W.filter (fun y => y ≠ w ∧ dist w y = d1)).card
          ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hle1
        _ = W.card := by simp
        _ = 4 := hW_card
    omega
  rcases hex_deg2 with ⟨w1, hw1W, hdeg_w1⟩
  rcases Finset.card_eq_two.mp hdeg_w1 with ⟨w0, w2, hw02_ne, hpair_w1⟩
  have hw0_mem : w0 ∈ W.filter (fun y => y ≠ w1 ∧ dist w1 y = d1) := by rw [hpair_w1]; simp
  have hw2_mem : w2 ∈ W.filter (fun y => y ≠ w1 ∧ dist w1 y = d1) := by rw [hpair_w1]; simp
  rw [Finset.mem_filter] at hw0_mem hw2_mem
  have hw0W : w0 ∈ W := hw0_mem.1
  have hw2W : w2 ∈ W := hw2_mem.1
  have h01 : dist w0 w1 = d1 := by rw [dist_comm]; exact hw0_mem.2.2
  have h12 : dist w1 w2 = d1 := hw2_mem.2.2
  have h02 : dist w0 w2 = d2 := by
    rcases hXu_2 w0 (hW_sub_Xu w0 hw0W).1 w2 (hW_sub_Xu w2 hw2W).1 hw02_ne with h1 | h2
    · exfalso
      have hw0_deg : (W.filter (fun y => y ≠ w0 ∧ dist w0 y = d1)).card = 2 := by
        have hle := hW_deg_u w0 hw0W
        have hsub : ({w1, w2} : Finset Plane) ⊆ W.filter (fun y => y ≠ w0 ∧ dist w0 y = d1) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | rfl
          · exact ⟨hw1W, hw0_mem.2.1.symm, h01⟩
          · exact ⟨hw2W, hw02_ne.symm, h1⟩
        have hc2 : 2 ≤ (W.filter (fun y => y ≠ w0 ∧ dist w0 y = d1)).card := by
          calc 2 = ({w1, w2} : Finset Plane).card := (Finset.card_pair hw2_mem.2.1.symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        split_ifs at hle <;> omega
      have hw2_deg : (W.filter (fun y => y ≠ w2 ∧ dist w2 y = d1)).card = 2 := by
        have hle := hW_deg_u w2 hw2W
        have hsub : ({w0, w1} : Finset Plane) ⊆ W.filter (fun y => y ≠ w2 ∧ dist w2 y = d1) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | rfl
          · exact ⟨hw0W, hw02_ne, by rw [dist_comm]; exact h1⟩
          · exact ⟨hw1W, hw2_mem.2.1.symm, by rw [dist_comm]; exact h12⟩
        have hc2 : 2 ≤ (W.filter (fun y => y ≠ w2 ∧ dist w2 y = d1)).card := by
          calc 2 = ({w0, w1} : Finset Plane).card := (Finset.card_pair hw0_mem.2.1).symm
            _ ≤ _ := Finset.card_le_card hsub
        split_ifs at hle <;> omega
      have h0u : dist w0 u ≠ d1 := by
        have := hW_deg_u w0 hw0W; rw [hw0_deg] at this
        split_ifs at this with h <;> [omega; exact h]
      have h1u : dist w1 u ≠ d1 := by
        have := hW_deg_u w1 hw1W; rw [hdeg_w1] at this
        split_ifs at this with h <;> [omega; exact h]
      have h2u : dist w2 u ≠ d1 := by
        have := hW_deg_u w2 hw2W; rw [hw2_deg] at this
        split_ifs at this with h <;> [omega; exact h]
      have hu_cnt : (W.filter (fun w => dist w u = d1)).card = 2 := by
        have hdu2 := hdeg_u u (Finset.mem_erase.mpr ⟨huv_ne, huX⟩)
        have hfilt : Xu.filter (fun y => y ≠ u ∧ dist u y = d1) =
            W.filter (fun w => dist w u = d1) := by
          ext z; simp only [Xu, W, Finset.mem_filter, Finset.mem_erase, dist_comm]; tauto
        rw [← hfilt]; exact hdu2
      have hsub_u : W.filter (fun w => dist w u = d1) ⊆ W \ {w0, w1, w2} := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [Finset.mem_sdiff]
        refine ⟨hz.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact h0u hz.2
        · exact h1u hz.2
        · exact h2u hz.2
      have htri_sub : ({w0, w1, w2} : Finset Plane) ⊆ W := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have htri_card : ({w0, w1, w2} : Finset Plane).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw2_mem.2.1.symm]
        simp [hw0_mem.2.1, hw02_ne]
      have hsdiff_card : (W \ {w0, w1, w2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset htri_sub, hW_card, htri_card]
      have hle1 := Finset.card_le_card hsub_u
      omega
    · exact h2
  have hcol := collinear_eq_dist_ratio huv_ne hw02_ne h01 h12 h02
    (huv_eq_W w0 hw0W) (huv_eq_W w1 hw1W) (huv_eq_W w2 hw2W)
  have hr4 : (d2 / d1) ^ 2 = 4 := by
    have hd1ne : d1 ≠ 0 := ne_of_gt hd1
    rw [div_pow, hcol]
    field_simp [hd1ne]
  rw [hr4] at hr_eq
  norm_num at hr_eq

theorem BR.solution : Boundless.Problems.Curated.ErdosRareDistances.SmallCases := by
  classical
  intro X hlo hhi
  by_contra hno
  let D := X.offDiag.image (fun p : Plane × Plane => dist p.1 p.2)
  let R := D.filter (fun d => orderedMult X d ≤ 2 * X.card)
  let B := D.filter (fun d => ¬ (orderedMult X d ≤ 2 * X.card))
  have hR_le : R.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < R.card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨d1, hd1R, d2, hd2R, hd12⟩
    rw [Finset.mem_filter] at hd1R hd2R
    exact hno ⟨d1, d2, hd12,
      ⟨(mem_distSet_pos_mult hd1R.1).2, hd1R.2⟩,
      ⟨(mem_distSet_pos_mult hd2R.1).2, hd2R.2⟩⟩
  have hD_split : D.card = R.card + B.card := by
    have hsum1 := Finset.sum_filter_add_sum_filter_not D
      (fun d => orderedMult X d ≤ 2 * X.card) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    exact hsum1.symm
  have hsum_split : ∑ d ∈ R, orderedMult X d + ∑ d ∈ B, orderedMult X d = X.offDiag.card := by
    rw [← sum_orderedMult_eq_offDiag X]
    exact Finset.sum_filter_add_sum_filter_not D (fun d => orderedMult X d ≤ 2 * X.card) _
  have hB_each : ∀ d ∈ B, 2 * X.card + 2 ≤ orderedMult X d := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rcases orderedMult_even X d with ⟨k, hk⟩
    omega
  have hR_each : ∀ d ∈ R, 2 ≤ orderedMult X d := by
    intro d hd
    rw [Finset.mem_filter] at hd
    have hpos := (mem_distSet_pos_mult hd.1).2
    rcases orderedMult_even X d with ⟨k, hk⟩
    omega
  have hB_sum : B.card * (2 * X.card + 2) ≤ ∑ d ∈ B, orderedMult X d := by
    calc B.card * (2 * X.card + 2)
        = ∑ _d ∈ B, (2 * X.card + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ B, orderedMult X d := Finset.sum_le_sum hB_each
  have hR_sum : R.card * 2 ≤ ∑ d ∈ R, orderedMult X d := by
    calc R.card * 2
        = ∑ _d ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ R, orderedMult X d := Finset.sum_le_sum hR_each
  have hoff_card : X.offDiag.card = X.card * (X.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hD_ne0 : D.card ≠ 0 := by
    intro h0
    have hEmp : D = ∅ := Finset.card_eq_zero.mp h0
    have hsum0 : ∑ d ∈ D, orderedMult X d = X.offDiag.card := sum_orderedMult_eq_offDiag X
    rw [hEmp, Finset.sum_empty, hoff_card] at hsum0
    have : X.card = 5 ∨ X.card = 6 := by omega
    rcases this with hc | hc <;> rw [hc] at hsum0 <;> omega
  have hD_ne1 : D.card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨d0, hd0⟩
    refine no_one_dist_ge4 X (by omega) d0 fun x hx y hy hxy => ?_
    have hmem : dist x y ∈ D :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    rw [hd0, Finset.mem_singleton] at hmem
    exact hmem
  have hcase : X.card = 5 ∨ X.card = 6 := by omega
  rcases hcase with hc5 | hc6
  · rw [hoff_card, hc5] at hsum_split
    rw [hc5] at hB_sum
    have hB_le1 : B.card ≤ 1 := by nlinarith
    have hD_eq2 : D.card = 2 := by omega
    rcases Finset.card_eq_two.mp hD_eq2 with ⟨d1, d2, hd12, hD2⟩
    have hd1D : d1 ∈ D := by rw [hD2]; simp
    have hd2D : d2 ∈ D := by rw [hD2]; simp
    have hd1_pos : 0 < d1 := (mem_distSet_pos_mult hd1D).1
    have hd2_pos : 0 < d2 := (mem_distSet_pos_mult hd2D).1
    have hdist2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = d1 ∨ dist x y = d2 := by
      intro x hx y hy hxy
      have hmem : dist x y ∈ D :=
        Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
      rw [hD2, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    have hm1 := (orderedMult_five_two_dist X hc5 hd1_pos hd2_pos hd12 hdist2).1
    have hm2 := (orderedMult_five_two_dist X hc5 hd2_pos hd1_pos hd12.symm
      (fun x hx y hy hxy => (hdist2 x hx y hy hxy).symm)).1
    exact hno ⟨d1, d2, hd12, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rw [hoff_card, hc6] at hsum_split
    rw [hc6] at hB_sum
    have hB_le2 : B.card ≤ 2 := by nlinarith
    have hD_cases : D.card = 2 ∨ D.card = 3 := by omega
    rcases hD_cases with hD2c | hD3c
    · rcases Finset.card_eq_two.mp hD2c with ⟨d1, d2, hd12, hD2⟩
      have hd1D : d1 ∈ D := by rw [hD2]; simp
      have hd2D : d2 ∈ D := by rw [hD2]; simp
      have hd1_pos : 0 < d1 := (mem_distSet_pos_mult hd1D).1
      have hd2_pos : 0 < d2 := (mem_distSet_pos_mult hd2D).1
      exact six_pt_no_two_dist X hc6 hd1_pos hd2_pos hd12 fun x hx y hy hxy => by
        have hmem : dist x y ∈ D :=
          Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
        rw [hD2, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
    · have hR1 : R.card = 1 := by omega
      have hB2 : B.card = 2 := by omega
      rcases Finset.card_eq_one.mp hR1 with ⟨d3, hR_eq⟩
      rcases Finset.card_eq_two.mp hB2 with ⟨d1, d2, hd12, hB_eq⟩
      have hd1B : d1 ∈ B := by rw [hB_eq]; simp
      have hd2B : d2 ∈ B := by rw [hB_eq]; simp
      have hd3R : d3 ∈ R := by rw [hR_eq]; simp
      have hd1D : d1 ∈ D := (Finset.mem_filter.mp hd1B).1
      have hd2D : d2 ∈ D := (Finset.mem_filter.mp hd2B).1
      have hd3D : d3 ∈ D := (Finset.mem_filter.mp hd3R).1
      have hd13 : d1 ≠ d3 := by
        intro h; subst h
        exact (Finset.mem_filter.mp hd1B).2 (Finset.mem_filter.mp hd3R).2
      have hd23 : d2 ≠ d3 := by
        intro h; subst h
        exact (Finset.mem_filter.mp hd2B).2 (Finset.mem_filter.mp hd3R).2
      have hm1_ge : 14 ≤ orderedMult X d1 := by have := hB_each d1 hd1B; omega
      have hm2_ge : 14 ≤ orderedMult X d2 := by have := hB_each d2 hd2B; omega
      have hm3_ge : 2 ≤ orderedMult X d3 := hR_each d3 hd3R
      rw [hR_eq, hB_eq, Finset.sum_singleton, Finset.sum_pair hd12] at hsum_split
      have hm3_eq : orderedMult X d3 = 2 := by omega
      have hD_eq : D = {d1, d2, d3} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> assumption
        · rw [hD3c, Finset.card_insert_of_notMem, Finset.card_pair hd23]
          simp [hd12, hd13]
      exact six_pt_no_771 X hc6 (mem_distSet_pos_mult hd1D).1 (mem_distSet_pos_mult hd2D).1
        hd12 hm3_eq fun x hx y hy hxy => by
          have hmem : dist x y ∈ D :=
            Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
          rw [hD_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem
