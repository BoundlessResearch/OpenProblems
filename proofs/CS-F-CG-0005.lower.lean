import Boundless.Problems.Reserve.HalvingPlanes

namespace HalvingPlanesProof

open Finset

noncomputable section

abbrev Pt2 := ℝ × ℝ

def det2 (a b : Pt2) : ℝ := a.1 * b.2 - a.2 * b.1

def side2 (p q r : Pt2) : ℝ := det2 (q.1 - p.1, q.2 - p.2) (r.1 - p.1, r.2 - p.2)

def lineY (p q : Pt2) (x : ℝ) : ℝ := p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (x - p.1)

def dy2 (p q r : Pt2) : ℝ := r.2 - lineY p q r.1

def mid2Pt (p q : Pt2) : Pt2 := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

lemma side2_eq_mul_dy2 (p q r : Pt2) (hpq : p.1 ≠ q.1) :
    side2 p q r = (q.1 - p.1) * dy2 p q r := by
  have h : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  unfold side2 det2 dy2 lineY
  field_simp [h]
  ring

lemma dy2_mid2Pt (p q a b : Pt2) :
    dy2 p q (mid2Pt a b) = (dy2 p q a + dy2 p q b) / 2 := by
  unfold dy2 mid2Pt lineY
  ring

lemma lineY_shift_bound {p q p' q' : Pt2} {L dp dq B x : ℝ}
    (hL : 0 < L) (hx : L ≤ |q.1 - p.1|)
    (hp1 : p'.1 = p.1) (hq1 : q'.1 = q.1)
    (hp2 : |p'.2 - p.2| ≤ dp) (hq2 : |q'.2 - q.2| ≤ dq)
    (hxB : |x - p.1| ≤ B) :
    |lineY p' q' x - lineY p q x| ≤ dp + (B / L) * (dp + dq) := by
  have hdp0 : 0 ≤ dp := (abs_nonneg _).trans hp2
  have hdq0 : 0 ≤ dq := (abs_nonneg _).trans hq2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hxB
  have hdx : q.1 - p.1 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hx
    linarith
  have hlin : lineY p' q' x - lineY p q x =
      (p'.2 - p.2) + (((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)) * (x - p.1) := by
    unfold lineY
    rw [hp1, hq1]
    field_simp [hdx]
    ring
  rw [hlin]
  have hnum : |(q'.2 - q.2) - (p'.2 - p.2)| ≤ dp + dq := by
    calc |(q'.2 - q.2) - (p'.2 - p.2)|
        ≤ |q'.2 - q.2| + |p'.2 - p.2| := abs_sub _ _
      _ ≤ dq + dp := add_le_add hq2 hp2
      _ = dp + dq := add_comm _ _
  have hdiv : |((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)| ≤ (dp + dq) / L := by
    rw [abs_div]
    calc |(q'.2 - q.2) - (p'.2 - p.2)| / |q.1 - p.1|
        ≤ (dp + dq) / |q.1 - p.1| := by gcongr
      _ ≤ (dp + dq) / L := by gcongr
  have hmul : |(((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)) * (x - p.1)| ≤
      (B / L) * (dp + dq) := by
    rw [abs_mul]
    calc |((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)| * |x - p.1|
        ≤ ((dp + dq) / L) * B := by gcongr
      _ = (B / L) * (dp + dq) := by ring
  calc |(p'.2 - p.2) + (((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)) * (x - p.1)|
      ≤ |p'.2 - p.2| + |(((q'.2 - q.2) - (p'.2 - p.2)) / (q.1 - p.1)) * (x - p.1)| :=
        abs_add_le _ _
    _ ≤ dp + (B / L) * (dp + dq) := add_le_add hp2 hmul

def kStep (i : ℕ) : ℕ := 4 * 2 ^ i

lemma kStep_even (i : ℕ) : Even (kStep i) := by
  refine ⟨2 * 2 ^ i, ?_⟩
  unfold kStep
  ring

lemma kStep_pos (i : ℕ) : 0 < kStep i := by
  unfold kStep
  positivity

def epsStep (o r : ℕ) : ℝ := ((1 / 2 : ℝ) ^ (8 * o + 40)) ^ r

lemma epsStep_pos (o r : ℕ) : 0 < epsStep o r := by
  unfold epsStep
  positivity

lemma epsStep_succ (o r : ℕ) :
    epsStep o (r + 1) = epsStep o r / (2 : ℝ) ^ (8 * o + 40) := by
  unfold epsStep
  rw [pow_succ, one_div, inv_pow]
  ring

def E : ℕ → Type
  | 0 => Unit
  | r + 1 => E r × (Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1))

instance decidableEqE : (r : ℕ) → DecidableEq (E r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r + 1 =>
      letI := decidableEqE r
      inferInstanceAs (DecidableEq
        (E r × (Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1))))

instance fintypeE : (r : ℕ) → Fintype (E r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
      letI := fintypeE r
      inferInstanceAs (Fintype
        (E r × (Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1))))

structure VertData where
  T : Type
  isB : T → Bool
  deq : DecidableEq T
  ft : Fintype T

@[reducible] def stepVertData (D : VertData) (Er : Type) [DecidableEq Er] [Fintype Er]
    (k : ℕ) : VertData :=
  letI := D.deq
  letI := D.ft
  { T := (Σ v : D.T, Fin (if D.isB v then k + 1 else k)) ⊕ Er
    isB := fun x => match x with | Sum.inl _ => false | Sum.inr _ => true
    deq := inferInstance
    ft := inferInstance }

@[reducible] def vData : ℕ → VertData
  | 0 =>
      { T := Bool
        isB := id
        deq := inferInstance
        ft := inferInstance }
  | r + 1 => stepVertData (vData r) (E r) (kStep (r + 1))

abbrev V (r : ℕ) : Type := (vData r).T

@[reducible] def isBold (r : ℕ) (v : V r) : Bool := (vData r).isB v

instance decEqV (r : ℕ) : DecidableEq (V r) := (vData r).deq
instance fintypeV (r : ℕ) : Fintype (V r) := (vData r).ft

@[reducible] def cntV (r : ℕ) (v : V r) : ℕ :=
  if isBold r v then kStep (r + 1) + 1 else kStep (r + 1)

def boldEnd : (r : ℕ) → E r → V r
  | 0, _ => true
  | _ + 1, (e, _) => Sum.inr e

lemma isBold_boldEnd : (r : ℕ) → (e : E r) → isBold r (boldEnd r e) = true
  | 0, _ => rfl
  | _ + 1, (_, _) => rfl

def plainEndSub : (r : ℕ) → { f : E r → V r // ∀ e, isBold r (f e) = false }
  | 0 => ⟨fun _ => false, fun _ => rfl⟩
  | r + 1 =>
      let prev := plainEndSub r
      ⟨fun
        | (e, Sum.inl j) =>
            Sum.inl ⟨prev.1 e, j.cast (by
              have hb := prev.2 e
              change kStep (r + 1) = cntV r (prev.1 e)
              unfold cntV
              rw [hb]
              rfl)⟩
        | (e, Sum.inr j) =>
            Sum.inl ⟨boldEnd r e, j.cast (by
              have hb := isBold_boldEnd r e
              change kStep (r + 1) + 1 = cntV r (boldEnd r e)
              unfold cntV
              rw [hb]
              rfl)⟩,
        fun | (_, Sum.inl _) => rfl | (_, Sum.inr _) => rfl⟩

def plainEnd (r : ℕ) (e : E r) : V r := (plainEndSub r).1 e

lemma isBold_plainEnd (r : ℕ) (e : E r) : isBold r (plainEnd r e) = false :=
  (plainEndSub r).2 e

lemma cntV_plainEnd (r : ℕ) (e : E r) : cntV r (plainEnd r e) = kStep (r + 1) := by
  unfold cntV
  rw [isBold_plainEnd]
  rfl

lemma cntV_boldEnd (r : ℕ) (e : E r) : cntV r (boldEnd r e) = kStep (r + 1) + 1 := by
  unfold cntV
  rw [isBold_boldEnd]
  rfl

def pos2 (o : ℕ) : (r : ℕ) → V r → Pt2
  | 0, b => cond b (1, 0) (-1, 0)
  | r + 1, Sum.inl ⟨v, j⟩ =>
      let p := pos2 o r v
      let off : ℝ := (2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)) * epsStep o (r + 1)
      (p.1, p.2 + off)
  | r + 1, Sum.inr e =>
      mid2Pt (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e))

def mid2 (o r : ℕ) (e : E r) : Pt2 :=
  mid2Pt (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e))

lemma pos2_plain_inl (o r : ℕ) (e : E r) (j : Fin (kStep (r + 1))) :
    pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j)) =
      ((pos2 o r (plainEnd r e)).1,
        (pos2 o r (plainEnd r e)).2 +
          (2 * (j.1 : ℝ) - ((kStep (r + 1) : ℝ) - 1)) * epsStep o (r + 1)) := by
  have hcnt := cntV_plainEnd r e
  change ((pos2 o r (plainEnd r e)).1,
    (pos2 o r (plainEnd r e)).2 +
      (2 * ((j.cast hcnt.symm : Fin (cntV r (plainEnd r e))).1 : ℝ) -
        ((cntV r (plainEnd r e) : ℝ) - 1)) * epsStep o (r + 1)) = _
  rw [Fin.val_cast, hcnt]

lemma pos2_plain_inr (o r : ℕ) (e : E r) (j : Fin (kStep (r + 1) + 1)) :
    pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j)) =
      ((pos2 o r (boldEnd r e)).1,
        (pos2 o r (boldEnd r e)).2 +
          (2 * (j.1 : ℝ) - (kStep (r + 1) : ℝ)) * epsStep o (r + 1)) := by
  have hcnt := cntV_boldEnd r e
  change ((pos2 o r (boldEnd r e)).1,
    (pos2 o r (boldEnd r e)).2 +
      (2 * ((j.cast hcnt.symm : Fin (cntV r (boldEnd r e))).1 : ℝ) -
        ((cntV r (boldEnd r e) : ℝ) - 1)) * epsStep o (r + 1)) = _
  rw [Fin.val_cast, hcnt]
  push_cast
  ring_nf

lemma pos2_succ_inl (o r : ℕ) (v : V r) (j : Fin (cntV r v)) :
    pos2 o (r + 1) (Sum.inl ⟨v, j⟩) =
      ((pos2 o r v).1,
        (pos2 o r v).2 + (2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)) * epsStep o (r + 1)) :=
  rfl

lemma pos2_succ_inr (o r : ℕ) (e : E r) :
    pos2 o (r + 1) (Sum.inr e) = mid2 o r e :=
  rfl

lemma abs_pos2_fst (o r : ℕ) (v : V r) : |(pos2 o r v).1| ≤ 1 := by
  induction r with
  | zero =>
      cases v <;> norm_num [pos2]
  | succ r ih =>
      rcases v with ⟨v, j⟩ | e
      · exact ih v
      · change |((pos2 o r (plainEnd r e)).1 + (pos2 o r (boldEnd r e)).1) / 2| ≤ 1
        have h1 := ih (plainEnd r e)
        have h2 := ih (boldEnd r e)
        rw [abs_div, abs_two]
        linarith [abs_add_le (pos2 o r (plainEnd r e)).1 (pos2 o r (boldEnd r e)).1]

lemma pos2_x_diff_edge (o r : ℕ) (e : E r) :
    |(pos2 o r (boldEnd r e)).1 - (pos2 o r (plainEnd r e)).1| = 2 / (2 : ℝ) ^ r := by
  induction r with
  | zero =>
      norm_num [pos2, boldEnd, plainEnd, plainEndSub]
  | succ r ih =>
      rcases e with ⟨e, (j | j)⟩
      · have h : (pos2 o (r + 1) (boldEnd (r + 1) (e, Sum.inl j))).1 -
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))).1 =
            ((pos2 o r (boldEnd r e)).1 - (pos2 o r (plainEnd r e)).1) / 2 := by
          simp [pos2, boldEnd, plainEnd, plainEndSub, mid2Pt]
          ring
        rw [h, abs_div, abs_two, ih e, pow_succ]
        ring
      · have h : (pos2 o (r + 1) (boldEnd (r + 1) (e, Sum.inr j))).1 -
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))).1 =
            ((pos2 o r (plainEnd r e)).1 - (pos2 o r (boldEnd r e)).1) / 2 := by
          simp [pos2, boldEnd, plainEnd, plainEndSub, mid2Pt]
          ring
        rw [h, abs_div, abs_two, abs_sub_comm, ih e, pow_succ]
        ring

lemma pos2_x_ne_edge (o r : ℕ) (e : E r) :
    (pos2 o r (plainEnd r e)).1 ≠ (pos2 o r (boldEnd r e)).1 := by
  have h := pos2_x_diff_edge o r e
  intro h0
  rw [← h0, sub_self, abs_zero] at h
  have hpos : (0 : ℝ) < 2 / (2 : ℝ) ^ r := by positivity
  linarith

lemma lineY_mid_left {p q : Pt2} (hpq : p.1 ≠ q.1) (x : ℝ) :
    lineY p (mid2Pt p q) x = lineY p q x := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : (p.1 + q.1) / 2 - p.1 = (q.1 - p.1) / 2 := by ring
  unfold lineY mid2Pt
  dsimp only
  rw [h2]
  field_simp [h1]
  ring

lemma lineY_mid_right {p q : Pt2} (hpq : p.1 ≠ q.1) (x : ℝ) :
    lineY q (mid2Pt p q) x = lineY p q x := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  have h2 : (p.1 + q.1) / 2 - q.1 = -(q.1 - p.1) / 2 := by ring
  unfold lineY mid2Pt
  dsimp only
  rw [h2]
  field_simp [h1]
  ring

lemma dy2_self_left (p q : Pt2) : dy2 p q p = 0 := by
  unfold dy2 lineY
  ring

lemma dy2_self_right (p q : Pt2) (hpq : p.1 ≠ q.1) : dy2 p q q = 0 := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  unfold dy2 lineY
  field_simp [h1]
  ring

lemma dy2_mid_self (p q : Pt2) (hpq : p.1 ≠ q.1) : dy2 p q (mid2Pt p q) = 0 := by
  rw [dy2_mid2Pt, dy2_self_left p q, dy2_self_right p q hpq]
  ring

lemma offset_abs_le (o r : ℕ) (v : V r) (j : Fin (cntV r v)) :
    |(2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)) * epsStep o (r + 1)| ≤
      (kStep (r + 1) : ℝ) * epsStep o (r + 1) := by
  have heps : 0 ≤ epsStep o (r + 1) := (epsStep_pos o (r + 1)).le
  rw [abs_mul, abs_of_nonneg heps]
  have hcnt : (cntV r v : ℝ) ≤ (kStep (r + 1) : ℝ) + 1 := by
    unfold cntV
    cases isBold r v <;> simp
  have hj : (j.1 : ℝ) ≤ (cntV r v : ℝ) - 1 := by
    have hlt : j.1 + 1 ≤ cntV r v := j.2
    have hle : (j.1 : ℝ) + 1 ≤ (cntV r v : ℝ) := by exact_mod_cast hlt
    linarith
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have habs : |2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)| ≤ (kStep (r + 1) : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_mul_of_nonneg_right habs heps

lemma kStep_le_pow (i o : ℕ) (hi : i ≤ o) : (kStep i : ℝ) ≤ (2 : ℝ) ^ (o + 2) := by
  unfold kStep
  push_cast
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ o :=
    pow_le_pow_right₀ (by norm_num) hi
  calc (4 : ℝ) * (2 : ℝ) ^ i ≤ 4 * (2 : ℝ) ^ o := by linarith
    _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ o := by norm_num
    _ = (2 : ℝ) ^ (o + 2) := by rw [← pow_add]; ring_nf

lemma dy2_edge_shift_bound {o r : ℕ} (hro : r < o) (e : E r)
    (c : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) (w : Pt2) (hw : |w.1| ≤ 1) :
    |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c))) w -
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) w| ≤
      (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := by
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let q1 := mid2Pt p0 q0
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have hdx0 : |q0.1 - p0.1| = 2 / (2 : ℝ) ^ r := pos2_x_diff_edge o r e
  have hr1 : r + 1 ≤ o := hro
  have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ o :=
    pow_le_pow_right₀ (by norm_num) hr1
  have hL_pos : (0 : ℝ) < 2 / (2 : ℝ) ^ o := by positivity
  have hk_le : (kStep (r + 1) : ℝ) ≤ (2 : ℝ) ^ (o + 2) := kStep_le_pow (r + 1) o hr1
  have hbold1 : pos2 o (r + 1) (boldEnd (r + 1) (e, c)) = q1 := rfl
  rw [hbold1]
  have hdiff_sub : ∀ (p1 anc : Pt2), anc.1 ≠ q1.1 →
      |q1.1 - anc.1| = 2 / (2 : ℝ) ^ (r + 1) → |anc.1| ≤ 1 →
      p1.1 = anc.1 → |p1.2 - anc.2| ≤ (kStep (r + 1) : ℝ) * epsStep o (r + 1) →
      dy2 anc q1 w = dy2 p0 q0 w →
      |dy2 p1 q1 w - dy2 p0 q0 w| ≤ (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := by
    intro p1 anc hanc hdx1 hanc1 hp1x hp1y hdy_anc
    have hL : 2 / (2 : ℝ) ^ o ≤ |q1.1 - anc.1| := by
      rw [hdx1]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
    have hB : |w.1 - anc.1| ≤ 2 := by
      calc |w.1 - anc.1| ≤ |w.1| + |anc.1| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hw hanc1
        _ = 2 := by norm_num
    have hq12 : |q1.2 - q1.2| ≤ (0 : ℝ) := by simp
    have hsh := lineY_shift_bound (x := w.1) hL_pos hL hp1x rfl hp1y hq12 hB
    have hrew : dy2 p1 q1 w - dy2 p0 q0 w = -(lineY p1 q1 w.1 - lineY anc q1 w.1) := by
      rw [← hdy_anc]
      unfold dy2
      ring
    rw [hrew, abs_neg]
    have hBdiv : (2 : ℝ) / (2 / (2 : ℝ) ^ o) = (2 : ℝ) ^ o := by
      field_simp
    have hcalc : (kStep (r + 1) : ℝ) * epsStep o (r + 1) +
        (2 / (2 / (2 : ℝ) ^ o)) * ((kStep (r + 1) : ℝ) * epsStep o (r + 1) + 0) ≤
        (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := by
      rw [hBdiv, add_zero]
      have hheps : 0 ≤ epsStep o (r + 1) := (epsStep_pos o (r + 1)).le
      have hcoeff : (1 + (2 : ℝ) ^ o) * (kStep (r + 1) : ℝ) ≤ (2 : ℝ) ^ (2 * o + 5) := by
        have h1o : (1 : ℝ) + (2 : ℝ) ^ o ≤ (2 : ℝ) ^ (o + 1) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ o := one_le_pow₀ (by norm_num)
          rw [pow_succ']
          linarith
        calc (1 + (2 : ℝ) ^ o) * (kStep (r + 1) : ℝ)
            ≤ (2 : ℝ) ^ (o + 1) * (2 : ℝ) ^ (o + 2) :=
              mul_le_mul h1o hk_le (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (2 * o + 3) := by rw [← pow_add]; ring_nf
          _ ≤ (2 : ℝ) ^ (2 * o + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (kStep (r + 1) : ℝ) * epsStep o (r + 1) +
            (2 : ℝ) ^ o * ((kStep (r + 1) : ℝ) * epsStep o (r + 1))
          = ((1 + (2 : ℝ) ^ o) * (kStep (r + 1) : ℝ)) * epsStep o (r + 1) := by ring
        _ ≤ (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) :=
            mul_le_mul_of_nonneg_right hcoeff hheps
    exact hsh.trans hcalc
  rcases c with j | j
  · refine hdiff_sub _ p0 ?_ ?_ (abs_pos2_fst o r (plainEnd r e)) ?_ ?_ ?_
    · intro h0
      apply hpq
      change p0.1 = (p0.1 + q0.1) / 2 at h0
      linarith
    · change |(p0.1 + q0.1) / 2 - p0.1| = 2 / (2 : ℝ) ^ (r + 1)
      have hm : (p0.1 + q0.1) / 2 - p0.1 = (q0.1 - p0.1) / 2 := by ring
      rw [hm, abs_div, abs_two, hdx0, pow_succ]
      ring
    · rw [pos2_plain_inl]
    · rw [pos2_plain_inl]
      have hsub : (p0.2 + (2 * (j.1 : ℝ) - ((kStep (r + 1) : ℝ) - 1)) * epsStep o (r + 1)) -
          p0.2 = (2 * ((j.cast (cntV_plainEnd r e).symm : Fin (cntV r (plainEnd r e))).1 : ℝ) -
            ((cntV r (plainEnd r e) : ℝ) - 1)) * epsStep o (r + 1) := by
        rw [Fin.val_cast, cntV_plainEnd]
        ring
      rw [hsub]
      exact offset_abs_le o r (plainEnd r e) _
    · unfold dy2
      rw [lineY_mid_left hpq]
  · refine hdiff_sub _ q0 ?_ ?_ (abs_pos2_fst o r (boldEnd r e)) ?_ ?_ ?_
    · intro h0
      apply hpq
      change q0.1 = (p0.1 + q0.1) / 2 at h0
      linarith
    · change |(p0.1 + q0.1) / 2 - q0.1| = 2 / (2 : ℝ) ^ (r + 1)
      have hm : (p0.1 + q0.1) / 2 - q0.1 = -((q0.1 - p0.1) / 2) := by ring
      rw [hm, abs_neg, abs_div, abs_two, hdx0, pow_succ]
      ring
    · rw [pos2_plain_inr]
    · rw [pos2_plain_inr]
      have hsub : (q0.2 + (2 * (j.1 : ℝ) - (kStep (r + 1) : ℝ)) * epsStep o (r + 1)) -
          q0.2 = (2 * ((j.cast (cntV_boldEnd r e).symm : Fin (cntV r (boldEnd r e))).1 : ℝ) -
            ((cntV r (boldEnd r e) : ℝ) - 1)) * epsStep o (r + 1) := by
        rw [Fin.val_cast, cntV_boldEnd]
        push_cast
        ring
      rw [hsub]
      exact offset_abs_le o r (boldEnd r e) _
    · unfold dy2
      rw [lineY_mid_right hpq]

lemma dy2_local_same_left {p0 q0 : Pt2} (hpq : p0.1 ≠ q0.1) (dp dw : ℝ) :
    dy2 (p0.1, p0.2 + dp) (mid2Pt p0 q0) (p0.1, p0.2 + dw) = dw - dp := by
  have hdx : (p0.1 + q0.1) / 2 - p0.1 ≠ 0 := by
    intro h0
    apply hpq
    linarith
  unfold dy2 lineY mid2Pt
  dsimp only
  field_simp [hdx]
  ring

lemma dy2_local_opp_left {p0 q0 : Pt2} (hpq : p0.1 ≠ q0.1) (dp dw : ℝ) :
    dy2 (p0.1, p0.2 + dp) (mid2Pt p0 q0) (q0.1, q0.2 + dw) = dw + dp := by
  have hdx : (p0.1 + q0.1) / 2 - p0.1 ≠ 0 := by
    intro h0
    apply hpq
    linarith
  have hm : (p0.1 + q0.1) / 2 - p0.1 = (q0.1 - p0.1) / 2 := by ring
  unfold dy2 lineY mid2Pt
  dsimp only
  rw [hm]
  have hdx2 : q0.1 - p0.1 ≠ 0 := sub_ne_zero.mpr hpq.symm
  field_simp [hdx2]
  ring

lemma dy2_local_same_right {p0 q0 : Pt2} (hpq : p0.1 ≠ q0.1) (dp dw : ℝ) :
    dy2 (q0.1, q0.2 + dp) (mid2Pt p0 q0) (q0.1, q0.2 + dw) = dw - dp := by
  have hm : mid2Pt p0 q0 = mid2Pt q0 p0 := by
    unfold mid2Pt
    ext <;> ring
  rw [hm]
  exact dy2_local_same_left hpq.symm dp dw

lemma dy2_local_opp_right {p0 q0 : Pt2} (hpq : p0.1 ≠ q0.1) (dp dw : ℝ) :
    dy2 (q0.1, q0.2 + dp) (mid2Pt p0 q0) (p0.1, p0.2 + dw) = dw + dp := by
  have hm : mid2Pt p0 q0 = mid2Pt q0 p0 := by
    unfold mid2Pt
    ext <;> ring
  rw [hm]
  exact dy2_local_opp_left hpq.symm dp dw

lemma int_odd_abs_ge_one (z : ℤ) : (1 : ℝ) ≤ |2 * (z : ℝ) + 1| := by
  by_cases hz : (0 : ℤ) ≤ z
  · have h1 : (1 : ℝ) ≤ 2 * (z : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    rw [abs_of_nonneg (by linarith)]
    exact h1
  · have hz1 : z ≤ -1 := by omega
    have h1 : (1 : ℝ) ≤ -(2 * (z : ℝ) + 1) := by
      have : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
      linarith
    rw [abs_of_neg (by linarith)]
    exact h1

lemma nat_ne_abs_sub_ge_one {a b : ℕ} (hab : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma dy2_local_child_sep {o r : ℕ} (e : E r)
    (c c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) (hc : c' ≠ c) :
    epsStep o (r + 1) ≤
      |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (plainEnd (r + 1) (e, c')))| := by
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let k := kStep (r + 1)
  let eps := epsStep o (r + 1)
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have heps : 0 < eps := epsStep_pos o (r + 1)
  have hbold : pos2 o (r + 1) (boldEnd (r + 1) (e, c)) = mid2Pt p0 q0 := rfl
  rw [hbold]
  have hpl_inl : ∀ j : Fin k, pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j)) =
      (p0.1, p0.2 + (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps) :=
    fun j => pos2_plain_inl o r e j
  have hpl_inr : ∀ j : Fin (k + 1), pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j)) =
      (q0.1, q0.2 + (2 * (j.1 : ℝ) - (k : ℝ)) * eps) :=
    fun j => pos2_plain_inr o r e j
  rcases c with j | j <;> rcases c' with j' | j'
  · rw [hpl_inl j, hpl_inl j', dy2_local_same_left hpq]
    have hj : j'.1 ≠ j.1 := fun h => hc (congrArg Sum.inl (Fin.ext h))
    have h1 := nat_ne_abs_sub_ge_one hj
    have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps -
        (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
      ring
    rw [hrew, abs_mul, abs_mul, abs_two, abs_of_pos heps]
    nlinarith
  · rw [hpl_inl j, hpl_inr j', dy2_local_opp_left hpq]
    have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps +
        (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps =
        (2 * (((j'.1 : ℤ) + (j.1 : ℤ) - (k : ℤ) : ℤ) : ℝ) + 1) * eps := by
      push_cast
      ring
    rw [hrew, abs_mul, abs_of_pos heps]
    have h1 := int_odd_abs_ge_one ((j'.1 : ℤ) + (j.1 : ℤ) - (k : ℤ))
    nlinarith
  · rw [hpl_inr j, hpl_inl j', dy2_local_opp_right hpq]
    have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps +
        (2 * (j.1 : ℝ) - (k : ℝ)) * eps =
        (2 * (((j'.1 : ℤ) + (j.1 : ℤ) - (k : ℤ) : ℤ) : ℝ) + 1) * eps := by
      push_cast
      ring
    rw [hrew, abs_mul, abs_of_pos heps]
    have h1 := int_odd_abs_ge_one ((j'.1 : ℤ) + (j.1 : ℤ) - (k : ℤ))
    nlinarith
  · rw [hpl_inr j, hpl_inr j', dy2_local_same_right hpq]
    have hj : j'.1 ≠ j.1 := fun h => hc (congrArg Sum.inr (Fin.ext h))
    have h1 := nat_ne_abs_sub_ge_one hj
    have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps -
        (2 * (j.1 : ℝ) - (k : ℝ)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
      ring
    rw [hrew, abs_mul, abs_mul, abs_two, abs_of_pos heps]
    nlinarith

lemma card_fin_lt (k a : ℕ) :
    (Finset.univ.filter fun x : Fin k => x.1 < a).card = min k a := by
  rw [← Finset.card_range (min k a)]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_range.mpr (lt_min x.2 hx)
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro y hy
    have hlt := Finset.mem_range.mp hy
    refine ⟨⟨y, hlt.trans_le (min_le_left _ _)⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlt.trans_le (min_le_right _ _)

lemma card_fin_ge (k a : ℕ) :
    (Finset.univ.filter fun x : Fin k => a ≤ x.1).card = k - min k a := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun x : Fin k => x.1 < a)
  rw [Finset.card_univ, Fintype.card_fin, card_fin_lt] at hsum
  have hnot : (Finset.univ.filter fun x : Fin k => ¬x.1 < a) =
      (Finset.univ.filter fun x : Fin k => a ≤ x.1) := by
    ext x
    simp [not_lt]
  rw [hnot] at hsum
  omega

lemma card_fin_gt {k a : ℕ} (ha : a < k) :
    (Finset.univ.filter fun x : Fin k => a < x.1).card = k - 1 - a := by
  have heq : (Finset.univ.filter fun x : Fin k => a < x.1) =
      (Finset.univ.filter fun x : Fin k => a + 1 ≤ x.1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq, card_fin_ge]
  omega

lemma card_sum_filter {A B : Type*} [Fintype A] [Fintype B]
    (P : A ⊕ B → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a : A => P (Sum.inl a)).card +
      (Finset.univ.filter fun b : B => P (Sum.inr b)).card := by
  classical
  have h : (Finset.univ.filter P) =
      (Finset.univ.filter fun a : A => P (Sum.inl a)).map Function.Embedding.inl ∪
      (Finset.univ.filter fun b : B => P (Sum.inr b)).map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  rw [h, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, h0⟩
  exact Sum.inl_ne_inr h0.symm

lemma dy2_local_child_bal {o r : ℕ} (e : E r)
    (c : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) :
    (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
      0 < dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (plainEnd (r + 1) (e, c')))).card = kStep (r + 1) ∧
    (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
      dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (plainEnd (r + 1) (e, c'))) < 0).card = kStep (r + 1) := by
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let k := kStep (r + 1)
  let eps := epsStep o (r + 1)
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have heps : 0 < eps := epsStep_pos o (r + 1)
  have hbold : pos2 o (r + 1) (boldEnd (r + 1) (e, c)) = mid2Pt p0 q0 := rfl
  rw [hbold]
  have hpl_inl : ∀ j : Fin k, pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j)) =
      (p0.1, p0.2 + (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps) :=
    fun j => pos2_plain_inl o r e j
  have hpl_inr : ∀ j : Fin (k + 1), pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j)) =
      (q0.1, q0.2 + (2 * (j.1 : ℝ) - (k : ℝ)) * eps) :=
    fun j => pos2_plain_inr o r e j
  have hpos_same : ∀ (a b : ℕ), 0 < 2 * ((a : ℝ) - (b : ℝ)) * eps ↔ b < a := by
    intro a b
    rw [mul_pos_iff_of_pos_right heps]
    constructor
    · intro h
      have h1 : (b : ℝ) < (a : ℝ) := by linarith
      exact_mod_cast h1
    · intro h
      have h1 : (b : ℝ) < (a : ℝ) := by exact_mod_cast h
      linarith
  have hneg_same : ∀ (a b : ℕ), 2 * ((a : ℝ) - (b : ℝ)) * eps < 0 ↔ a < b := by
    intro a b
    have hmul : 2 * ((a : ℝ) - (b : ℝ)) * eps < 0 ↔ (a : ℝ) < (b : ℝ) :=
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [hmul]
    exact Nat.cast_lt
  have hpos_odd : ∀ (a b : ℕ),
      0 < (2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1) * eps ↔ k - b ≤ a := by
    intro a b
    have hmul : 0 < (2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1) * eps ↔
        0 < 2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1 :=
      mul_pos_iff_of_pos_right heps
    rw [hmul]
    constructor
    · intro h
      by_contra hlt
      have hre : (a : ℝ) + (b : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (show a + b + 1 ≤ k by omega)
      linarith
    · intro h
      have hre : (k : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
        exact_mod_cast (show k ≤ a + b by omega)
      linarith
  have hneg_odd : ∀ (a b : ℕ),
      (2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1) * eps < 0 ↔ a < k - b := by
    intro a b
    have hmul : (2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1) * eps < 0 ↔
        2 * ((a : ℝ) + (b : ℝ) - (k : ℝ)) + 1 < 0 :=
      ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    rw [hmul]
    constructor
    · intro h
      by_contra hge
      have hre : (k : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
        exact_mod_cast (show k ≤ a + b by omega)
      linarith
    · intro h
      have hre : (a : ℝ) + (b : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (show a + b + 1 ≤ k by omega)
      linarith
  rcases c with j | j
  · constructor
    · rw [card_sum_filter]
      have hl : (Finset.univ.filter fun j' : Fin k => 0 < dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j')))).card = k - 1 - j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin k => 0 < dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j')))) =
            Finset.univ.filter fun j' : Fin k => j.1 < j'.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inl j, hpl_inl j',
            dy2_local_same_left hpq]
          have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps -
              (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
            ring
          rw [hrew, hpos_same]
        rw [hf, card_fin_gt j.2]
      have hr : (Finset.univ.filter fun j' : Fin (k + 1) => 0 < dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j')))).card = j.1 + 1 := by
        have hf : (Finset.univ.filter fun j' : Fin (k + 1) => 0 < dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j')))) =
            Finset.univ.filter fun j' : Fin (k + 1) => k - j.1 ≤ j'.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inl j, hpl_inr j',
            dy2_local_opp_left hpq]
          have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps +
              (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps =
              (2 * ((j'.1 : ℝ) + (j.1 : ℝ) - (k : ℝ)) + 1) * eps := by
            ring
          rw [hrew, hpos_odd]
        rw [hf, card_fin_ge]
        omega
      rw [hl, hr]
      omega
    · rw [card_sum_filter]
      have hl : (Finset.univ.filter fun j' : Fin k => dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j'))) < 0).card = j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin k => dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j'))) < 0) =
            Finset.univ.filter fun j' : Fin k => j'.1 < j.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inl j, hpl_inl j',
            dy2_local_same_left hpq]
          have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps -
              (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
            ring
          rw [hrew, hneg_same]
        rw [hf, card_fin_lt]
        omega
      have hr : (Finset.univ.filter fun j' : Fin (k + 1) => dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j'))) < 0).card = k - j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin (k + 1) => dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j'))) < 0) =
            Finset.univ.filter fun j' : Fin (k + 1) => j'.1 < k - j.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inl j, hpl_inr j',
            dy2_local_opp_left hpq]
          have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps +
              (2 * (j.1 : ℝ) - ((k : ℝ) - 1)) * eps =
              (2 * ((j'.1 : ℝ) + (j.1 : ℝ) - (k : ℝ)) + 1) * eps := by
            ring
          rw [hrew, hneg_odd]
        rw [hf, card_fin_lt]
        omega
      rw [hl, hr]
      omega
  · constructor
    · rw [card_sum_filter]
      have hl : (Finset.univ.filter fun j' : Fin k => 0 < dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j')))).card = j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin k => 0 < dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j')))) =
            Finset.univ.filter fun j' : Fin k => k - j.1 ≤ j'.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inr j, hpl_inl j',
            dy2_local_opp_right hpq]
          have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps +
              (2 * (j.1 : ℝ) - (k : ℝ)) * eps =
              (2 * ((j'.1 : ℝ) + (j.1 : ℝ) - (k : ℝ)) + 1) * eps := by
            ring
          rw [hrew, hpos_odd]
        rw [hf, card_fin_ge]
        omega
      have hr : (Finset.univ.filter fun j' : Fin (k + 1) => 0 < dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j')))).card = k - j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin (k + 1) => 0 < dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j')))) =
            Finset.univ.filter fun j' : Fin (k + 1) => j.1 < j'.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inr j, hpl_inr j',
            dy2_local_same_right hpq]
          have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps -
              (2 * (j.1 : ℝ) - (k : ℝ)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
            ring
          rw [hrew, hpos_same]
        rw [hf, card_fin_gt j.2]
        omega
      rw [hl, hr]
      omega
    · rw [card_sum_filter]
      have hl : (Finset.univ.filter fun j' : Fin k => dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j'))) < 0).card = k - j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin k => dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inl j'))) < 0) =
            Finset.univ.filter fun j' : Fin k => j'.1 < k - j.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inr j, hpl_inl j',
            dy2_local_opp_right hpq]
          have hrew : (2 * (j'.1 : ℝ) - ((k : ℝ) - 1)) * eps +
              (2 * (j.1 : ℝ) - (k : ℝ)) * eps =
              (2 * ((j'.1 : ℝ) + (j.1 : ℝ) - (k : ℝ)) + 1) * eps := by
            ring
          rw [hrew, hneg_odd]
        rw [hf, card_fin_lt]
        omega
      have hr : (Finset.univ.filter fun j' : Fin (k + 1) => dy2
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
          (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j'))) < 0).card = j.1 := by
        have hf : (Finset.univ.filter fun j' : Fin (k + 1) => dy2
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j))) (mid2Pt p0 q0)
            (pos2 o (r + 1) (plainEnd (r + 1) (e, Sum.inr j'))) < 0) =
            Finset.univ.filter fun j' : Fin (k + 1) => j'.1 < j.1 := by
          ext j'
          rw [Finset.mem_filter, Finset.mem_filter, hpl_inr j, hpl_inr j',
            dy2_local_same_right hpq]
          have hrew : (2 * (j'.1 : ℝ) - (k : ℝ)) * eps -
              (2 * (j.1 : ℝ) - (k : ℝ)) * eps = 2 * ((j'.1 : ℝ) - (j.1 : ℝ)) * eps := by
            ring
          rw [hrew, hneg_same]
        rw [hf, card_fin_lt]
        omega
      rw [hl, hr]
      omega

lemma plainEnd_ne_boldEnd (r : ℕ) (e : E r) : plainEnd r e ≠ boldEnd r e := by
  intro h
  have h1 := isBold_plainEnd r e
  have h2 := isBold_boldEnd r e
  rw [h, h2] at h1
  contradiction

lemma epsStep_budget {o r : ℕ} (_hro : r < o) :
    (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) ≤ epsStep o r / (2 : ℝ) ^ (4 * o + 10) ∧
    (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) + epsStep o (r + 1) ≤
      (1 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) := by
  have heps : 0 < epsStep o r := epsStep_pos o r
  rw [epsStep_succ]
  constructor
  · have hdiv : (2 : ℝ) ^ (2 * o + 6) / (2 : ℝ) ^ (8 * o + 40) ≤
        1 / (2 : ℝ) ^ (4 * o + 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ (2 * o + 6) * (epsStep o r / (2 : ℝ) ^ (8 * o + 40))
        = epsStep o r * ((2 : ℝ) ^ (2 * o + 6) / (2 : ℝ) ^ (8 * o + 40)) := by ring
      _ ≤ epsStep o r * (1 / (2 : ℝ) ^ (4 * o + 10)) :=
          mul_le_mul_of_nonneg_left hdiv heps.le
      _ = epsStep o r / (2 : ℝ) ^ (4 * o + 10) := by ring
  · have h4o : (4 : ℝ) ^ o = (2 : ℝ) ^ (2 * o) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul]
    rw [h4o]
    have hcoeff : ((2 : ℝ) ^ (2 * o + 6) + 1) * (2 : ℝ) ^ (2 * o + 3) ≤
        (2 : ℝ) ^ (8 * o + 40) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * o + 6) := one_le_pow₀ (by norm_num)
      calc ((2 : ℝ) ^ (2 * o + 6) + 1) * (2 : ℝ) ^ (2 * o + 3)
          ≤ (2 * (2 : ℝ) ^ (2 * o + 6)) * (2 : ℝ) ^ (2 * o + 3) := by gcongr; linarith
        _ = ((2 : ℝ) ^ 1 * (2 : ℝ) ^ (2 * o + 6)) * (2 : ℝ) ^ (2 * o + 3) := by rw [pow_one]
        _ = (2 : ℝ) ^ (4 * o + 10) := by
            rw [← pow_add, ← pow_add]
            ring_nf
        _ ≤ (2 : ℝ) ^ (8 * o + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : ((2 : ℝ) ^ (2 * o + 6) + 1) / (2 : ℝ) ^ (8 * o + 40) ≤
        (1 / 8 : ℝ) / (2 : ℝ) ^ (2 * o) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((2 : ℝ) ^ (2 * o + 6) + 1) * (2 : ℝ) ^ (2 * o)
          = (((2 : ℝ) ^ (2 * o + 6) + 1) * (2 : ℝ) ^ (2 * o + 3)) / 8 := by
            rw [show 2 * o + 3 = (2 * o) + 3 by omega, pow_add]
            norm_num
            ring
        _ ≤ (2 : ℝ) ^ (8 * o + 40) / 8 := by gcongr
        _ = 1 / 8 * (2 : ℝ) ^ (8 * o + 40) := by ring
    calc (2 : ℝ) ^ (2 * o + 6) * (epsStep o r / (2 : ℝ) ^ (8 * o + 40)) +
          epsStep o r / (2 : ℝ) ^ (8 * o + 40)
        = epsStep o r * (((2 : ℝ) ^ (2 * o + 6) + 1) / (2 : ℝ) ^ (8 * o + 40)) := by ring
      _ ≤ epsStep o r * ((1 / 8 : ℝ) / (2 : ℝ) ^ (2 * o)) :=
          mul_le_mul_of_nonneg_left hdiv heps.le
      _ = (1 / 8 : ℝ) * (epsStep o r / (2 : ℝ) ^ (2 * o)) := by ring

lemma epsStep_antitone {o j r : ℕ} (hjr : j ≤ r) : epsStep o r ≤ epsStep o j := by
  unfold epsStep
  apply pow_le_pow_of_le_one
  · positivity
  · apply pow_le_one₀ <;> norm_num
  · exact hjr

lemma nat_add_two_le_pow (o : ℕ) : (o : ℝ) + 2 ≤ (2 : ℝ) ^ (o + 1) := by
  induction o with
  | zero => norm_num
  | succ o ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (o + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    push_cast
    linarith

lemma slack_le_quarter {o r j : ℕ} (hro : r ≤ o) (hjr : j ≤ r) :
    ((r : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) ≤
      (1 / 4 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by
  have heps : 0 < epsStep o j := epsStep_pos o j
  have h1 : (r : ℝ) + 1 ≤ (o : ℝ) + 2 := by
    have h : (r : ℝ) ≤ (o : ℝ) := by exact_mod_cast hro
    linarith
  have h2 : (o : ℝ) + 2 ≤ (2 : ℝ) ^ (o + 1) := nat_add_two_le_pow o
  have h4rj : (4 : ℝ) ^ (r - j) ≤ (2 : ℝ) ^ (2 * o) := by
    have h4 : (4 : ℝ) ^ (r - j) = (2 : ℝ) ^ (2 * (r - j)) := by
      have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h42, ← pow_mul]
    rw [h4]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiv : ((2 : ℝ) ^ (o + 1)) / (2 : ℝ) ^ (4 * o + 10) ≤
      (1 / 4 : ℝ) / (4 : ℝ) ^ (r - j) := by
    calc (2 : ℝ) ^ (o + 1) / (2 : ℝ) ^ (4 * o + 10)
        = (1 / (2 : ℝ) ^ (3 * o + 9)) := by
          rw [div_eq_iff (by positivity)]
          have : (2 : ℝ) ^ (4 * o + 10) = (2 : ℝ) ^ (o + 1) * (2 : ℝ) ^ (3 * o + 9) := by
            rw [← pow_add]; ring_nf
          rw [this]
          field_simp
      _ ≤ (1 / (4 * (2 : ℝ) ^ (2 * o))) := by
          gcongr
          calc 4 * (2 : ℝ) ^ (2 * o) = (2 : ℝ) ^ (2 * o + 2) := by
                rw [show 2 * o + 2 = 2 * o + 2 by rfl, pow_add]; norm_num; ring
            _ ≤ (2 : ℝ) ^ (3 * o + 9) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (1 / (4 * (4 : ℝ) ^ (r - j))) := by gcongr
      _ = (1 / 4 : ℝ) / (4 : ℝ) ^ (r - j) := by ring
  calc ((r : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10))
      ≤ (2 : ℝ) ^ (o + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) := by
        gcongr
        exact h1.trans h2
    _ = epsStep o j * ((2 : ℝ) ^ (o + 1) / (2 : ℝ) ^ (4 * o + 10)) := by ring
    _ ≤ epsStep o j * ((1 / 4 : ℝ) / (4 : ℝ) ^ (r - j)) :=
        mul_le_mul_of_nonneg_left hdiv heps.le
    _ = (1 / 4 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by ring

lemma succ_slack_lt_mid {o r j : ℕ} (hro : r + 1 ≤ o) (hjr : j ≤ r + 1) :
    ((r + 1 : ℕ) + 1 : ℝ) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) <
      epsStep o j / (4 : ℝ) ^ (r + 1 - j) := by
  have heps : 0 < epsStep o j := epsStep_pos o j
  have hlt : (1 / 4 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r + 1 - j)) <
      epsStep o j / (4 : ℝ) ^ (r + 1 - j) := by
    have hp : 0 < epsStep o j / (4 : ℝ) ^ (r + 1 - j) := by positivity
    linarith
  have hsl := slack_le_quarter hro hjr
  push_cast at hsl ⊢
  exact hsl.trans_lt hlt

lemma dy2_step_shift_inl {o r : ℕ} (hro : r < o) (e : E r)
    (c : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) (v : V r) (j : Fin (cntV r v)) :
    |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (Sum.inl ⟨v, j⟩)) -
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r v)| ≤
      (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := by
  let p1 := pos2 o (r + 1) (plainEnd (r + 1) (e, c))
  let q1 := pos2 o (r + 1) (boldEnd (r + 1) (e, c))
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let w1 := pos2 o (r + 1) (Sum.inl ⟨v, j⟩)
  let w0 := pos2 o r v
  have h1 : |dy2 p1 q1 w1 - dy2 p1 q1 w0| ≤ (kStep (r + 1) : ℝ) * epsStep o (r + 1) := by
    have hw1 : w1 = (w0.1, w0.2 + (2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)) * epsStep o (r + 1)) :=
      pos2_succ_inl o r v j
    have hdiff : dy2 p1 q1 w1 - dy2 p1 q1 w0 =
        (2 * (j.1 : ℝ) - ((cntV r v : ℝ) - 1)) * epsStep o (r + 1) := by
      unfold dy2
      rw [hw1]
      dsimp only
      ring
    rw [hdiff]
    exact offset_abs_le o r v j
  have h2 : |dy2 p1 q1 w0 - dy2 p0 q0 w0| ≤ (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) :=
    dy2_edge_shift_bound hro e c w0 (abs_pos2_fst o r v)
  have hk : (kStep (r + 1) : ℝ) ≤ (2 : ℝ) ^ (o + 2) := kStep_le_pow (r + 1) o hro
  have hcoeff : (kStep (r + 1) : ℝ) + (2 : ℝ) ^ (2 * o + 5) ≤ (2 : ℝ) ^ (2 * o + 6) := by
    have hpow : (2 : ℝ) ^ (o + 2) ≤ (2 : ℝ) ^ (2 * o + 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (2 * o + 6) = 2 * (2 : ℝ) ^ (2 * o + 5) := by
      rw [show 2 * o + 6 = 1 + (2 * o + 5) by omega, pow_add, pow_one]
    linarith
  have heps0 : 0 ≤ epsStep o (r + 1) := (epsStep_pos o (r + 1)).le
  calc |dy2 p1 q1 w1 - dy2 p0 q0 w0|
      = |(dy2 p1 q1 w1 - dy2 p1 q1 w0) + (dy2 p1 q1 w0 - dy2 p0 q0 w0)| := by ring_nf
    _ ≤ |dy2 p1 q1 w1 - dy2 p1 q1 w0| + |dy2 p1 q1 w0 - dy2 p0 q0 w0| := abs_add_le _ _
    _ ≤ (kStep (r + 1) : ℝ) * epsStep o (r + 1) +
        (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := add_le_add h1 h2
    _ = ((kStep (r + 1) : ℝ) + (2 : ℝ) ^ (2 * o + 5)) * epsStep o (r + 1) := by ring
    _ ≤ (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := mul_le_mul_of_nonneg_right hcoeff heps0

lemma dy2_step_shift_inr {o r : ℕ} (hro : r < o) (e e' : E r)
    (c : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) :
    |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (Sum.inr e')) -
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (mid2 o r e')| ≤
      (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := by
  have hm1 : |(mid2 o r e').1| ≤ 1 := by
    change |((pos2 o r (plainEnd r e')).1 + (pos2 o r (boldEnd r e')).1) / 2| ≤ 1
    have hp := abs_pos2_fst o r (plainEnd r e')
    have hq := abs_pos2_fst o r (boldEnd r e')
    rw [abs_le] at hp hq ⊢
    constructor <;> linarith
  exact dy2_edge_shift_bound hro e c (mid2 o r e') hm1

lemma plainEnd_succ_inl (r : ℕ) (e : E r) (j : Fin (kStep (r + 1))) :
    plainEnd (r + 1) (e, Sum.inl j) =
      Sum.inl ⟨plainEnd r e, j.cast (cntV_plainEnd r e).symm⟩ :=
  rfl

lemma plainEnd_succ_inr (r : ℕ) (e : E r) (j : Fin (kStep (r + 1) + 1)) :
    plainEnd (r + 1) (e, Sum.inr j) =
      Sum.inl ⟨boldEnd r e, j.cast (cntV_boldEnd r e).symm⟩ :=
  rfl

lemma dy2_step_shift_plain {o r : ℕ} (hro : r < o) (e e' : E r)
    (c c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) :
    match c' with
    | Sum.inl _ =>
        |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
            (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
            (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) -
          dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r (plainEnd r e'))| ≤
          (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1)
    | Sum.inr _ =>
        |dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
            (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
            (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) -
          dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r (boldEnd r e'))| ≤
          (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := by
  rcases c' with j' | j'
  · rw [plainEnd_succ_inl]
    exact dy2_step_shift_inl hro e c (plainEnd r e') _
  · rw [plainEnd_succ_inr]
    exact dy2_step_shift_inl hro e c (boldEnd r e') _

lemma sign_preserve {x y d eps : ℝ} (hs : eps ≤ |x|) (hxy : |y - x| ≤ d) (hd : d < eps) :
    (0 < y ↔ 0 < x) ∧ (y < 0 ↔ x < 0) ∧ eps - d ≤ |y| := by
  have h1 : x - d ≤ y ∧ y ≤ x + d := by
    rw [abs_le] at hxy
    constructor <;> linarith
  have h3 : eps - d ≤ |y| := by
    calc eps - d ≤ |x| - d := by linarith
      _ ≤ |x| - |y - x| := by linarith
      _ ≤ |y| := by
        have ht := abs_add_le y (x - y)
        have heq : y + (x - y) = x := by ring
        rw [heq, abs_sub_comm x y] at ht
        linarith
  refine ⟨?_, ?_, h3⟩
  · constructor
    · intro hy
      rcases le_or_gt 0 x with hx0 | hx0
      · rcases eq_or_lt_of_le hx0 with hx0 | hx0
        · exfalso
          rw [← hx0, abs_zero] at hs
          linarith
        · exact hx0
      · exfalso
        rw [abs_of_neg hx0] at hs
        linarith
    · intro hx
      rw [abs_of_pos hx] at hs
      linarith
  · constructor
    · intro hy
      rcases lt_or_ge x 0 with hx0 | hx0
      · exact hx0
      · exfalso
        rw [abs_of_nonneg hx0] at hs
        linarith
    · intro hx
      rw [abs_of_neg hx] at hs
      linarith

structure InvAt (o r : ℕ) (e : E r) : Prop where
  pts_sep : ∀ w : V r, w ≠ plainEnd r e → w ≠ boldEnd r e →
    epsStep o r ≤ |dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r w)|
  edge_sep : ∀ e' : E r, e' ≠ e →
    (boldEnd r e' = boldEnd r e ∧
      epsStep o r ≤ |dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e))
        (pos2 o r (plainEnd r e'))|) ∨
    (boldEnd r e' ≠ boldEnd r e ∧
      ∃ j : ℕ, ∃ _ : j ≤ r, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        epsStep o j / (4 : ℝ) ^ (r - j) ≤
          s * dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r (boldEnd r e')) ∧
        -((r : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) ≤
          s * dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r (plainEnd r e')))
  bal_bold :
    (Finset.univ.filter fun w : V r => isBold r w = true ∧
      0 < dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r w)).card =
    (Finset.univ.filter fun w : V r => isBold r w = true ∧
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r w) < 0).card
  bal_plain :
    (Finset.univ.filter fun w : V r => isBold r w = false ∧
      0 < dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r w)).card =
    (Finset.univ.filter fun w : V r => isBold r w = false ∧
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (pos2 o r w) < 0).card
  bal_mid :
    (Finset.univ.filter fun e' : E r =>
      0 < dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (mid2 o r e')).card =
    (Finset.univ.filter fun e' : E r =>
      dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (mid2 o r e') < 0).card

lemma invAt_zero (o : ℕ) (e : E 0) : InvAt o 0 e := by
  have hpq : (pos2 o 0 (plainEnd 0 e)).1 ≠ (pos2 o 0 (boldEnd 0 e)).1 := pos2_x_ne_edge o 0 e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w h1 h2
    cases w
    · exact absurd rfl h1
    · exact absurd rfl h2
  · intro e' hne
    exfalso
    cases e'
    cases e
    exact hne rfl
  · have h0 : ∀ w : V 0, ¬(isBold 0 w = true ∧
        0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e)) (pos2 o 0 w)) := by
      intro w ⟨hb, hgt⟩
      have hw : w = true := hb
      subst hw
      change 0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (pos2 o 0 (boldEnd 0 e)) at hgt
      rw [dy2_self_right _ _ hpq] at hgt
      exact lt_irrefl 0 hgt
    have h1 : ∀ w : V 0, ¬(isBold 0 w = true ∧
        dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e)) (pos2 o 0 w) < 0) := by
      intro w ⟨hb, hlt⟩
      have hw : w = true := hb
      subst hw
      change dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (pos2 o 0 (boldEnd 0 e)) < 0 at hlt
      rw [dy2_self_right _ _ hpq] at hlt
      exact lt_irrefl 0 hlt
    rw [Finset.filter_false_of_mem (fun w _ => h0 w),
      Finset.filter_false_of_mem (fun w _ => h1 w)]
  · have h0 : ∀ w : V 0, ¬(isBold 0 w = false ∧
        0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e)) (pos2 o 0 w)) := by
      intro w ⟨hb, hgt⟩
      have hw : w = false := hb
      subst hw
      change 0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (pos2 o 0 (plainEnd 0 e)) at hgt
      rw [dy2_self_left _ _] at hgt
      exact lt_irrefl 0 hgt
    have h1 : ∀ w : V 0, ¬(isBold 0 w = false ∧
        dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e)) (pos2 o 0 w) < 0) := by
      intro w ⟨hb, hlt⟩
      have hw : w = false := hb
      subst hw
      change dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (pos2 o 0 (plainEnd 0 e)) < 0 at hlt
      rw [dy2_self_left _ _] at hlt
      exact lt_irrefl 0 hlt
    rw [Finset.filter_false_of_mem (fun w _ => h0 w),
      Finset.filter_false_of_mem (fun w _ => h1 w)]
  · have h0 : ∀ e' : E 0, ¬(0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (mid2 o 0 e')) := by
      intro e' hgt
      have hee : e' = e := by cases e'; cases e; rfl
      rw [hee] at hgt
      change 0 < dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (mid2Pt (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))) at hgt
      rw [dy2_mid_self _ _ hpq] at hgt
      exact lt_irrefl 0 hgt
    have h1 : ∀ e' : E 0, ¬(dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (mid2 o 0 e') < 0) := by
      intro e' hlt
      have hee : e' = e := by cases e'; cases e; rfl
      rw [hee] at hlt
      change dy2 (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))
        (mid2Pt (pos2 o 0 (plainEnd 0 e)) (pos2 o 0 (boldEnd 0 e))) < 0 at hlt
      rw [dy2_mid_self _ _ hpq] at hlt
      exact lt_irrefl 0 hlt
    rw [Finset.filter_false_of_mem (fun x _ => h0 x),
      Finset.filter_false_of_mem (fun x _ => h1 x)]

lemma card_sigma_filter {α : Type*} {β : α → Type*}
    [Fintype α] [∀ a, Fintype (β a)] (P : (Σ a, β a) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : α, (Finset.univ.filter fun b : β a => P ⟨a, b⟩).card := by
  classical
  have h : (Finset.univ.filter P) =
      (Finset.univ : Finset α).sigma (fun a => Finset.univ.filter fun b => P ⟨a, b⟩) := by
    ext ⟨a, b⟩
    simp
  rw [h, Finset.card_sigma]

lemma card_prod_filter {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : α, (Finset.univ.filter fun b : β => P (a, b)).card := by
  classical
  have hbij : (Finset.univ.filter P).card =
      (Finset.univ.filter fun x : Σ _ : α, β => P (x.1, x.2)).card := by
    refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      rcases x with ⟨a1, b1⟩
      rcases y with ⟨a2, b2⟩
      cases hxy
      rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x.1, x.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
  rw [hbij, card_sigma_filter]

lemma card_V_succ_filter (r : ℕ) (P : V (r + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun x : Σ v : V r, Fin (cntV r v) => P (Sum.inl x)).card +
      (Finset.univ.filter fun e : E r => P (Sum.inr e)).card := by
  convert @card_sum_filter (Σ v : V r, Fin (cntV r v)) (E r) _ _ P _

lemma sign_iff_of_pos_mul {s x y : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 < s * x) (hy : 0 < s * y) :
    (0 < y ↔ 0 < x) ∧ (y < 0 ↔ x < 0) := by
  rcases hs with rfl | rfl <;> constructor <;> constructor <;> intro h <;> linarith

lemma invAt_edge_mid_bound {o r : ℕ} (hro : r ≤ o) (e e' : E r)
    (he : (InvAt o r e)) (hne : e' ≠ e) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (3 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) ≤
        s * dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (mid2 o r e') := by
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have hmid : dy2 p0 q0 (mid2 o r e') =
      (dy2 p0 q0 (pos2 o r (plainEnd r e')) + dy2 p0 q0 (pos2 o r (boldEnd r e'))) / 2 :=
    dy2_mid2Pt _ _ _ _
  have heps : 0 < epsStep o r := epsStep_pos o r
  have hpow4 : (1 : ℝ) ≤ (4 : ℝ) ^ o := one_le_pow₀ (by norm_num)
  rcases he.edge_sep e' hne with ⟨hb, ha⟩ | ⟨_, j, hjr, s, hs, hB, hA⟩
  · have hq0 : dy2 p0 q0 (pos2 o r (boldEnd r e')) = 0 := by
      rw [hb]
      exact dy2_self_right p0 q0 hpq
    rw [hmid, hq0, add_zero]
    by_cases hsign : 0 ≤ dy2 p0 q0 (pos2 o r (plainEnd r e'))
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg hsign] at ha
      have h1 : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o r :=
        div_le_self heps.le hpow4
      linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hsign)] at ha
      have h1 : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o r :=
        div_le_self heps.le hpow4
      linarith
  · refine ⟨s, hs, ?_⟩
    have hsl := slack_le_quarter hro hjr
    have h4le : (4 : ℝ) ^ (r - j) ≤ (4 : ℝ) ^ o :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have heps_le : epsStep o r ≤ epsStep o j := epsStep_antitone hjr
    have hfrac : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o j / (4 : ℝ) ^ (r - j) := by
      calc epsStep o r / (4 : ℝ) ^ o ≤ epsStep o r / (4 : ℝ) ^ (r - j) :=
            div_le_div_of_nonneg_left heps.le (by positivity) h4le
        _ ≤ epsStep o j / (4 : ℝ) ^ (r - j) := by gcongr
    rw [hmid]
    have hs1 : s * ((dy2 p0 q0 (pos2 o r (plainEnd r e')) +
        dy2 p0 q0 (pos2 o r (boldEnd r e'))) / 2) =
        (s * dy2 p0 q0 (pos2 o r (plainEnd r e')) +
          s * dy2 p0 q0 (pos2 o r (boldEnd r e'))) / 2 := by ring
    rw [hs1]
    linarith

lemma invAt_step_off_edge {o r : ℕ} (hro : r < o) (e e' : E r)
    (he : InvAt o r e) (hne : e' ≠ e)
    (c c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) :
    ∃ j : ℕ, ∃ _ : j ≤ r + 1, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      epsStep o j / (4 : ℝ) ^ (r + 1 - j) ≤
        s * dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
          (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
          (pos2 o (r + 1) (boldEnd (r + 1) (e', c'))) ∧
      -(((r + 1 : ℕ) : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) ≤
        s * dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
          (pos2 o (r + 1) (boldEnd (r + 1) (e, c)))
          (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) ∧
      0 < s * dy2 (pos2 o r (plainEnd r e)) (pos2 o r (boldEnd r e)) (mid2 o r e') ∧
      0 < s * dy2 (pos2 o (r + 1) (plainEnd (r + 1) (e, c)))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c))) (mid2 o (r + 1) (e', c')) := by
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let p1 := pos2 o (r + 1) (plainEnd (r + 1) (e, c))
  let q1 := pos2 o (r + 1) (boldEnd (r + 1) (e, c))
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have hbud := epsStep_budget hro
  have hbud1 : (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) ≤ epsStep o r / (2 : ℝ) ^ (4 * o + 10) :=
    hbud.1
  have hbud2 : (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) ≤
      (1 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) := by
    have hpow : (2 : ℝ) ^ (2 * o + 5) ≤ (2 : ℝ) ^ (2 * o + 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have he0 : 0 ≤ epsStep o (r + 1) := (epsStep_pos o (r + 1)).le
    have hmul : (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) ≤
        (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := mul_le_mul_of_nonneg_right hpow he0
    linarith
  have hshi_inr := dy2_step_shift_inr hro e e' c
  have hbold_eq : pos2 o (r + 1) (boldEnd (r + 1) (e', c')) = pos2 o (r + 1) (Sum.inr e') := rfl
  have hmid_child : dy2 p1 q1 (mid2 o (r + 1) (e', c')) =
      (dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) +
        dy2 p1 q1 (pos2 o (r + 1) (boldEnd (r + 1) (e', c')))) / 2 :=
    dy2_mid2Pt _ _ _ _
  have hstep : ∀ (j : ℕ) (hjr : j ≤ r) (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hm0 : (3 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) ≤ s * dy2 p0 q0 (mid2 o r e'))
      (hpl : -(((r + 1 : ℕ) : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) ≤
        s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', c')))),
      ∃ j0 : ℕ, ∃ _ : j0 ≤ r + 1, ∃ s0 : ℝ, (s0 = 1 ∨ s0 = -1) ∧
        epsStep o j0 / (4 : ℝ) ^ (r + 1 - j0) ≤
          s0 * dy2 p1 q1 (pos2 o (r + 1) (boldEnd (r + 1) (e', c'))) ∧
        -(((r + 1 : ℕ) : ℝ) + 1) * (epsStep o j0 / (2 : ℝ) ^ (4 * o + 10)) ≤
          s0 * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) ∧
        0 < s0 * dy2 p0 q0 (mid2 o r e') ∧
        0 < s0 * dy2 p1 q1 (mid2 o (r + 1) (e', c')) := by
    intro j hjr s hs hm0 hpl
    refine ⟨j, Nat.le_succ_of_le hjr, s, hs, ?_, hpl, ?_, ?_⟩
    · have heps_j : epsStep o r ≤ epsStep o j := epsStep_antitone hjr
      have h4le : (4 : ℝ) ^ (r - j) ≤ (4 : ℝ) ^ o :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hfrac : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o j / (4 : ℝ) ^ (r - j) :=
        (div_le_div_of_nonneg_left (epsStep_pos o r).le (by positivity) h4le).trans
          (by gcongr)
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hdiff_s : |s * dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) -
          s * dy2 p0 q0 (mid2 o r e')| ≤ (1 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by
        calc |s * dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) - s * dy2 p0 q0 (mid2 o r e')|
            = |s| * |dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) - dy2 p0 q0 (mid2 o r e')| := by
              rw [← mul_sub, abs_mul]
          _ ≤ 1 * ((2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1)) := by
              rw [hsabs]
              exact mul_le_mul_of_nonneg_left hshi_inr zero_le_one
          _ ≤ (1 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) := by linarith
          _ ≤ (1 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by gcongr
      rw [abs_le] at hdiff_s
      rw [hbold_eq]
      have hpow_r1 : r + 1 - j = (r - j) + 1 := by omega
      rw [hpow_r1, pow_succ]
      have hdiv4 : epsStep o j / ((4 : ℝ) ^ (r - j) * 4) =
          (1 / 4 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by ring
      rw [hdiv4]
      linarith
    · have hp : 0 < epsStep o j / (4 : ℝ) ^ (r - j) :=
        div_pos (epsStep_pos o j) (by positivity)
      linarith
    · have hB1 : epsStep o j / (4 : ℝ) ^ (r + 1 - j) ≤
          s * dy2 p1 q1 (pos2 o (r + 1) (boldEnd (r + 1) (e', c'))) := by
        have heps_j : epsStep o r ≤ epsStep o j := epsStep_antitone hjr
        have h4le : (4 : ℝ) ^ (r - j) ≤ (4 : ℝ) ^ o :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hfrac : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o j / (4 : ℝ) ^ (r - j) :=
          (div_le_div_of_nonneg_left (epsStep_pos o r).le (by positivity) h4le).trans
            (by gcongr)
        have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hdiff_s : |s * dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) -
            s * dy2 p0 q0 (mid2 o r e')| ≤ (1 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by
          calc |s * dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) - s * dy2 p0 q0 (mid2 o r e')|
              = |s| * |dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) - dy2 p0 q0 (mid2 o r e')| := by
                rw [← mul_sub, abs_mul]
            _ ≤ 1 * ((2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1)) := by
                rw [hsabs]
                exact mul_le_mul_of_nonneg_left hshi_inr zero_le_one
            _ ≤ (1 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) := by linarith
            _ ≤ (1 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by gcongr
        rw [abs_le] at hdiff_s
        rw [hbold_eq]
        have hpow_r1 : r + 1 - j = (r - j) + 1 := by omega
        rw [hpow_r1, pow_succ]
        have hdiv4 : epsStep o j / ((4 : ℝ) ^ (r - j) * 4) =
            (1 / 4 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) := by ring
        rw [hdiv4]
        linarith
      have hsl_lt := succ_slack_lt_mid hro (Nat.le_succ_of_le hjr)
      rw [hmid_child]
      have hsr : s * ((dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) +
          dy2 p1 q1 (pos2 o (r + 1) (boldEnd (r + 1) (e', c')))) / 2) =
          (s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', c'))) +
            s * dy2 p1 q1 (pos2 o (r + 1) (boldEnd (r + 1) (e', c')))) / 2 := by ring
      rw [hsr]
      linarith
  rcases he.edge_sep e' hne with ⟨hb, ha⟩ | ⟨_, j, hjr, s, hs, hB, hA⟩
  · have hq0 : dy2 p0 q0 (pos2 o r (boldEnd r e')) = 0 := by
      rw [hb]
      exact dy2_self_right p0 q0 hpq
    have hmid0 : dy2 p0 q0 (mid2 o r e') = dy2 p0 q0 (pos2 o r (plainEnd r e')) / 2 := by
      change dy2 p0 q0 (mid2Pt _ _) = _
      rw [dy2_mid2Pt, hq0, add_zero]
    have he0 : 0 ≤ epsStep o r / (2 : ℝ) ^ (4 * o + 10) :=
      div_nonneg (epsStep_pos o r).le (by positivity)
    have h4o10 : -(((r + 1 : ℕ) : ℝ) + 1) * (epsStep o r / (2 : ℝ) ^ (4 * o + 10)) ≤
        -(epsStep o r / (2 : ℝ) ^ (4 * o + 10)) := by
      have hr0 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsh := dy2_step_shift_plain hro e e' c c'
    by_cases hsign : 0 ≤ dy2 p0 q0 (pos2 o r (plainEnd r e'))
    · rw [abs_of_nonneg hsign] at ha
      refine hstep r (le_refl r) 1 (Or.inl rfl) ?_ ?_
      · rw [one_mul, hmid0, Nat.sub_self, pow_zero, div_one]
        linarith
      · rcases c' with j' | j'
        · change |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inl j'))) -
              dy2 p0 q0 (pos2 o r (plainEnd r e'))| ≤
              (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) at hsh
          rw [abs_le] at hsh
          linarith [hbud1]
        · change |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inr j'))) -
              dy2 p0 q0 (pos2 o r (boldEnd r e'))| ≤
              (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) at hsh
          rw [hq0, sub_zero, abs_le] at hsh
          linarith [hbud1]
    · rw [abs_of_neg (lt_of_not_ge hsign)] at ha
      refine hstep r (le_refl r) (-1) (Or.inr rfl) ?_ ?_
      · rw [hmid0, Nat.sub_self, pow_zero, div_one]
        linarith
      · rcases c' with j' | j'
        · change |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inl j'))) -
              dy2 p0 q0 (pos2 o r (plainEnd r e'))| ≤
              (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) at hsh
          rw [abs_le] at hsh
          linarith [hbud1]
        · change |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inr j'))) -
              dy2 p0 q0 (pos2 o r (boldEnd r e'))| ≤
              (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) at hsh
          rw [hq0, sub_zero, abs_le] at hsh
          linarith [hbud1]
  · have hm0 : (3 / 8 : ℝ) * (epsStep o j / (4 : ℝ) ^ (r - j)) ≤ s * dy2 p0 q0 (mid2 o r e') := by
      have hsl := slack_le_quarter hro.le hjr
      have hmid0 : s * dy2 p0 q0 (mid2 o r e') =
          (s * dy2 p0 q0 (pos2 o r (plainEnd r e')) +
            s * dy2 p0 q0 (pos2 o r (boldEnd r e'))) / 2 := by
        change s * dy2 p0 q0 (mid2Pt _ _) = _
        rw [dy2_mid2Pt]
        ring
      rw [hmid0]
      linarith
    refine hstep j hjr s hs hm0 ?_
    have heps_j : epsStep o r ≤ epsStep o j := epsStep_antitone hjr
    have hbudj : (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) ≤
        epsStep o j / (2 : ℝ) ^ (4 * o + 10) :=
      hbud1.trans (by gcongr)
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsh := dy2_step_shift_plain hro e e' c c'
    rcases c' with j' | j'
    · have hds : |s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inl j'))) -
          s * dy2 p0 q0 (pos2 o r (plainEnd r e'))| ≤ epsStep o j / (2 : ℝ) ^ (4 * o + 10) := by
        calc |s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inl j'))) -
              s * dy2 p0 q0 (pos2 o r (plainEnd r e'))|
            = |s| * |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inl j'))) -
                dy2 p0 q0 (pos2 o r (plainEnd r e'))| := by rw [← mul_sub, abs_mul]
          _ ≤ 1 * ((2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1)) := by
              rw [hsabs]
              exact mul_le_mul_of_nonneg_left hsh zero_le_one
          _ ≤ epsStep o j / (2 : ℝ) ^ (4 * o + 10) := by linarith
      rw [abs_le] at hds
      push_cast
      linarith
    · have hds : |s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inr j'))) -
          s * dy2 p0 q0 (pos2 o r (boldEnd r e'))| ≤ epsStep o j / (2 : ℝ) ^ (4 * o + 10) := by
        calc |s * dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inr j'))) -
              s * dy2 p0 q0 (pos2 o r (boldEnd r e'))|
            = |s| * |dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e', Sum.inr j'))) -
                dy2 p0 q0 (pos2 o r (boldEnd r e'))| := by rw [← mul_sub, abs_mul]
          _ ≤ 1 * ((2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1)) := by
              rw [hsabs]
              exact mul_le_mul_of_nonneg_left hsh zero_le_one
          _ ≤ epsStep o j / (2 : ℝ) ^ (4 * o + 10) := by linarith
      rw [abs_le] at hds
      have hp0 : 0 ≤ epsStep o j / (4 : ℝ) ^ (r - j) :=
        div_nonneg (epsStep_pos o j).le (by positivity)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have he0 : 0 ≤ epsStep o j / (2 : ℝ) ^ (4 * o + 10) :=
        div_nonneg (epsStep_pos o j).le (by positivity)
      have hrle : -(((r + 1 : ℕ) : ℝ) + 1) * (epsStep o j / (2 : ℝ) ^ (4 * o + 10)) ≤
          -(epsStep o j / (2 : ℝ) ^ (4 * o + 10)) := by nlinarith
      linarith

lemma invAt_step {o r : ℕ} (hro : r < o) (inv : ∀ e0 : E r, InvAt o r e0)
    (e1 : E (r + 1)) : InvAt o (r + 1) e1 := by
  rcases e1 with ⟨e, c⟩
  let p0 := pos2 o r (plainEnd r e)
  let q0 := pos2 o r (boldEnd r e)
  let p1 := pos2 o (r + 1) (plainEnd (r + 1) (e, c))
  let q1 := pos2 o (r + 1) (boldEnd (r + 1) (e, c))
  have hpq0 : p0.1 ≠ q0.1 := pos2_x_ne_edge o r e
  have hpq1 : p1.1 ≠ q1.1 := pos2_x_ne_edge o (r + 1) (e, c)
  have heps0 : 0 < epsStep o r := epsStep_pos o r
  have heps1 : 0 < epsStep o (r + 1) := epsStep_pos o (r + 1)
  have hbud := epsStep_budget hro
  have hbud_eps : (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) + epsStep o (r + 1) ≤ epsStep o r := by
    have h4o : (1 : ℝ) ≤ (4 : ℝ) ^ o := one_le_pow₀ (by norm_num)
    have hdiv : epsStep o r / (4 : ℝ) ^ o ≤ epsStep o r := div_le_self heps0.le h4o
    linarith [hbud.2]
  have hsh_lt : (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) < epsStep o r := by linarith
  have hinr_sign : ∀ e' : E r, e' ≠ e →
      epsStep o (r + 1) ≤ |dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e'))| ∧
      (0 < dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) ↔ 0 < dy2 p0 q0 (mid2 o r e')) ∧
      (dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) < 0 ↔ dy2 p0 q0 (mid2 o r e') < 0) := by
    intro e' hne
    obtain ⟨s, hs, hmb⟩ := invAt_edge_mid_bound hro.le e e' (inv e) hne
    have hmid_abs : (3 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) ≤ |dy2 p0 q0 (mid2 o r e')| := by
      rcases hs with rfl | rfl
      · rw [one_mul] at hmb
        exact hmb.trans (le_abs_self _)
      · have hle : (3 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) ≤ -dy2 p0 q0 (mid2 o r e') := by
          linarith
        exact hle.trans (neg_le_abs _)
    have hshi := dy2_step_shift_inr hro e e' c
    have hdlt : (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) <
        (3 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) := by
      have hpow : (2 : ℝ) ^ (2 * o + 5) ≤ (2 : ℝ) ^ (2 * o + 6) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) ≤
          (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := mul_le_mul_of_nonneg_right hpow heps1.le
      have hpos : 0 < epsStep o r / (4 : ℝ) ^ o := div_pos heps0 (by positivity)
      linarith [hbud.2]
    have hsp := sign_preserve hmid_abs hshi hdlt
    refine ⟨?_, hsp.1, hsp.2.1⟩
    have hsub : epsStep o (r + 1) ≤
        (3 / 8 : ℝ) * (epsStep o r / (4 : ℝ) ^ o) - (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) := by
      have hpow : (2 : ℝ) ^ (2 * o + 5) ≤ (2 : ℝ) ^ (2 * o + 6) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : (2 : ℝ) ^ (2 * o + 5) * epsStep o (r + 1) ≤
          (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := mul_le_mul_of_nonneg_right hpow heps1.le
      have hpos : 0 < epsStep o r / (4 : ℝ) ^ o := div_pos heps0 (by positivity)
      linarith [hbud.2]
    exact hsub.trans hsp.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hwp hwq
    rcases w with ⟨v, j⟩ | e'
    · by_cases hvp : v = plainEnd r e
      · subst hvp
        let j0 : Fin (kStep (r + 1)) := j.cast (cntV_plainEnd r e)
        have hw_eq : (Sum.inl ⟨plainEnd r e, j⟩ : V (r + 1)) = plainEnd (r + 1) (e, Sum.inl j0) :=
          congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
        have hc : Sum.inl j0 ≠ c := fun h => hwp (by rw [hw_eq, h])
        rw [hw_eq]
        exact dy2_local_child_sep e c (Sum.inl j0) hc
      · by_cases hvq : v = boldEnd r e
        · subst hvq
          let j0 : Fin (kStep (r + 1) + 1) := j.cast (cntV_boldEnd r e)
          have hw_eq : (Sum.inl ⟨boldEnd r e, j⟩ : V (r + 1)) =
              plainEnd (r + 1) (e, Sum.inr j0) :=
            congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          have hc : Sum.inr j0 ≠ c := fun h => hwp (by rw [hw_eq, h])
          rw [hw_eq]
          exact dy2_local_child_sep e c (Sum.inr j0) hc
        · have hpts := (inv e).pts_sep v hvp hvq
          have hshi := dy2_step_shift_inl hro e c v j
          have hsp := sign_preserve hpts hshi hsh_lt
          have hle : epsStep o (r + 1) ≤
              epsStep o r - (2 : ℝ) ^ (2 * o + 6) * epsStep o (r + 1) := by
            linarith
          exact hle.trans hsp.2.2
    · have hne : e' ≠ e := fun h => hwq (by rw [h]; rfl)
      exact (hinr_sign e' hne).1
  · intro ⟨e', c'⟩ hne
    by_cases hee : e' = e
    · have hcc : c' ≠ c := fun h => hne (by rw [hee, h])
      have hb : boldEnd (r + 1) (e', c') = boldEnd (r + 1) (e, c) := by
        change (Sum.inr e' : V (r + 1)) = Sum.inr e
        rw [hee]
      refine Or.inl ⟨hb, ?_⟩
      rw [hee]
      exact dy2_local_child_sep e c c' hcc
    · refine Or.inr ⟨?_, ?_⟩
      · intro h
        apply hee
        exact Sum.inr.inj h
      · obtain ⟨j, hjr, s, hs, hB, hA, _, _⟩ := invAt_step_off_edge hro e e' (inv e) hee c c'
        exact ⟨j, hjr, s, hs, hB, hA⟩
  · have hb_inl : ∀ (x : Σ v : V r, Fin (cntV r v)) (cond : Prop),
        ¬(isBold (r + 1) (Sum.inl x) = true ∧ cond) := by
      intro x _ ⟨hb, _⟩
      exact Bool.false_ne_true hb
    have hinr_eq_pos : (Finset.univ.filter fun e' : E r =>
        isBold (r + 1) (Sum.inr e') = true ∧
          0 < dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e'))).card =
        (Finset.univ.filter fun e' : E r => 0 < dy2 p0 q0 (mid2 o r e')).card := by
      congr 1
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hee : e' = e
      · have hq1_eq : (Sum.inr e' : V (r + 1)) = boldEnd (r + 1) (e, c) := by
          rw [hee]
          rfl
        rw [hq1_eq, dy2_self_right p1 q1 hpq1, hee]
        change 0 < 0 ↔ 0 < dy2 p0 q0 (mid2Pt p0 q0)
        rw [dy2_mid_self p0 q0 hpq0]
      · exact (hinr_sign e' hee).2.1
    have hinr_eq_neg : (Finset.univ.filter fun e' : E r =>
        isBold (r + 1) (Sum.inr e') = true ∧
          dy2 p1 q1 (pos2 o (r + 1) (Sum.inr e')) < 0).card =
        (Finset.univ.filter fun e' : E r => dy2 p0 q0 (mid2 o r e') < 0).card := by
      congr 1
      ext e'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hee : e' = e
      · have hq1_eq : (Sum.inr e' : V (r + 1)) = boldEnd (r + 1) (e, c) := by
          rw [hee]
          rfl
        rw [hq1_eq, dy2_self_right p1 q1 hpq1, hee]
        change 0 < 0 ↔ dy2 p0 q0 (mid2Pt p0 q0) < 0
        rw [dy2_mid_self p0 q0 hpq0]
      · exact (hinr_sign e' hee).2.2
    rw [card_V_succ_filter, card_V_succ_filter]
    rw [Finset.filter_false_of_mem (fun x _ => hb_inl x _), Finset.card_empty, zero_add]
    rw [Finset.filter_false_of_mem (fun x _ => hb_inl x _), Finset.card_empty, zero_add]
    rw [hinr_eq_pos, hinr_eq_neg]
    exact (inv e).bal_mid
  · have hb_inr : ∀ (e' : E r) (cond : Prop),
        ¬(isBold (r + 1) (Sum.inr e') = false ∧ cond) := by
      intro e' _ ⟨hb, _⟩
      exact Bool.false_ne_true hb.symm
    have hcount_plain : ∀ (Q1 : Pt2 → Prop) [DecidablePred Q1] (Q0 : Pt2 → Prop) [DecidablePred Q0],
        (∀ v : V r, v ≠ plainEnd r e → v ≠ boldEnd r e → ∀ j : Fin (cntV r v),
          Q1 (pos2 o (r + 1) (Sum.inl ⟨v, j⟩)) ↔ Q0 (pos2 o r v)) →
        (¬Q0 p0) → (¬Q0 q0) →
        (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          Q1 (pos2 o (r + 1) (plainEnd (r + 1) (e, c')))).card = kStep (r + 1) →
        (Finset.univ.filter fun w : V (r + 1) =>
          isBold (r + 1) w = false ∧ Q1 (pos2 o (r + 1) w)).card =
          kStep (r + 1) +
            kStep (r + 1) * (Finset.univ.filter fun v : V r =>
              isBold r v = false ∧ Q0 (pos2 o r v)).card +
            (kStep (r + 1) + 1) * (Finset.univ.filter fun v : V r =>
              isBold r v = true ∧ Q0 (pos2 o r v)).card := by
      intro Q1 _ Q0 _ hpres hp0_n hq0_n hloc
      rw [card_V_succ_filter, Finset.filter_false_of_mem (fun e' _ => hb_inr e' _),
        Finset.card_empty, add_zero]
      have hbf : (Finset.univ.filter fun x : Σ v : V r, Fin (cntV r v) =>
          isBold (r + 1) (Sum.inl x) = false ∧ Q1 (pos2 o (r + 1) (Sum.inl x))) =
          Finset.univ.filter fun x : Σ v : V r, Fin (cntV r v) =>
            Q1 (pos2 o (r + 1) (Sum.inl x)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbf, card_sigma_filter]
      let f : V r → ℕ := fun v =>
        (Finset.univ.filter fun j : Fin (cntV r v) => Q1 (pos2 o (r + 1) (Sum.inl ⟨v, j⟩))).card
      change (∑ v : V r, f v) = _
      have hne_pq : plainEnd r e ≠ boldEnd r e := plainEnd_ne_boldEnd r e
      have hsplit1 : (∑ v : V r, f v) =
          f (plainEnd r e) + ∑ v ∈ Finset.univ.erase (plainEnd r e), f v :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
      have hmem_q : boldEnd r e ∈ Finset.univ.erase (plainEnd r e) :=
        Finset.mem_erase.mpr ⟨hne_pq.symm, Finset.mem_univ _⟩
      have hsplit2 : ∑ v ∈ Finset.univ.erase (plainEnd r e), f v =
          f (boldEnd r e) + ∑ v ∈ (Finset.univ.erase (plainEnd r e)).erase (boldEnd r e), f v :=
        (Finset.add_sum_erase _ f hmem_q).symm
      rw [hsplit1, hsplit2]
      have hl_sum : f (plainEnd r e) + f (boldEnd r e) = kStep (r + 1) := by
        rw [← hloc, card_sum_filter]
        congr 1
        · refine Finset.card_bij (fun j _ => j.cast (cntV_plainEnd r e)) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            convert hj using 3
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · intro j1 _ j2 _ h12
            exact Fin.ext (by simpa using congrArg Fin.val h12)
          · intro j hj
            refine ⟨j.cast (cntV_plainEnd r e).symm, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            convert hj using 3
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
        · refine Finset.card_bij (fun j _ => j.cast (cntV_boldEnd r e)) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            convert hj using 3
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · intro j1 _ j2 _ h12
            exact Fin.ext (by simpa using congrArg Fin.val h12)
          · intro j hj
            refine ⟨j.cast (cntV_boldEnd r e).symm, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            convert hj using 3
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
      let g : V r → ℕ := fun v => if Q0 (pos2 o r v) then cntV r v else 0
      have hcongr_rest : ∑ v ∈ (Finset.univ.erase (plainEnd r e)).erase (boldEnd r e), f v =
          ∑ v ∈ (Finset.univ.erase (plainEnd r e)).erase (boldEnd r e), g v := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        rcases hv with ⟨hvq, hvp, _⟩
        change (Finset.univ.filter fun j : Fin (cntV r v) =>
          Q1 (pos2 o (r + 1) (Sum.inl ⟨v, j⟩))).card = if Q0 (pos2 o r v) then cntV r v else 0
        by_cases hq : Q0 (pos2 o r v)
        · simp only [hq, ↓reduceIte]
          rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
          intro j _
          exact (hpres v hvp hvq j).mpr hq
        · simp only [hq, ↓reduceIte]
          rw [Finset.filter_false_of_mem, Finset.card_empty]
          intro j _ hj1
          exact hq ((hpres v hvp hvq j).mp hj1)
      have hgp : g (plainEnd r e) = 0 := by
        dsimp only [p0] at hp0_n
        simp [g, hp0_n]
      have hgq : g (boldEnd r e) = 0 := by
        dsimp only [q0] at hq0_n
        simp [g, hq0_n]
      have hall_g : ∑ v : V r, g v =
          ∑ v ∈ (Finset.univ.erase (plainEnd r e)).erase (boldEnd r e), g v := by
        have hs1 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ (plainEnd r e))).symm
        have hs2 := (Finset.add_sum_erase _ g hmem_q).symm
        rw [hs1, hs2, hgp, hgq, zero_add, zero_add]
      have hg_split : ∑ v : V r, g v =
          kStep (r + 1) * (Finset.univ.filter fun v : V r =>
            isBold r v = false ∧ Q0 (pos2 o r v)).card +
          (kStep (r + 1) + 1) * (Finset.univ.filter fun v : V r =>
            isBold r v = true ∧ Q0 (pos2 o r v)).card := by
        have hg_rw : ∀ v : V r, g v =
            (if (isBold r v = false ∧ Q0 (pos2 o r v)) then kStep (r + 1) else 0) +
            (if (isBold r v = true ∧ Q0 (pos2 o r v)) then kStep (r + 1) + 1 else 0) := by
          intro v
          change (if Q0 (pos2 o r v) then cntV r v else 0) = _
          unfold cntV
          cases hbv : isBold r v <;> by_cases hqv : Q0 (pos2 o r v) <;> simp [hqv]
        simp_rw [hg_rw, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, smul_eq_mul, mul_comm]
      linarith
    have hpos_plain := hcount_plain (fun w => 0 < dy2 p1 q1 w) (fun w => 0 < dy2 p0 q0 w)
      (fun v hvp hvq j => by
        have hpts := (inv e).pts_sep v hvp hvq
        have hshi := dy2_step_shift_inl hro e c v j
        exact (sign_preserve hpts hshi hsh_lt).1)
      (by rw [dy2_self_left]; exact lt_irrefl 0)
      (by rw [dy2_self_right _ _ hpq0]; exact lt_irrefl 0)
      (dy2_local_child_bal e c).1
    have hneg_plain := hcount_plain (fun w => dy2 p1 q1 w < 0) (fun w => dy2 p0 q0 w < 0)
      (fun v hvp hvq j => by
        have hpts := (inv e).pts_sep v hvp hvq
        have hshi := dy2_step_shift_inl hro e c v j
        exact (sign_preserve hpts hshi hsh_lt).2.1)
      (by rw [dy2_self_left]; exact lt_irrefl 0)
      (by rw [dy2_self_right _ _ hpq0]; exact lt_irrefl 0)
      (dy2_local_child_bal e c).2
    rw [hpos_plain, hneg_plain, (inv e).bal_plain, (inv e).bal_bold]
  · have hcount_mid : ∀ (S1 : ℝ → Prop) [DecidablePred S1] (S0 : ℝ → Prop) [DecidablePred S0],
        (∀ e' : E r, e' ≠ e → ∀ c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1),
          S1 (dy2 p1 q1 (mid2 o (r + 1) (e', c'))) ↔ S0 (dy2 p0 q0 (mid2 o r e'))) →
        (¬S0 0) →
        (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          S1 (dy2 p1 q1 (mid2 o (r + 1) (e, c')))).card = kStep (r + 1) →
        (Finset.univ.filter fun e1' : E (r + 1) =>
          S1 (dy2 p1 q1 (mid2 o (r + 1) e1'))).card =
          kStep (r + 1) + (2 * kStep (r + 1) + 1) *
            (Finset.univ.filter fun e' : E r => S0 (dy2 p0 q0 (mid2 o r e'))).card := by
      intro S1 _ S0 _ hpres hs0 hloc
      change (Finset.univ.filter fun e1' : E r × (Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1)) =>
        S1 (dy2 p1 q1 (mid2 o (r + 1) e1'))).card = _
      rw [card_prod_filter]
      let f : E r → ℕ := fun e' =>
        (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          S1 (dy2 p1 q1 (mid2 o (r + 1) (e', c')))).card
      change (∑ e' : E r, f e') = _
      have hs1 : (∑ e' : E r, f e') = f e + ∑ e' ∈ Finset.univ.erase e, f e' :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ e)).symm
      rw [hs1]
      dsimp only [f]
      rw [hloc]
      let g : E r → ℕ := fun e' => if S0 (dy2 p0 q0 (mid2 o r e')) then 2 * kStep (r + 1) + 1 else 0
      have hcongr_rest : ∑ e' ∈ Finset.univ.erase e, f e' =
          ∑ e' ∈ Finset.univ.erase e, g e' := by
        refine Finset.sum_congr rfl ?_
        intro e' he'
        have hne : e' ≠ e := (Finset.mem_erase.mp he').1
        change (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          S1 (dy2 p1 q1 (mid2 o (r + 1) (e', c')))).card =
          if S0 (dy2 p0 q0 (mid2 o r e')) then 2 * kStep (r + 1) + 1 else 0
        by_cases hq : S0 (dy2 p0 q0 (mid2 o r e'))
        · simp only [hq, ↓reduceIte]
          rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_fin]
          · omega
          · intro c' _
            exact (hpres e' hne c').mpr hq
        · simp only [hq, ↓reduceIte]
          rw [Finset.filter_false_of_mem, Finset.card_empty]
          intro c' _ hc1
          exact hq ((hpres e' hne c').mp hc1)
      have hge : g e = 0 := by
        change (if S0 (dy2 p0 q0 (mid2 o r e)) then _ else _) = 0
        rw [show mid2 o r e = mid2Pt p0 q0 from rfl, dy2_mid_self p0 q0 hpq0]
        simp [hs0]
      have hall_g : ∑ e' : E r, g e' = ∑ e' ∈ Finset.univ.erase e, g e' := by
        have hsum1 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
        rw [hsum1, hge, zero_add]
      have hg_eq : ∑ e' : E r, g e' =
          (2 * kStep (r + 1) + 1) *
            (Finset.univ.filter fun e' : E r => S0 (dy2 p0 q0 (mid2 o r e'))).card := by
        have hg_rw : ∀ e' : E r, g e' =
            if S0 (dy2 p0 q0 (mid2 o r e')) then 2 * kStep (r + 1) + 1 else 0 := fun _ => rfl
        simp_rw [hg_rw, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_comm]
      linarith
    have hmid_e_eq : ∀ c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1),
        dy2 p1 q1 (mid2 o (r + 1) (e, c')) =
          dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e, c'))) / 2 := by
      intro c'
      change dy2 p1 q1 (mid2Pt (pos2 o (r + 1) (plainEnd (r + 1) (e, c')))
        (pos2 o (r + 1) (boldEnd (r + 1) (e, c')))) = _
      have hb_eq : boldEnd (r + 1) (e, c') = boldEnd (r + 1) (e, c) := rfl
      rw [dy2_mid2Pt, hb_eq, dy2_self_right p1 q1 hpq1, add_zero]
    have hloc_pos : (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
        0 < dy2 p1 q1 (mid2 o (r + 1) (e, c'))).card = kStep (r + 1) := by
      have hf : (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          0 < dy2 p1 q1 (mid2 o (r + 1) (e, c'))) =
          Finset.univ.filter fun c' =>
            0 < dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e, c'))) := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmid_e_eq c']
        constructor <;> intro h <;> linarith
      rw [hf]
      exact (dy2_local_child_bal e c).1
    have hloc_neg : (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
        dy2 p1 q1 (mid2 o (r + 1) (e, c')) < 0).card = kStep (r + 1) := by
      have hf : (Finset.univ.filter fun c' : Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1) =>
          dy2 p1 q1 (mid2 o (r + 1) (e, c')) < 0) =
          Finset.univ.filter fun c' =>
            dy2 p1 q1 (pos2 o (r + 1) (plainEnd (r + 1) (e, c'))) < 0 := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmid_e_eq c']
        constructor <;> intro h <;> linarith
      rw [hf]
      exact (dy2_local_child_bal e c).2
    have hpos_mid := hcount_mid (fun x => 0 < x) (fun x => 0 < x)
      (fun e' hne c' => by
        obtain ⟨_, _, s, hs, _, _, hm0, hm1⟩ := invAt_step_off_edge hro e e' (inv e) hne c c'
        exact (sign_iff_of_pos_mul hs hm0 hm1).1)
      (lt_irrefl 0)
      hloc_pos
    have hneg_mid := hcount_mid (fun x => x < 0) (fun x => x < 0)
      (fun e' hne c' => by
        obtain ⟨_, _, s, hs, _, _, hm0, hm1⟩ := invAt_step_off_edge hro e e' (inv e) hne c c'
        exact (sign_iff_of_pos_mul hs hm0 hm1).2)
      (lt_irrefl 0)
      hloc_neg
    rw [hpos_mid, hneg_mid, (inv e).bal_mid]

lemma invAt_all {o r : ℕ} (hro : r ≤ o) (e : E r) : InvAt o r e := by
  induction r with
  | zero => exact invAt_zero o e
  | succ r ih =>
    exact invAt_step hro (fun e0 => ih (Nat.le_of_lt hro) e0) e

def nV (r : ℕ) : ℕ := Fintype.card (V r)

def bV (r : ℕ) : ℕ := (Finset.univ.filter fun v : V r => isBold r v = true).card

def pV (r : ℕ) : ℕ := (Finset.univ.filter fun v : V r => isBold r v = false).card

def mE (r : ℕ) : ℕ := Fintype.card (E r)

lemma nV_eq_pV_add_bV (r : ℕ) : nV r = pV r + bV r := by
  unfold nV pV bV
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (V r))) (p := fun v : V r => isBold r v = true)
  rw [Finset.card_univ] at h
  have hnot : (Finset.univ.filter fun v : V r => ¬isBold r v = true) =
      Finset.univ.filter fun v : V r => isBold r v = false := by
    ext v
    simp
  rw [hnot] at h
  omega

lemma bV_succ (r : ℕ) : bV (r + 1) = mE r := by
  unfold bV mE
  have hb_inl : ∀ (x : Σ v : V r, Fin (cntV r v)), ¬(isBold (r + 1) (Sum.inl x) = true) :=
    fun x h => Bool.false_ne_true h
  rw [card_V_succ_filter, Finset.filter_false_of_mem (fun x _ => hb_inl x),
    Finset.card_empty, zero_add]
  have hbt : (Finset.univ.filter fun e : E r => isBold (r + 1) (Sum.inr e) = true) =
      Finset.univ := by
    ext e
    simp
  rw [hbt, Finset.card_univ]

lemma pV_succ (r : ℕ) :
    pV (r + 1) = kStep (r + 1) * pV r + (kStep (r + 1) + 1) * bV r := by
  unfold pV bV
  have hb_inr : ∀ (e : E r), ¬(isBold (r + 1) (Sum.inr e) = false) :=
    fun e h => Bool.false_ne_true h.symm
  rw [card_V_succ_filter, Finset.filter_false_of_mem (fun e _ => hb_inr e),
    Finset.card_empty, add_zero]
  have hbf : (Finset.univ.filter fun x : Σ v : V r, Fin (cntV r v) =>
      isBold (r + 1) (Sum.inl x) = false) = Finset.univ := by
    ext x
    simp
  rw [hbf, Finset.card_univ, Fintype.card_sigma]
  have hrw : ∀ v : V r, Fintype.card (Fin (cntV r v)) =
      (if isBold r v = false then kStep (r + 1) else 0) +
      (if isBold r v = true then kStep (r + 1) + 1 else 0) := by
    intro v
    rw [Fintype.card_fin]
    unfold cntV
    cases isBold r v <;> simp
  simp_rw [hrw, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma nV_succ (r : ℕ) : nV (r + 1) = kStep (r + 1) * nV r + bV r + mE r := by
  rw [nV_eq_pV_add_bV, pV_succ, bV_succ, nV_eq_pV_add_bV]
  ring

lemma mE_succ (r : ℕ) : mE (r + 1) = (2 * kStep (r + 1) + 1) * mE r := by
  unfold mE
  change Fintype.card (E r × (Fin (kStep (r + 1)) ⊕ Fin (kStep (r + 1) + 1))) = _
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  ring

lemma mE_pos (r : ℕ) : 0 < mE r := by
  induction r with
  | zero => exact Nat.succ_pos 0
  | succ r ih =>
    rw [mE_succ]
    exact Nat.mul_pos (Nat.succ_pos _) ih

lemma bV_le_mE (r : ℕ) : bV r ≤ mE r := by
  induction r with
  | zero =>
    unfold bV mE
    have h1 : (Finset.univ.filter fun v : Bool => isBold 0 v = true) = {true} := by
      ext v
      cases v <;> decide
    rw [h1, Finset.card_singleton]
    exact le_refl 1
  | succ r _ =>
    rw [bV_succ, mE_succ]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma nV_ge_four_pow (r : ℕ) : 2 * 4 ^ r ≤ nV r := by
  induction r with
  | zero =>
    unfold nV
    change 2 * 1 ≤ Fintype.card Bool
    rw [Fintype.card_bool]
  | succ r ih =>
    rw [nV_succ]
    have hk : 4 ≤ kStep (r + 1) := by
      unfold kStep
      have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      omega
    calc 2 * 4 ^ (r + 1) = 4 * (2 * 4 ^ r) := by ring
      _ ≤ 4 * nV r := Nat.mul_le_mul_left 4 ih
      _ ≤ kStep (r + 1) * nV r := Nat.mul_le_mul_right _ hk
      _ ≤ kStep (r + 1) * nV r + bV r + mE r := by omega

lemma edge_ratio_lb (r : ℕ) : 8 ^ r * nV r ≤ 5 ^ r * (2 * mE r) := by
  induction r with
  | zero =>
    unfold nV mE
    change 1 * Fintype.card Bool ≤ 1 * (2 * Fintype.card Unit)
    simp
  | succ r ih =>
    rw [nV_succ, mE_succ]
    have hbm : bV r ≤ mE r := bV_le_mE r
    have hnv : 8 ^ (r + 1) * (kStep (r + 1) * nV r + bV r + mE r) ≤
        8 ^ (r + 1) * (kStep (r + 1) * nV r + 2 * mE r) :=
      Nat.mul_le_mul_left _ (by omega)
    have hk : kStep (r + 1) = 8 * 2 ^ r := by
      unfold kStep
      rw [pow_succ']
      ring
    have haux1 : 8 ^ (r + 1) * (kStep (r + 1) * nV r) ≤
        8 * kStep (r + 1) * (5 ^ r * (2 * mE r)) := by
      calc 8 ^ (r + 1) * (kStep (r + 1) * nV r)
          = 8 * kStep (r + 1) * (8 ^ r * nV r) := by ring
        _ ≤ 8 * kStep (r + 1) * (5 ^ r * (2 * mE r)) := by gcongr
    have haux2 : 8 ^ (r + 1) * (2 * mE r) ≤
        (2 * kStep (r + 1) + 5) * (5 ^ r * (2 * mE r)) := by
      have h10 : 8 ^ r ≤ (2 * 5) ^ r := Nat.pow_le_pow_left (by omega) r
      rw [mul_pow] at h10
      have hcmp : 8 ^ (r + 1) ≤ (2 * kStep (r + 1) + 5) * 5 ^ r := by
        rw [hk, pow_succ']
        calc 8 * 8 ^ r ≤ 8 * (2 ^ r * 5 ^ r) := Nat.mul_le_mul_left 8 h10
          _ ≤ (2 * (8 * 2 ^ r) + 5) * 5 ^ r := by
              nlinarith [Nat.one_le_pow r 2 (by omega), Nat.one_le_pow r 5 (by omega)]
      calc 8 ^ (r + 1) * (2 * mE r) ≤ ((2 * kStep (r + 1) + 5) * 5 ^ r) * (2 * mE r) := by gcongr
        _ = (2 * kStep (r + 1) + 5) * (5 ^ r * (2 * mE r)) := by ring
    have hsplit : 5 ^ (r + 1) * (2 * ((2 * kStep (r + 1) + 1) * mE r)) =
        8 * kStep (r + 1) * (5 ^ r * (2 * mE r)) +
        (2 * kStep (r + 1) + 5) * (5 ^ r * (2 * mE r)) := by
      rw [pow_succ']
      ring
    linarith

lemma mE_le_pow (r : ℕ) : mE r ≤ 2 ^ (r * r + 4 * r) := by
  induction r with
  | zero =>
    unfold mE
    change Fintype.card Unit ≤ 1
    simp
  | succ r ih =>
    rw [mE_succ]
    have hk : 2 * kStep (r + 1) + 1 ≤ 2 ^ (r + 5) := by
      unfold kStep
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      calc 2 * (4 * 2 ^ (r + 1)) + 1 = 16 * 2 ^ r + 1 := by rw [pow_succ']; ring
        _ ≤ 32 * 2 ^ r := by omega
        _ = 2 ^ (r + 5) := by rw [show r + 5 = 5 + r by omega, pow_add]; ring
    calc (2 * kStep (r + 1) + 1) * mE r ≤ 2 ^ (r + 5) * 2 ^ (r * r + 4 * r) := by gcongr
      _ = 2 ^ (r * r + 5 * r + 5) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((r + 1) * (r + 1) + 4 * (r + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          nlinarith

lemma nV_le_pow (r : ℕ) : nV r ≤ 2 ^ (r * r + 5 * r + 1) := by
  induction r with
  | zero =>
    unfold nV
    change Fintype.card Bool ≤ 2
    simp
  | succ r ih =>
    rw [nV_succ]
    have hk : kStep (r + 1) ≤ 2 ^ (r + 3) := by
      unfold kStep
      have h4 : (4 : ℕ) = 2 ^ 2 := rfl
      rw [h4, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : kStep (r + 1) * nV r ≤ 2 ^ (r + 3) * 2 ^ (r * r + 5 * r + 1) := by gcongr
    have h2 : bV r + mE r ≤ 2 * mE r := by have := bV_le_mE r; omega
    have h3 : 2 * mE r ≤ 2 * 2 ^ (r * r + 4 * r) := by have := mE_le_pow r; omega
    have hsum : 2 ^ (r + 3) * 2 ^ (r * r + 5 * r + 1) + 2 * 2 ^ (r * r + 4 * r) ≤
        2 ^ ((r + 1) * (r + 1) + 5 * (r + 1) + 1) := by
      have ha : 2 ^ (r + 3) * 2 ^ (r * r + 5 * r + 1) = 2 ^ (r * r + 6 * r + 4) := by
        rw [← pow_add]; ring_nf
      have hb : 2 * 2 ^ (r * r + 4 * r) ≤ 2 ^ (r * r + 6 * r + 4) := by
        rw [← pow_succ']
        apply Nat.pow_le_pow_right (by omega)
        omega
      have hc : 2 * 2 ^ (r * r + 6 * r + 4) = 2 ^ (r * r + 6 * r + 5) := by
        rw [← pow_succ']
      have hd : 2 ^ (r * r + 6 * r + 5) ≤ 2 ^ ((r + 1) * (r + 1) + 5 * (r + 1) + 1) := by
        apply Nat.pow_le_pow_right (by omega)
        nlinarith
      linarith
    linarith

lemma bal_total (o : ℕ) (e : E o) :
    (Finset.univ.filter fun w : V o =>
      0 < dy2 (pos2 o o (plainEnd o e)) (pos2 o o (boldEnd o e)) (pos2 o o w)).card =
      (nV o - 2) / 2 ∧
    (Finset.univ.filter fun w : V o =>
      dy2 (pos2 o o (plainEnd o e)) (pos2 o o (boldEnd o e)) (pos2 o o w) < 0).card =
      (nV o - 2) / 2 ∧
    nV o % 2 = 0 ∧ 2 ≤ nV o := by
  have hinv := invAt_all (le_refl o) e
  let p0 := pos2 o o (plainEnd o e)
  let q0 := pos2 o o (boldEnd o e)
  have hpq : p0.1 ≠ q0.1 := pos2_x_ne_edge o o e
  have hsplit_sign : ∀ (P : V o → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun w : V o => isBold o w = true ∧ P w).card +
        (Finset.univ.filter fun w : V o => isBold o w = false ∧ P w).card := by
    intro P _
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter P) (p := fun w : V o => isBold o w = true)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have hf1 : (Finset.univ.filter fun w : V o => P w ∧ isBold o w = true) =
        Finset.univ.filter fun w : V o => isBold o w = true ∧ P w := by
      ext w
      simp [and_comm]
    have hf2 : (Finset.univ.filter fun w : V o => P w ∧ ¬isBold o w = true) =
        Finset.univ.filter fun w : V o => isBold o w = false ∧ P w := by
      ext w
      simp [and_comm]
    rw [hf1, hf2] at h
    exact h.symm
  have heq : (Finset.univ.filter fun w : V o => 0 < dy2 p0 q0 (pos2 o o w)).card =
      (Finset.univ.filter fun w : V o => dy2 p0 q0 (pos2 o o w) < 0).card := by
    rw [hsplit_sign (fun w : V o => 0 < dy2 p0 q0 (pos2 o o w)),
      hsplit_sign (fun w : V o => dy2 p0 q0 (pos2 o o w) < 0)]
    rw [hinv.bal_bold, hinv.bal_plain]
  have hpart : (Finset.univ.filter fun w : V o =>
        w = plainEnd o e ∨ w = boldEnd o e).card +
      (Finset.univ.filter fun w : V o => 0 < dy2 p0 q0 (pos2 o o w)).card +
      (Finset.univ.filter fun w : V o => dy2 p0 q0 (pos2 o o w) < 0).card = nV o := by
    have hp1 : (Finset.univ.filter fun w : V o =>
        w = plainEnd o e ∨ w = boldEnd o e) = {plainEnd o e, boldEnd o e} := by
      ext w
      simp
    have hsep_not : (Finset.univ.filter fun w : V o =>
        ¬(w = plainEnd o e ∨ w = boldEnd o e)) =
        (Finset.univ.filter fun w : V o => 0 < dy2 p0 q0 (pos2 o o w)) ∪
        (Finset.univ.filter fun w : V o => dy2 p0 q0 (pos2 o o w) < 0) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and, not_or]
      constructor
      · intro ⟨h1, h2⟩
        have hpts := hinv.pts_sep w h1 h2
        have heps := epsStep_pos o o
        rcases lt_trichotomy (dy2 p0 q0 (pos2 o o w)) 0 with hlt | heq0 | hgt
        · exact Or.inr hlt
        · exfalso
          rw [heq0, abs_zero] at hpts
          linarith
        · exact Or.inl hgt
      · intro hor
        rcases hor with hgt | hlt
        · refine ⟨?_, ?_⟩ <;> intro hw <;> rw [hw] at hgt
          · rw [dy2_self_left] at hgt
            exact lt_irrefl 0 hgt
          · change 0 < dy2 p0 q0 q0 at hgt
            rw [dy2_self_right p0 q0 hpq] at hgt
            exact lt_irrefl 0 hgt
        · refine ⟨?_, ?_⟩ <;> intro hw <;> rw [hw] at hlt
          · rw [dy2_self_left] at hlt
            exact lt_irrefl 0 hlt
          · change dy2 p0 q0 q0 < 0 at hlt
            rw [dy2_self_right p0 q0 hpq] at hlt
            exact lt_irrefl 0 hlt
    have hdisj : Disjoint (Finset.univ.filter fun w : V o => 0 < dy2 p0 q0 (pos2 o o w))
        (Finset.univ.filter fun w : V o => dy2 p0 q0 (pos2 o o w) < 0) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (V o))) (p := fun w : V o => w = plainEnd o e ∨ w = boldEnd o e)
    rw [Finset.card_univ] at hsum
    change _ + _ = nV o at hsum
    rw [hsep_not, Finset.card_union_of_disjoint hdisj] at hsum
    omega
  have hp2 : (Finset.univ.filter fun w : V o => w = plainEnd o e ∨ w = boldEnd o e).card = 2 := by
    have hp1 : (Finset.univ.filter fun w : V o =>
        w = plainEnd o e ∨ w = boldEnd o e) = {plainEnd o e, boldEnd o e} := by
      ext w
      simp
    rw [hp1, Finset.card_pair (plainEnd_ne_boldEnd o e)]
  rw [hp2] at hpart
  dsimp only [p0, q0] at heq hpart
  omega

lemma edge_ends_inj (r : ℕ) :
    Function.Injective fun e : E r => (plainEnd r e, boldEnd r e) := by
  induction r with
  | zero =>
    intro e1 e2 _
    cases e1
    cases e2
    rfl
  | succ r _ =>
    intro ⟨e1, c1⟩ ⟨e2, c2⟩ h
    have hbe : boldEnd (r + 1) (e1, c1) = boldEnd (r + 1) (e2, c2) := congrArg Prod.snd h
    have he : e1 = e2 := Sum.inr.inj hbe
    subst he
    have hpe : plainEnd (r + 1) (e1, c1) = plainEnd (r + 1) (e1, c2) := congrArg Prod.fst h
    congr 1
    rcases c1 with j1 | j1 <;> rcases c2 with j2 | j2
    · rw [plainEnd_succ_inl, plainEnd_succ_inl] at hpe
      have hs := Sum.inl.inj hpe
      have hv := congrArg (fun x : Σ v : V r, Fin (cntV r v) => x.2.1) hs
      exact congrArg Sum.inl (Fin.ext hv)
    · rw [plainEnd_succ_inl, plainEnd_succ_inr] at hpe
      exfalso
      exact plainEnd_ne_boldEnd r e1 (congrArg Sigma.fst (Sum.inl.inj hpe))
    · rw [plainEnd_succ_inr, plainEnd_succ_inl] at hpe
      exfalso
      exact plainEnd_ne_boldEnd r e1 (congrArg Sigma.fst (Sum.inl.inj hpe)).symm
    · rw [plainEnd_succ_inr, plainEnd_succ_inr] at hpe
      have hs := Sum.inl.inj hpe
      have hv := congrArg (fun x : Σ v : V r, Fin (cntV r v) => x.2.1) hs
      exact congrArg Sum.inr (Fin.ext hv)

lemma edge_unordered_inj {r : ℕ} {e1 e2 : E r}
    (h : (plainEnd r e1 = plainEnd r e2 ∧ boldEnd r e1 = boldEnd r e2) ∨
      (plainEnd r e1 = boldEnd r e2 ∧ boldEnd r e1 = plainEnd r e2)) : e1 = e2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact edge_ends_inj r (Prod.ext h1 h2)
  · exfalso
    have hb1 := isBold_plainEnd r e1
    have hb2 := isBold_boldEnd r e2
    rw [h1, hb2] at hb1
    exact Bool.false_ne_true hb1.symm

lemma exists_pos_forall_lt {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (hf : ∀ a, P a → 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, P a → δ ≤ f a := by
  classical
  let s : Finset α := Finset.univ.filter P
  have hs : ∀ a ∈ s, 0 < f a := fun a ha => hf a (Finset.mem_filter.mp ha).2
  suffices h : ∀ t : Finset α, (∀ a ∈ t, 0 < f a) → ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ t, δ ≤ f a by
    obtain ⟨δ, h0, hle⟩ := h s hs
    exact ⟨δ, h0, fun a ha => hle a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩
  intro t ht
  induction t using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | @insert a t hat ih =>
    have ha0 : 0 < f a := ht a (Finset.mem_insert_self a t)
    have ht0 : ∀ b ∈ t, 0 < f b := fun b hb => ht b (Finset.mem_insert_of_mem hb)
    obtain ⟨δ', hδ', hle'⟩ := ih ht0
    refine ⟨min δ' (f a), lt_min hδ' ha0, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle' b hb')

lemma side2_shift_x {p q r p' q' r' : Pt2} {Y0 tx : ℝ}
    (hp2 : p'.2 = p.2) (hq2 : q'.2 = q.2) (hr2 : r'.2 = r.2)
    (hy0 : |p.2| ≤ Y0) (hy1 : |q.2| ≤ Y0) (hy2 : |r.2| ≤ Y0)
    (hx0 : |p'.1 - p.1| ≤ tx) (hx1 : |q'.1 - q.1| ≤ tx) (hx2 : |r'.1 - r.1| ≤ tx) :
    |side2 p' q' r' - side2 p q r| ≤ 8 * (Y0 + 1) * tx := by
  have hrew : side2 p' q' r' - side2 p q r =
      ((q'.1 - p'.1) - (q.1 - p.1)) * (r.2 - p.2) -
      (q.2 - p.2) * ((r'.1 - p'.1) - (r.1 - p.1)) := by
    unfold side2 det2
    rw [hp2, hq2, hr2]
    ring
  rw [hrew]
  have hy_pos : 0 ≤ Y0 := (abs_nonneg _).trans hy0
  have htx_pos : 0 ≤ tx := (abs_nonneg _).trans hx0
  have hd1 : |(q'.1 - p'.1) - (q.1 - p.1)| ≤ 2 * tx := by
    calc |(q'.1 - p'.1) - (q.1 - p.1)|
        = |(q'.1 - q.1) - (p'.1 - p.1)| := by ring_nf
      _ ≤ |q'.1 - q.1| + |p'.1 - p.1| := abs_sub _ _
      _ ≤ tx + tx := add_le_add hx1 hx0
      _ = 2 * tx := by ring
  have hd2 : |(r'.1 - p'.1) - (r.1 - p.1)| ≤ 2 * tx := by
    calc |(r'.1 - p'.1) - (r.1 - p.1)|
        = |(r'.1 - r.1) - (p'.1 - p.1)| := by ring_nf
      _ ≤ |r'.1 - r.1| + |p'.1 - p.1| := abs_sub _ _
      _ ≤ tx + tx := add_le_add hx2 hx0
      _ = 2 * tx := by ring
  have hyr : |r.2 - p.2| ≤ 2 * (Y0 + 1) := by
    calc |r.2 - p.2| ≤ |r.2| + |p.2| := abs_sub _ _
      _ ≤ Y0 + Y0 := add_le_add hy2 hy0
      _ ≤ 2 * (Y0 + 1) := by linarith
  have hyq : |q.2 - p.2| ≤ 2 * (Y0 + 1) := by
    calc |q.2 - p.2| ≤ |q.2| + |p.2| := abs_sub _ _
      _ ≤ Y0 + Y0 := add_le_add hy1 hy0
      _ ≤ 2 * (Y0 + 1) := by linarith
  calc |((q'.1 - p'.1) - (q.1 - p.1)) * (r.2 - p.2) -
        (q.2 - p.2) * ((r'.1 - p'.1) - (r.1 - p.1))|
      ≤ |((q'.1 - p'.1) - (q.1 - p.1)) * (r.2 - p.2)| +
        |(q.2 - p.2) * ((r'.1 - p'.1) - (r.1 - p.1))| := abs_sub _ _
    _ = |(q'.1 - p'.1) - (q.1 - p.1)| * |r.2 - p.2| +
        |q.2 - p.2| * |(r'.1 - p'.1) - (r.1 - p.1)| := by rw [abs_mul, abs_mul]
    _ ≤ (2 * tx) * (2 * (Y0 + 1)) + (2 * (Y0 + 1)) * (2 * tx) := by gcongr
    _ = 8 * (Y0 + 1) * tx := by ring

lemma side2_shift_y {p q r p' q' r' : Pt2} {X0 ty : ℝ}
    (hp1 : p'.1 = p.1) (hq1 : q'.1 = q.1) (hr1 : r'.1 = r.1)
    (hx0 : 0 ≤ p.1 ∧ p.1 ≤ X0) (hx1 : 0 ≤ q.1 ∧ q.1 ≤ X0) (hx2 : 0 ≤ r.1 ∧ r.1 ≤ X0)
    (hy0 : |p'.2 - p.2| ≤ ty) (hy1 : |q'.2 - q.2| ≤ ty) (hy2 : |r'.2 - r.2| ≤ ty) :
    |side2 p' q' r' - side2 p q r| ≤ 4 * (X0 + 1) * ty := by
  have hrew : side2 p' q' r' - side2 p q r =
      (q.1 - p.1) * ((r'.2 - p'.2) - (r.2 - p.2)) -
      ((q'.2 - p'.2) - (q.2 - p.2)) * (r.1 - p.1) := by
    unfold side2 det2
    rw [hp1, hq1, hr1]
    ring
  rw [hrew]
  have hX0 : 0 ≤ X0 := hx0.1.trans hx0.2
  have hty0 : 0 ≤ ty := (abs_nonneg _).trans hy0
  have hd1 : |(r'.2 - p'.2) - (r.2 - p.2)| ≤ 2 * ty := by
    calc |(r'.2 - p'.2) - (r.2 - p.2)|
        = |(r'.2 - r.2) - (p'.2 - p.2)| := by ring_nf
      _ ≤ |r'.2 - r.2| + |p'.2 - p.2| := abs_sub _ _
      _ ≤ ty + ty := add_le_add hy2 hy0
      _ = 2 * ty := by ring
  have hd2 : |(q'.2 - p'.2) - (q.2 - p.2)| ≤ 2 * ty := by
    calc |(q'.2 - p'.2) - (q.2 - p.2)|
        = |(q'.2 - q.2) - (p'.2 - p.2)| := by ring_nf
      _ ≤ |q'.2 - q.2| + |p'.2 - p.2| := abs_sub _ _
      _ ≤ ty + ty := add_le_add hy1 hy0
      _ = 2 * ty := by ring
  have hxq : |q.1 - p.1| ≤ X0 + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hxr : |r.1 - p.1| ≤ X0 + 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc |(q.1 - p.1) * ((r'.2 - p'.2) - (r.2 - p.2)) -
        ((q'.2 - p'.2) - (q.2 - p.2)) * (r.1 - p.1)|
      ≤ |(q.1 - p.1) * ((r'.2 - p'.2) - (r.2 - p.2))| +
        |((q'.2 - p'.2) - (q.2 - p.2)) * (r.1 - p.1)| := abs_sub _ _
    _ = |q.1 - p.1| * |(r'.2 - p'.2) - (r.2 - p.2)| +
        |(q'.2 - p'.2) - (q.2 - p.2)| * |r.1 - p.1| := by rw [abs_mul, abs_mul]
    _ ≤ (X0 + 1) * (2 * ty) + (2 * ty) * (X0 + 1) := by gcongr
    _ = 4 * (X0 + 1) * ty := by ring

lemma vandermonde3_ne_zero {d0 d1 d2 dmin dmax R : ℝ} {k0 k1 k2 : ℕ}
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h12 : k1 ≠ k2)
    (hdmin : 0 < dmin) (hR : 2 * dmax / dmin + 1 ≤ R)
    (ha0 : dmin ≤ |d0| ∧ |d0| ≤ dmax)
    (ha1 : dmin ≤ |d1| ∧ |d1| ≤ dmax)
    (ha2 : dmin ≤ |d2| ∧ |d2| ≤ dmax) :
    dmin ≤ |d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2| := by
  have hdm0 : 0 ≤ dmax := hdmin.le.trans (ha0.1.trans ha0.2)
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 2 * dmax / dmin := div_nonneg (by linarith) hdmin.le
    linarith
  have hbase : dmin * R - 2 * dmax ≥ dmin := by
    have h1 : 2 * dmax / dmin + 1 ≤ R := hR
    have h2 : (2 * dmax / dmin + 1) * dmin = 2 * dmax + dmin := by
      field_simp [hdmin.ne']
    nlinarith
  have hstep : ∀ {dm dn1 dn2 : ℝ} {km kn1 kn2 : ℕ},
      kn1 < km → kn2 < km → dmin ≤ |dm| → |dn1| ≤ dmax → |dn2| ≤ dmax →
      dmin ≤ |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2| := by
    intro dm dn1 dn2 km kn1 kn2 hk1 hk2 hdm hdn1 hdn2
    have hm1 : 1 ≤ km := by omega
    have hpow1 : R ^ kn1 ≤ R ^ (km - 1) := pow_le_pow_right₀ hR1 (by omega)
    have hpow2 : R ^ kn2 ≤ R ^ (km - 1) := pow_le_pow_right₀ hR1 (by omega)
    have hpow_m : R ^ km = R * R ^ (km - 1) := by
      rw [← pow_succ' R (km - 1), show km - 1 + 1 = km by omega]
    have hRm : 1 ≤ R ^ (km - 1) := one_le_pow₀ hR1
    have htri : |dm * R ^ km| - |dn1 * R ^ kn1 + dn2 * R ^ kn2| ≤
        |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2| := by
      have ht := abs_add_le (dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2)
        (-(dn1 * R ^ kn1 + dn2 * R ^ kn2))
      have heq : dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 +
          -(dn1 * R ^ kn1 + dn2 * R ^ kn2) = dm * R ^ km := by ring
      rw [heq, abs_neg] at ht
      linarith
    have hlead : dmin * R * R ^ (km - 1) ≤ |dm * R ^ km| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hR1) _), hpow_m]
      have hpos : 0 ≤ R * R ^ (km - 1) :=
        mul_nonneg (zero_le_one.trans hR1) (pow_nonneg (zero_le_one.trans hR1) _)
      calc dmin * R * R ^ (km - 1) = dmin * (R * R ^ (km - 1)) := by ring
        _ ≤ |dm| * (R * R ^ (km - 1)) := mul_le_mul_of_nonneg_right hdm hpos
    have htail : |dn1 * R ^ kn1 + dn2 * R ^ kn2| ≤ 2 * dmax * R ^ (km - 1) := by
      calc |dn1 * R ^ kn1 + dn2 * R ^ kn2|
          ≤ |dn1 * R ^ kn1| + |dn2 * R ^ kn2| := abs_add_le _ _
        _ = |dn1| * R ^ kn1 + |dn2| * R ^ kn2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hR1) _),
              abs_of_nonneg (pow_nonneg (zero_le_one.trans hR1) _)]
        _ ≤ dmax * R ^ (km - 1) + dmax * R ^ (km - 1) := by gcongr
        _ = 2 * dmax * R ^ (km - 1) := by ring
    calc dmin = dmin * 1 := (mul_one dmin).symm
      _ ≤ dmin * R ^ (km - 1) := mul_le_mul_of_nonneg_left hRm hdmin.le
      _ ≤ (dmin * R - 2 * dmax) * R ^ (km - 1) := by nlinarith
      _ = dmin * R * R ^ (km - 1) - 2 * dmax * R ^ (km - 1) := by ring
      _ ≤ |dm * R ^ km| - |dn1 * R ^ kn1 + dn2 * R ^ kn2| := by linarith
      _ ≤ |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2| := htri
  rcases le_total k0 k1 with h01le | h10le
  · rcases le_total k1 k2 with h12le | h21le
    · have heq : d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 =
          d2 * R ^ k2 + d0 * R ^ k0 + d1 * R ^ k1 := by ring
      rw [heq]
      exact hstep (lt_of_le_of_lt h01le (lt_of_le_of_ne h12le h12))
        (lt_of_le_of_ne h12le h12) ha2.1 ha0.2 ha1.2
    · have heq : d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 =
          d1 * R ^ k1 + d0 * R ^ k0 + d2 * R ^ k2 := by ring
      rw [heq]
      exact hstep (lt_of_le_of_ne h01le h01) (lt_of_le_of_ne h21le h12.symm) ha1.1 ha0.2 ha2.2
  · rcases le_total k0 k2 with h02le | h20le
    · have heq : d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 =
          d2 * R ^ k2 + d0 * R ^ k0 + d1 * R ^ k1 := by ring
      rw [heq]
      exact hstep (lt_of_le_of_ne h02le h02)
        (lt_of_le_of_lt h10le (lt_of_le_of_ne h02le h02)) ha2.1 ha0.2 ha1.2
    · exact hstep (lt_of_le_of_ne h10le h01.symm) (lt_of_le_of_ne h20le h02.symm) ha0.1 ha1.2 ha2.2

lemma exists_gp_2d (o : ℕ) :
    ∃ (n2 : ℕ) (eV : V o ≃ Fin n2) (q2 : Fin n2 → Pt2),
      n2 = nV o ∧ 2 ≤ n2 ∧ n2 % 2 = 0 ∧
      (∀ i : Fin n2, 1 ≤ (q2 i).1 ∧ (q2 i).1 ≤ 4) ∧
      (∀ i j : Fin n2, i ≠ j → (q2 i).1 ≠ (q2 j).1) ∧
      (∀ i j k : Fin n2, i ≠ j → i ≠ k → j ≠ k → side2 (q2 i) (q2 j) (q2 k) ≠ 0) ∧
      (∀ e : E o,
        (Finset.univ.filter fun w : Fin n2 =>
          0 < side2 (q2 (eV (plainEnd o e))) (q2 (eV (boldEnd o e))) (q2 w)).card =
          (n2 - 2) / 2 ∧
        (Finset.univ.filter fun w : Fin n2 =>
          side2 (q2 (eV (plainEnd o e))) (q2 (eV (boldEnd o e))) (q2 w) < 0).card =
          (n2 - 2) / 2) := by
  let n2 := nV o
  let eV : V o ≃ Fin n2 := Fintype.equivFin (V o)
  obtain ⟨e0⟩ : Nonempty (E o) := Fintype.card_pos_iff.mp (mE_pos o)
  have hbt := bal_total o e0
  have hn2_ge : 2 ≤ n2 := hbt.2.2.2
  have hn2_ev : n2 % 2 = 0 := hbt.2.2.1
  have hinv : ∀ e : E o, InvAt o o e := fun e => invAt_all (le_refl o) e
  let δ0 : ℝ := (2 / (2 : ℝ) ^ o) * epsStep o o
  have hδ0 : 0 < δ0 := by
    have he := epsStep_pos o o
    positivity
  obtain ⟨Y0, hY0_pos, hY0⟩ : ∃ Y0 : ℝ, 0 < Y0 ∧ ∀ v : V o, |(pos2 o o v).2| ≤ Y0 := by
    let S := Finset.univ.sup' ⟨plainEnd o e0, Finset.mem_univ _⟩
      (fun v : V o => |(pos2 o o v).2| + 1)
    refine ⟨S, lt_of_lt_of_le (by positivity)
      (Finset.le_sup' (fun v : V o => |(pos2 o o v).2| + 1) (Finset.mem_univ (plainEnd o e0))), ?_⟩
    intro v
    have hv := Finset.le_sup' (fun u : V o => |(pos2 o o u).2| + 1) (Finset.mem_univ v)
    linarith
  obtain ⟨dxmin, hdxmin, hdxmin_le⟩ := exists_pos_forall_lt
    (fun p : V o × V o => (pos2 o o p.1).1 ≠ (pos2 o o p.2).1)
    (fun p => |(pos2 o o p.1).1 - (pos2 o o p.2).1| / 3)
    (fun p hp => div_pos (abs_pos.mpr (sub_ne_zero.mpr hp)) (by norm_num))
  let μx : ℝ := min (min (dxmin / (n2 : ℝ)) (1 / (2 * (n2 : ℝ))))
    (δ0 / (32 * (Y0 + 1) * (n2 : ℝ)))
  have hn2r : (0 : ℝ) < (n2 : ℝ) := by
    have : (2 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2_ge
    linarith
  have hμx_pos : 0 < μx := by positivity
  have hμx1 : μx * (n2 : ℝ) ≤ dxmin := by
    have hm := min_le_left μx (δ0 / (32 * (Y0 + 1) * (n2 : ℝ)))
    have h1 : μx ≤ dxmin / (n2 : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    calc μx * (n2 : ℝ) ≤ (dxmin / (n2 : ℝ)) * (n2 : ℝ) := by gcongr
      _ = dxmin := div_mul_cancel₀ _ hn2r.ne'
  have hμx2 : μx * (n2 : ℝ) ≤ 1 / 2 := by
    have h1 : μx ≤ 1 / (2 * (n2 : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    calc μx * (n2 : ℝ) ≤ (1 / (2 * (n2 : ℝ))) * (n2 : ℝ) := by gcongr
      _ = 1 / 2 := by field_simp [hn2r.ne']
  have hμx3 : 8 * (Y0 + 1) * (μx * (n2 : ℝ)) ≤ δ0 / 4 := by
    have h1 : μx ≤ δ0 / (32 * (Y0 + 1) * (n2 : ℝ)) := min_le_right _ _
    calc 8 * (Y0 + 1) * (μx * (n2 : ℝ))
        ≤ 8 * (Y0 + 1) * ((δ0 / (32 * (Y0 + 1) * (n2 : ℝ))) * (n2 : ℝ)) := by gcongr
      _ = δ0 / 4 := by field_simp [hY0_pos.ne', hn2r.ne']; ring
  let p1 : V o → Pt2 := fun v => ((pos2 o o v).1 + 2 + μx * (eV v : ℝ), (pos2 o o v).2)
  have hp1_x_bnd : ∀ v : V o, 1 ≤ (p1 v).1 ∧ (p1 v).1 ≤ 4 := by
    intro v
    have h1 := abs_pos2_fst o o v
    rw [abs_le] at h1
    have h0 : 0 ≤ μx * (eV v : ℝ) := mul_nonneg hμx_pos.le (Nat.cast_nonneg _)
    have hlt : μx * (eV v : ℝ) ≤ μx * (n2 : ℝ) := by
      gcongr
      exact_mod_cast (eV v).2.le
    change 1 ≤ (pos2 o o v).1 + 2 + μx * (eV v : ℝ) ∧
      (pos2 o o v).1 + 2 + μx * (eV v : ℝ) ≤ 4
    constructor <;> linarith
  have hp1_x_ne : ∀ u v : V o, u ≠ v → (p1 u).1 ≠ (p1 v).1 := by
    intro u v huv h
    by_cases hdx : (pos2 o o u).1 = (pos2 o o v).1
    · have heq : (p1 u).1 - (p1 v).1 = μx * ((eV u : ℝ) - (eV v : ℝ)) := by
        dsimp only [p1]
        rw [hdx]
        ring
      rw [h, sub_self] at heq
      rcases mul_eq_zero.mp heq.symm with h0 | hdiff
      · linarith
      · apply huv
        exact eV.injective (Fin.ext (by
          have : ((eV u : ℕ) : ℝ) = ((eV v : ℕ) : ℝ) := sub_eq_zero.mp hdiff
          exact_mod_cast this))
    · have hmin := hdxmin_le (u, v) hdx
      dsimp only at hmin
      have hdiff_mu : |μx * (eV u : ℝ) - μx * (eV v : ℝ)| ≤ dxmin := by
        have h1 : 0 ≤ μx * (eV u : ℝ) := mul_nonneg hμx_pos.le (Nat.cast_nonneg _)
        have h2 : 0 ≤ μx * (eV v : ℝ) := mul_nonneg hμx_pos.le (Nat.cast_nonneg _)
        have h1u : μx * (eV u : ℝ) ≤ μx * (n2 : ℝ) := by
          gcongr
          exact_mod_cast (eV u).2.le
        have h2v : μx * (eV v : ℝ) ≤ μx * (n2 : ℝ) := by
          gcongr
          exact_mod_cast (eV v).2.le
        rw [abs_le]
        constructor <;> linarith
      have hsub : (pos2 o o u).1 - (pos2 o o v).1 =
          ((p1 u).1 - (p1 v).1) - (μx * (eV u : ℝ) - μx * (eV v : ℝ)) := by
        dsimp only [p1]
        ring
      rw [h, sub_self, zero_sub] at hsub
      have hgt : |(pos2 o o u).1 - (pos2 o o v).1| ≤ dxmin := by
        rw [hsub, abs_neg]
        exact hdiff_mu
      linarith
  obtain ⟨Xmin, hXmin_pos, hXmin⟩ := exists_pos_forall_lt
    (fun p : V o × V o => p.1 ≠ p.2)
    (fun p => |(p1 p.1).1 - (p1 p.2).1|)
    (fun p hp => abs_pos.mpr (sub_ne_zero.mpr (hp1_x_ne p.1 p.2 hp)))
  have hXmax : ∀ u v : V o, |(p1 u).1 - (p1 v).1| ≤ 3 := by
    intro u v
    have hu := hp1_x_bnd u
    have hv := hp1_x_bnd v
    rw [abs_le]
    constructor <;> linarith
  let R : ℝ := 2 * 3 / Xmin + 1
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    have : 0 ≤ 2 * 3 / Xmin := div_nonneg (by norm_num) hXmin_pos.le
    linarith
  let Dv : V o → V o → V o → ℝ := fun a b c =>
    ((p1 c).1 - (p1 b).1) * R ^ (eV a : ℕ) +
    ((p1 a).1 - (p1 c).1) * R ^ (eV b : ℕ) +
    ((p1 b).1 - (p1 a).1) * R ^ (eV c : ℕ)
  have hDv_ne : ∀ a b c : V o, a ≠ b → a ≠ c → b ≠ c → 0 < |Dv a b c| := by
    intro a b c hab hac hbc
    have hD_ge : Xmin ≤ |Dv a b c| := vandermonde3_ne_zero
      (fun h => hab (eV.injective (Fin.ext h)))
      (fun h => hac (eV.injective (Fin.ext h)))
      (fun h => hbc (eV.injective (Fin.ext h)))
      hXmin_pos (le_refl R)
      ⟨hXmin (c, b) hbc.symm, hXmax c b⟩
      ⟨hXmin (a, c) hac, hXmax a c⟩
      ⟨hXmin (b, a) hab.symm, hXmax b a⟩
    linarith
  obtain ⟨μroot, hμroot_pos, hμroot_le⟩ := exists_pos_forall_lt
    (fun t : V o × V o × V o =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      side2 (p1 t.1) (p1 t.2.1) (p1 t.2.2) ≠ 0)
    (fun t => |side2 (p1 t.1) (p1 t.2.1) (p1 t.2.2)| / (|Dv t.1 t.2.1 t.2.2| + 1))
    (fun t ht => by
      have hs := abs_pos.mpr ht.2.2.2
      have hd : 0 < |Dv t.1 t.2.1 t.2.2| + 1 := by linarith [abs_nonneg (Dv t.1 t.2.1 t.2.2)]
      exact div_pos hs hd)
  let μy : ℝ := min (μroot / 2) (δ0 / (80 * R ^ n2))
  have hμy_pos : 0 < μy := by positivity
  have hμy_lt : μy < μroot := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hμroot_pos)
  have hμy_sh : 4 * ((4 : ℝ) + 1) * (μy * R ^ n2) ≤ δ0 / 4 := by
    have h1 : μy ≤ δ0 / (80 * R ^ n2) := min_le_right _ _
    have hRn : 0 < R ^ n2 := pow_pos (by linarith) n2
    calc 4 * ((4 : ℝ) + 1) * (μy * R ^ n2) = 20 * (μy * R ^ n2) := by ring
      _ ≤ 20 * ((δ0 / (80 * R ^ n2)) * R ^ n2) := by gcongr
      _ = δ0 / 4 := by field_simp [hRn.ne']; ring
  let p2 : V o → Pt2 := fun v => ((p1 v).1, (p1 v).2 + μy * R ^ (eV v : ℕ))
  let q2 : Fin n2 → Pt2 := fun i => p2 (eV.symm i)
  refine ⟨n2, eV, q2, rfl, hn2_ge, hn2_ev, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa [q2, p2] using hp1_x_bnd (eV.symm i)
  · intro i j hij
    exact hp1_x_ne (eV.symm i) (eV.symm j) (fun h => hij (eV.symm.injective h))
  · intro i j k hij hik hjk
    let a := eV.symm i
    let b := eV.symm j
    let c := eV.symm k
    have hab : a ≠ b := fun h => hij (by simpa [a, b] using congrArg eV h)
    have hac : a ≠ c := fun h => hik (by simpa [a, c] using congrArg eV h)
    have hbc : b ≠ c := fun h => hjk (by simpa [b, c] using congrArg eV h)
    have hrew : side2 (q2 i) (q2 j) (q2 k) =
        side2 (p1 a) (p1 b) (p1 c) + μy * Dv a b c := by
      change side2 (p2 a) (p2 b) (p2 c) = _
      dsimp only [side2, det2, p2, Dv]
      ring
    rw [hrew]
    by_cases h0 : side2 (p1 a) (p1 b) (p1 c) = 0
    · rw [h0, zero_add]
      exact mul_ne_zero hμy_pos.ne' (abs_pos.mp (hDv_ne a b c hab hac hbc))
    · have hle := hμroot_le (a, b, c) ⟨hab, hac, hbc, h0⟩
      have hd1 : 0 < |Dv a b c| + 1 := by linarith [abs_nonneg (Dv a b c)]
      have hmul_lt : μy * |Dv a b c| < |side2 (p1 a) (p1 b) (p1 c)| := by
        calc μy * |Dv a b c| < μroot * (|Dv a b c| + 1) := by
              have hm1 : μy * |Dv a b c| < μroot * |Dv a b c| := by
                rcases lt_or_ge 0 (|Dv a b c|) with h | h
                · exact mul_lt_mul_of_pos_right hμy_lt (hDv_ne a b c hab hac hbc)
                · linarith [hDv_ne a b c hab hac hbc]
              linarith
          _ ≤ (|side2 (p1 a) (p1 b) (p1 c)| / (|Dv a b c| + 1)) * (|Dv a b c| + 1) := by gcongr
          _ = |side2 (p1 a) (p1 b) (p1 c)| := div_mul_cancel₀ _ hd1.ne'
      intro hsum
      have heq : side2 (p1 a) (p1 b) (p1 c) = -(μy * Dv a b c) := by linarith
      have habs : |side2 (p1 a) (p1 b) (p1 c)| = μy * |Dv a b c| := by
        rw [heq, abs_neg, abs_mul, abs_of_pos hμy_pos]
      linarith
  · intro e
    let pe := plainEnd o e
    let qe := boldEnd o e
    have htrans : ∀ a b c : Pt2,
        side2 (a.1 + 2, a.2) (b.1 + 2, b.2) (c.1 + 2, c.2) = side2 a b c := by
      intro a b c
      unfold side2 det2
      ring
    have hside_self_l : ∀ a b : Pt2, side2 a b a = 0 := by
      intro a b; unfold side2 det2; ring
    have hside_self_r : ∀ a b : Pt2, side2 a b b = 0 := by
      intro a b; unfold side2 det2; ring
    have hpq := pos2_x_ne_edge o o e
    have hsign_pres : ∀ w : V o, w ≠ pe → w ≠ qe →
        (0 < side2 (p2 pe) (p2 qe) (p2 w) ↔
          0 < side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)) ∧
        (side2 (p2 pe) (p2 qe) (p2 w) < 0 ↔
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w) < 0) := by
      intro w hwp hwq
      have hdy := (hinv e).pts_sep w hwp hwq
      have hdx := pos2_x_diff_edge o o e
      have hs0 : δ0 ≤ |side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)| := by
        rw [side2_eq_mul_dy2 _ _ _ hpq, abs_mul, hdx]
        exact mul_le_mul_of_nonneg_left hdy (by positivity)
      let p0s : V o → Pt2 := fun v => ((pos2 o o v).1 + 2, (pos2 o o v).2)
      have hx_diff : ∀ v : V o, |(p1 v).1 - (p0s v).1| ≤ μx * (n2 : ℝ) := by
        intro v
        have heq : (p1 v).1 - (p0s v).1 = μx * (eV v : ℝ) := by dsimp only [p1, p0s]; ring
        rw [heq, abs_of_nonneg (mul_nonneg hμx_pos.le (Nat.cast_nonneg _))]
        gcongr
        exact_mod_cast (eV v).2.le
      have hsh1 : |side2 (p1 pe) (p1 qe) (p1 w) -
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)| ≤ δ0 / 4 := by
        rw [← htrans (pos2 o o pe) (pos2 o o qe) (pos2 o o w)]
        have hb := side2_shift_x (p := p0s pe) (q := p0s qe) (r := p0s w)
          (p' := p1 pe) (q' := p1 qe) (r' := p1 w) (Y0 := Y0) (tx := μx * (n2 : ℝ))
          rfl rfl rfl (hY0 pe) (hY0 qe) (hY0 w) (hx_diff pe) (hx_diff qe) (hx_diff w)
        exact hb.trans hμx3
      have hy_diff : ∀ v : V o, |(p2 v).2 - (p1 v).2| ≤ μy * R ^ n2 := by
        intro v
        have heq : (p2 v).2 - (p1 v).2 = μy * R ^ (eV v : ℕ) := by dsimp only [p2]; ring
        rw [heq, abs_of_nonneg (mul_nonneg hμy_pos.le (pow_nonneg (zero_le_one.trans hR_ge1) _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_ge1 (eV v).2.le) hμy_pos.le
      have hp1_04 : ∀ v : V o, 0 ≤ (p1 v).1 ∧ (p1 v).1 ≤ 4 := fun v =>
        ⟨by linarith [(hp1_x_bnd v).1], (hp1_x_bnd v).2⟩
      have hsh2 : |side2 (p2 pe) (p2 qe) (p2 w) - side2 (p1 pe) (p1 qe) (p1 w)| ≤ δ0 / 4 := by
        have hb := side2_shift_y (p := p1 pe) (q := p1 qe) (r := p1 w)
          (p' := p2 pe) (q' := p2 qe) (r' := p2 w) (X0 := 4) (ty := μy * R ^ n2)
          rfl rfl rfl (hp1_04 pe) (hp1_04 qe) (hp1_04 w) (hy_diff pe) (hy_diff qe) (hy_diff w)
        exact hb.trans hμy_sh
      have hsh : |side2 (p2 pe) (p2 qe) (p2 w) -
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)| ≤ δ0 / 2 := by
        calc |side2 (p2 pe) (p2 qe) (p2 w) - side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)|
            = |(side2 (p2 pe) (p2 qe) (p2 w) - side2 (p1 pe) (p1 qe) (p1 w)) +
                (side2 (p1 pe) (p1 qe) (p1 w) -
                  side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w))| := by ring_nf
          _ ≤ |side2 (p2 pe) (p2 qe) (p2 w) - side2 (p1 pe) (p1 qe) (p1 w)| +
              |side2 (p1 pe) (p1 qe) (p1 w) -
                side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o w)| := abs_add_le _ _
          _ ≤ δ0 / 4 + δ0 / 4 := add_le_add hsh2 hsh1
          _ = δ0 / 2 := by ring
      have hsp := sign_preserve hs0 hsh (by linarith)
      exact ⟨hsp.1, hsp.2.1⟩
    have hbij_pos : (Finset.univ.filter fun w : Fin n2 =>
        0 < side2 (q2 (eV pe)) (q2 (eV qe)) (q2 w)).card =
        (Finset.univ.filter fun v : V o =>
          0 < side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v)).card := by
      refine Finset.card_bij (fun w _ => eV.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hw1 : q2 (eV pe) = p2 pe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw2 : q2 (eV qe) = p2 qe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw3 : q2 w = p2 (eV.symm w) := rfl
        rw [hw1, hw2, hw3] at hw
        by_cases hwp : eV.symm w = pe
        · exfalso
          rw [hwp, hside_self_l] at hw
          exact lt_irrefl 0 hw
        · by_cases hwq : eV.symm w = qe
          · exfalso
            rw [hwq, hside_self_r] at hw
            exact lt_irrefl 0 hw
          · exact (hsign_pres (eV.symm w) hwp hwq).1.mp hw
      · intro w1 _ w2 _ h
        exact eV.symm.injective h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨eV v, ?_, eV.symm_apply_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hw1 : q2 (eV pe) = p2 pe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw2 : q2 (eV qe) = p2 qe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw3 : q2 (eV v) = p2 v := by dsimp [q2]; rw [eV.symm_apply_apply]
        rw [hw1, hw2, hw3]
        by_cases hvp : v = pe
        · exfalso
          rw [hvp, hside_self_l] at hv
          exact lt_irrefl 0 hv
        · by_cases hvq : v = qe
          · exfalso
            rw [hvq, hside_self_r] at hv
            exact lt_irrefl 0 hv
          · exact (hsign_pres v hvp hvq).1.mpr hv
    have hbij_neg : (Finset.univ.filter fun w : Fin n2 =>
        side2 (q2 (eV pe)) (q2 (eV qe)) (q2 w) < 0).card =
        (Finset.univ.filter fun v : V o =>
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) < 0).card := by
      refine Finset.card_bij (fun w _ => eV.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hw1 : q2 (eV pe) = p2 pe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw2 : q2 (eV qe) = p2 qe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw3 : q2 w = p2 (eV.symm w) := rfl
        rw [hw1, hw2, hw3] at hw
        by_cases hwp : eV.symm w = pe
        · exfalso
          rw [hwp, hside_self_l] at hw
          exact lt_irrefl 0 hw
        · by_cases hwq : eV.symm w = qe
          · exfalso
            rw [hwq, hside_self_r] at hw
            exact lt_irrefl 0 hw
          · exact (hsign_pres (eV.symm w) hwp hwq).2.mp hw
      · intro w1 _ w2 _ h
        exact eV.symm.injective h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨eV v, ?_, eV.symm_apply_apply v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hw1 : q2 (eV pe) = p2 pe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw2 : q2 (eV qe) = p2 qe := by dsimp [q2]; rw [eV.symm_apply_apply]
        have hw3 : q2 (eV v) = p2 v := by dsimp [q2]; rw [eV.symm_apply_apply]
        rw [hw1, hw2, hw3]
        by_cases hvp : v = pe
        · exfalso
          rw [hvp, hside_self_l] at hv
          exact lt_irrefl 0 hv
        · by_cases hvq : v = qe
          · exfalso
            rw [hvq, hside_self_r] at hv
            exact lt_irrefl 0 hv
          · exact (hsign_pres v hvp hvq).2.mpr hv
    have hbe := bal_total o e
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq.symm) with hdx_lt | hdx_gt
    · have hf1 : (Finset.univ.filter fun v : V o =>
          0 < side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v)) =
          Finset.univ.filter fun v : V o =>
            dy2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) < 0 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [pe, qe]
        rw [side2_eq_mul_dy2 _ _ _ hpq]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hf2 : (Finset.univ.filter fun v : V o =>
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) < 0) =
          Finset.univ.filter fun v : V o =>
            0 < dy2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [pe, qe]
        rw [side2_eq_mul_dy2 _ _ _ hpq]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      rw [hbij_pos, hbij_neg, hf1, hf2]
      exact ⟨hbe.2.1, hbe.1⟩
    · have hf1 : (Finset.univ.filter fun v : V o =>
          0 < side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v)) =
          Finset.univ.filter fun v : V o =>
            0 < dy2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [pe, qe]
        rw [side2_eq_mul_dy2 _ _ _ hpq]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hf2 : (Finset.univ.filter fun v : V o =>
          side2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) < 0) =
          Finset.univ.filter fun v : V o =>
            dy2 (pos2 o o pe) (pos2 o o qe) (pos2 o o v) < 0 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [pe, qe]
        rw [side2_eq_mul_dy2 _ _ _ hpq]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      rw [hbij_pos, hbij_neg, hf1, hf2]
      exact ⟨hbe.1, hbe.2.1⟩

open Boundless.Problems.Reserve.HalvingPlanes

def mk3 (x y z : ℝ) : Point
  | 0 => x
  | 1 => y
  | 2 => z

lemma det3_abs_le {a b c : Point} {A B C : ℝ}
    (ha : ∀ i : Fin 3, |a i| ≤ A)
    (hb : ∀ i : Fin 3, |b i| ≤ B)
    (hc : ∀ i : Fin 3, |c i| ≤ C) :
    |det3 a b c| ≤ 6 * A * B * C := by
  have hA : 0 ≤ A := (abs_nonneg (a 0)).trans (ha 0)
  have hB : 0 ≤ B := (abs_nonneg (b 0)).trans (hb 0)
  have hC : 0 ≤ C := (abs_nonneg (c 0)).trans (hc 0)
  unfold det3
  have h1 : |a 0 * (b 1 * c 2 - b 2 * c 1)| ≤ 2 * (A * B * C) := by
    rw [abs_mul]
    have hbc : |b 1 * c 2 - b 2 * c 1| ≤ 2 * (B * C) := by
      calc |b 1 * c 2 - b 2 * c 1| ≤ |b 1 * c 2| + |b 2 * c 1| := abs_sub _ _
        _ = |b 1| * |c 2| + |b 2| * |c 1| := by rw [abs_mul, abs_mul]
        _ ≤ B * C + B * C := by gcongr <;> [exact hb 1; exact hc 2; exact hb 2; exact hc 1]
        _ = 2 * (B * C) := by ring
    calc |a 0| * |b 1 * c 2 - b 2 * c 1| ≤ A * (2 * (B * C)) :=
          mul_le_mul (ha 0) hbc (abs_nonneg _) hA
      _ = 2 * (A * B * C) := by ring
  have h2 : |a 1 * (b 0 * c 2 - b 2 * c 0)| ≤ 2 * (A * B * C) := by
    rw [abs_mul]
    have hbc : |b 0 * c 2 - b 2 * c 0| ≤ 2 * (B * C) := by
      calc |b 0 * c 2 - b 2 * c 0| ≤ |b 0 * c 2| + |b 2 * c 0| := abs_sub _ _
        _ = |b 0| * |c 2| + |b 2| * |c 0| := by rw [abs_mul, abs_mul]
        _ ≤ B * C + B * C := by gcongr <;> [exact hb 0; exact hc 2; exact hb 2; exact hc 0]
        _ = 2 * (B * C) := by ring
    calc |a 1| * |b 0 * c 2 - b 2 * c 0| ≤ A * (2 * (B * C)) :=
          mul_le_mul (ha 1) hbc (abs_nonneg _) hA
      _ = 2 * (A * B * C) := by ring
  have h3 : |a 2 * (b 0 * c 1 - b 1 * c 0)| ≤ 2 * (A * B * C) := by
    rw [abs_mul]
    have hbc : |b 0 * c 1 - b 1 * c 0| ≤ 2 * (B * C) := by
      calc |b 0 * c 1 - b 1 * c 0| ≤ |b 0 * c 1| + |b 1 * c 0| := abs_sub _ _
        _ = |b 0| * |c 1| + |b 1| * |c 0| := by rw [abs_mul, abs_mul]
        _ ≤ B * C + B * C := by gcongr <;> [exact hb 0; exact hc 1; exact hb 1; exact hc 0]
        _ = 2 * (B * C) := by ring
    calc |a 2| * |b 0 * c 1 - b 1 * c 0| ≤ A * (2 * (B * C)) :=
          mul_le_mul (ha 2) hbc (abs_nonneg _) hA
      _ = 2 * (A * B * C) := by ring
  calc |a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0)|
      ≤ |a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)| +
        |a 2 * (b 0 * c 1 - b 1 * c 0)| := abs_add_le _ _
    _ ≤ |a 0 * (b 1 * c 2 - b 2 * c 1)| + |a 1 * (b 0 * c 2 - b 2 * c 0)| +
        |a 2 * (b 0 * c 1 - b 1 * c 0)| := add_le_add (abs_sub _ _) (le_refl _)
    _ ≤ 2 * (A * B * C) + 2 * (A * B * C) + 2 * (A * B * C) := by linarith
    _ = 6 * A * B * C := by ring

lemma det3_shift_bound {u1 u2 u3 v1 v2 v3 : Point} {M d : ℝ}
    (_hM : 0 ≤ M) (_hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hv1 : ∀ i : Fin 3, |v1 i| ≤ M) (hv2 : ∀ i : Fin 3, |v2 i| ≤ M)
    (hv3 : ∀ i : Fin 3, |v3 i| ≤ M)
    (he1 : ∀ i : Fin 3, |u1 i - v1 i| ≤ d) (he2 : ∀ i : Fin 3, |u2 i - v2 i| ≤ d)
    (he3 : ∀ i : Fin 3, |u3 i - v3 i| ≤ d) :
    |det3 u1 u2 u3 - det3 v1 v2 v3| ≤ 18 * (M + 1) ^ 2 * d := by
  have htel : det3 u1 u2 u3 - det3 v1 v2 v3 =
      det3 (u1 - v1) u2 u3 + det3 v1 (u2 - v2) u3 + det3 v1 v2 (u3 - v3) := by
    unfold det3
    simp only [Pi.sub_apply]
    ring
  have hu2 : ∀ i : Fin 3, |u2 i| ≤ M + 1 := fun i => by
    calc |u2 i| = |v2 i + (u2 i - v2 i)| := by ring_nf
      _ ≤ |v2 i| + |u2 i - v2 i| := abs_add_le _ _
      _ ≤ M + d := add_le_add (hv2 i) (he2 i)
      _ ≤ M + 1 := by linarith
  have hu3 : ∀ i : Fin 3, |u3 i| ≤ M + 1 := fun i => by
    calc |u3 i| = |v3 i + (u3 i - v3 i)| := by ring_nf
      _ ≤ |v3 i| + |u3 i - v3 i| := abs_add_le _ _
      _ ≤ M + d := add_le_add (hv3 i) (he3 i)
      _ ≤ M + 1 := by linarith
  have hv1' : ∀ i : Fin 3, |v1 i| ≤ M + 1 := fun i => (hv1 i).trans (by linarith)
  have hv2' : ∀ i : Fin 3, |v2 i| ≤ M + 1 := fun i => (hv2 i).trans (by linarith)
  have ht1 : |det3 (u1 - v1) u2 u3| ≤ 6 * d * (M + 1) * (M + 1) :=
    det3_abs_le (fun i => by simpa using he1 i) hu2 hu3
  have ht2 : |det3 v1 (u2 - v2) u3| ≤ 6 * (M + 1) * d * (M + 1) :=
    det3_abs_le hv1' (fun i => by simpa using he2 i) hu3
  have ht3 : |det3 v1 v2 (u3 - v3)| ≤ 6 * (M + 1) * (M + 1) * d :=
    det3_abs_le hv1' hv2' (fun i => by simpa using he3 i)
  rw [htel]
  calc |det3 (u1 - v1) u2 u3 + det3 v1 (u2 - v2) u3 + det3 v1 v2 (u3 - v3)|
      ≤ |det3 (u1 - v1) u2 u3 + det3 v1 (u2 - v2) u3| + |det3 v1 v2 (u3 - v3)| := abs_add_le _ _
    _ ≤ |det3 (u1 - v1) u2 u3| + |det3 v1 (u2 - v2) u3| + |det3 v1 v2 (u3 - v3)| :=
        add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ 6 * d * (M + 1) * (M + 1) + 6 * (M + 1) * d * (M + 1) +
        6 * (M + 1) * (M + 1) * d := by linarith
    _ = 18 * (M + 1) ^ 2 * d := by ring

lemma vandermonde4_ne_zero {d0 d1 d2 d3 dmin dmax R : ℝ} {k0 k1 k2 k3 : ℕ}
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h03 : k0 ≠ k3)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (hdmin : 0 < dmin) (hR : 3 * dmax / dmin + 1 ≤ R)
    (ha0 : dmin ≤ |d0| ∧ |d0| ≤ dmax) (ha1 : dmin ≤ |d1| ∧ |d1| ≤ dmax)
    (ha2 : dmin ≤ |d2| ∧ |d2| ≤ dmax) (ha3 : dmin ≤ |d3| ∧ |d3| ≤ dmax) :
    dmin ≤ |d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 + d3 * R ^ k3| := by
  have hdm0 : 0 ≤ dmax := hdmin.le.trans (ha0.1.trans ha0.2)
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 3 * dmax / dmin := div_nonneg (by linarith) hdmin.le
    linarith
  have hbase : dmin * R - 3 * dmax ≥ dmin := by
    have h2 : (3 * dmax / dmin + 1) * dmin = 3 * dmax + dmin := by field_simp [hdmin.ne']
    nlinarith
  have hstep : ∀ {dm dn1 dn2 dn3 : ℝ} {km kn1 kn2 kn3 : ℕ},
      kn1 < km → kn2 < km → kn3 < km →
      dmin ≤ |dm| → |dn1| ≤ dmax → |dn2| ≤ dmax → |dn3| ≤ dmax →
      dmin ≤ |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| := by
    intro dm dn1 dn2 dn3 km kn1 kn2 kn3 hk1 hk2 hk3 hdm hdn1 hdn2 hdn3
    have hpow1 : R ^ kn1 ≤ R ^ (km - 1) := pow_le_pow_right₀ hR1 (by omega)
    have hpow2 : R ^ kn2 ≤ R ^ (km - 1) := pow_le_pow_right₀ hR1 (by omega)
    have hpow3 : R ^ kn3 ≤ R ^ (km - 1) := pow_le_pow_right₀ hR1 (by omega)
    have hpow_m : R ^ km = R * R ^ (km - 1) := by
      rw [← pow_succ' R (km - 1), show km - 1 + 1 = km by omega]
    have hRm : 1 ≤ R ^ (km - 1) := one_le_pow₀ hR1
    have htri : |dm * R ^ km| - |dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| ≤
        |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| := by
      have ht := abs_add_le (dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3)
        (-(dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3))
      have heq : dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3 +
          -(dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3) = dm * R ^ km := by ring
      rw [heq, abs_neg] at ht
      linarith
    have hlead : dmin * R * R ^ (km - 1) ≤ |dm * R ^ km| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hR1) _), hpow_m]
      have hpos : 0 ≤ R * R ^ (km - 1) :=
        mul_nonneg (zero_le_one.trans hR1) (pow_nonneg (zero_le_one.trans hR1) _)
      calc dmin * R * R ^ (km - 1) = dmin * (R * R ^ (km - 1)) := by ring
        _ ≤ |dm| * (R * R ^ (km - 1)) := mul_le_mul_of_nonneg_right hdm hpos
    have htail : |dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| ≤
        3 * dmax * R ^ (km - 1) := by
      have hR0 : ∀ k : ℕ, 0 ≤ R ^ k := fun k => pow_nonneg (zero_le_one.trans hR1) k
      calc |dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3|
          ≤ |dn1 * R ^ kn1 + dn2 * R ^ kn2| + |dn3 * R ^ kn3| := abs_add_le _ _
        _ ≤ |dn1 * R ^ kn1| + |dn2 * R ^ kn2| + |dn3 * R ^ kn3| :=
            add_le_add (abs_add_le _ _) (le_refl _)
        _ = |dn1| * R ^ kn1 + |dn2| * R ^ kn2 + |dn3| * R ^ kn3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hR0 _),
              abs_of_nonneg (hR0 _), abs_of_nonneg (hR0 _)]
        _ ≤ dmax * R ^ (km - 1) + dmax * R ^ (km - 1) + dmax * R ^ (km - 1) := by gcongr
        _ = 3 * dmax * R ^ (km - 1) := by ring
    calc dmin = dmin * 1 := (mul_one dmin).symm
      _ ≤ dmin * R ^ (km - 1) := mul_le_mul_of_nonneg_left hRm hdmin.le
      _ ≤ (dmin * R - 3 * dmax) * R ^ (km - 1) := by nlinarith
      _ = dmin * R * R ^ (km - 1) - 3 * dmax * R ^ (km - 1) := by ring
      _ ≤ |dm * R ^ km| - |dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| := by linarith
      _ ≤ |dm * R ^ km + dn1 * R ^ kn1 + dn2 * R ^ kn2 + dn3 * R ^ kn3| := htri
  let m := max (max k0 k1) (max k2 k3)
  have hm : k0 = m ∨ k1 = m ∨ k2 = m ∨ k3 = m := by omega
  rcases hm with h | h | h | h
  · exact hstep (by omega) (by omega) (by omega) ha0.1 ha1.2 ha2.2 ha3.2
  · rw [show d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 + d3 * R ^ k3 =
      d1 * R ^ k1 + d0 * R ^ k0 + d2 * R ^ k2 + d3 * R ^ k3 by ring]
    exact hstep (by omega) (by omega) (by omega) ha1.1 ha0.2 ha2.2 ha3.2
  · rw [show d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 + d3 * R ^ k3 =
      d2 * R ^ k2 + d0 * R ^ k0 + d1 * R ^ k1 + d3 * R ^ k3 by ring]
    exact hstep (by omega) (by omega) (by omega) ha2.1 ha0.2 ha1.2 ha3.2
  · rw [show d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 + d3 * R ^ k3 =
      d3 * R ^ k3 + d0 * R ^ k0 + d1 * R ^ k1 + d2 * R ^ k2 by ring]
    exact hstep (by omega) (by omega) (by omega) ha3.1 ha0.2 ha1.2 ha2.2

lemma det3_vandermonde_4_xy {m : ℕ} (v : Fin m → Pt2) (μ R dmin dmax : ℝ)
    (hμ : 0 < μ) (hdmin : 0 < dmin) (hR : 3 * dmax / dmin + 1 ≤ R)
    (hbnd : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
      dmin ≤ |side2 (v a) (v b) (v c)| ∧ |side2 (v a) (v b) (v c)| ≤ dmax)
    {i0 i1 i2 i3 : Fin m}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    let p : Fin m → Point := fun i => mk3 (v i).1 (v i).2 (μ * R ^ (i : ℕ))
    det3 (p i1 - p i0) (p i2 - p i0) (p i3 - p i0) ≠ 0 := by
  intro p
  have hexp : det3 (p i1 - p i0) (p i2 - p i0) (p i3 - p i0) =
      μ * ((-side2 (v i1) (v i2) (v i3)) * R ^ (i0 : ℕ) +
        (side2 (v i0) (v i2) (v i3)) * R ^ (i1 : ℕ) +
        (-side2 (v i0) (v i1) (v i3)) * R ^ (i2 : ℕ) +
        (side2 (v i0) (v i1) (v i2)) * R ^ (i3 : ℕ)) := by
    unfold det3 side2 det2 p mk3
    simp only [Pi.sub_apply]
    ring
  rw [hexp]
  refine mul_ne_zero hμ.ne' ?_
  have h123 := hbnd i1 i2 i3 h12 h13 h23
  have h023 := hbnd i0 i2 i3 h02 h03 h23
  have h013 := hbnd i0 i1 i3 h01 h03 h13
  have h012 := hbnd i0 i1 i2 h01 h02 h12
  have h123' : dmin ≤ |-side2 (v i1) (v i2) (v i3)| ∧ |-side2 (v i1) (v i2) (v i3)| ≤ dmax := by
    simpa [abs_neg] using h123
  have h013' : dmin ≤ |-side2 (v i0) (v i1) (v i3)| ∧ |-side2 (v i0) (v i1) (v i3)| ≤ dmax := by
    simpa [abs_neg] using h013
  have hge := vandermonde4_ne_zero
    (fun h => h01 (Fin.ext h)) (fun h => h02 (Fin.ext h)) (fun h => h03 (Fin.ext h))
    (fun h => h12 (Fin.ext h)) (fun h => h13 (Fin.ext h)) (fun h => h23 (Fin.ext h))
    hdmin hR h123' h023 h013' h012
  intro h0
  rw [h0, abs_zero] at hge
  linarith

lemma det3_vandermonde_4_yz {m : ℕ} (v : Fin m → Pt2) (μ R dmin dmax : ℝ)
    (hμ : 0 < μ) (hdmin : 0 < dmin) (hR : 3 * dmax / dmin + 1 ≤ R)
    (hbnd : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
      dmin ≤ |side2 (v a) (v b) (v c)| ∧ |side2 (v a) (v b) (v c)| ≤ dmax)
    {i0 i1 i2 i3 : Fin m}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    let p : Fin m → Point := fun i => mk3 (μ * R ^ (i : ℕ)) (v i).1 (v i).2
    det3 (p i1 - p i0) (p i2 - p i0) (p i3 - p i0) ≠ 0 := by
  intro p
  let q : Fin m → Point := fun i => mk3 (v i).1 (v i).2 (μ * R ^ (i : ℕ))
  have hcyc : det3 (p i1 - p i0) (p i2 - p i0) (p i3 - p i0) =
      det3 (q i1 - q i0) (q i2 - q i0) (q i3 - q i0) := by
    unfold det3 p q mk3
    simp only [Pi.sub_apply]
    ring
  rw [hcyc]
  exact det3_vandermonde_4_xy v μ R dmin dmax hμ hdmin hR hbnd h01 h02 h03 h12 h13 h23

def etaB (n2 : ℕ) : ℝ := 1 / (8 * ((n2 + 2 : ℕ) : ℝ) ^ 4)

def zB (m n2 : ℕ) (r : Fin (n2 + 1)) : ℝ :=
  if r.1 < m then ((r.1 + 1 : ℕ) : ℝ) else -(((r.1 - m : ℕ) : ℝ) + 1 / 2)

def yB (m n2 : ℕ) (r : Fin (n2 + 1)) : ℝ :=
  if r.1 < m then 1 + etaB n2 * (zB m n2 r) ^ 2 else -(1 + etaB n2 * (zB m n2 r) ^ 2)

def dB (m n2 : ℕ) (r s : Fin (n2 + 1)) : ℝ :=
  yB m n2 r * zB m n2 s - zB m n2 r * yB m n2 s

lemma etaB_pos (n2 : ℕ) : 0 < etaB n2 := by
  unfold etaB
  positivity

lemma etaB_bounds (n2 : ℕ) :
    etaB n2 * ((n2 : ℝ) + 2) ^ 4 = 1 / 8 ∧
    etaB n2 * ((n2 : ℝ) + 2) ^ 2 ≤ 1 / 8 := by
  unfold etaB
  have h1 : (2 : ℝ) ≤ ((n2 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n2 + 2 by omega)
  have hcast : ((n2 + 2 : ℕ) : ℝ) = (n2 : ℝ) + 2 := by push_cast; ring
  have hne : (n2 : ℝ) + 2 ≠ 0 := by linarith
  rw [hcast]
  constructor
  · field_simp [hne]
  · have hpow : ((n2 : ℝ) + 2) ^ 2 ≤ ((n2 : ℝ) + 2) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc 1 / (8 * ((n2 : ℝ) + 2) ^ 4) * ((n2 : ℝ) + 2) ^ 2
        ≤ 1 / (8 * ((n2 : ℝ) + 2) ^ 4) * ((n2 : ℝ) + 2) ^ 4 := by gcongr
      _ = 1 / 8 := by field_simp [hne]

lemma zB_abs_bnd {m n2 : ℕ} (hm : n2 = 2 * m) (r : Fin (n2 + 1)) :
    1 / 2 ≤ |zB m n2 r| ∧ |zB m n2 r| ≤ (n2 : ℝ) + 1 := by
  unfold zB
  split_ifs with hr
  · have h0 : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_pos h0]
    have h1 : (1 : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r.1 + 1 by omega)
    have h2 : ((r.1 + 1 : ℕ) : ℝ) ≤ (n2 : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_of_lt r.2
    exact ⟨by linarith, h2⟩
  · have hpos : (0 : ℝ) < ((r.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
    rw [abs_neg, abs_of_pos hpos]
    have hrm : r.1 - m ≤ n2 := by omega
    have h2 : ((r.1 - m : ℕ) : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hrm
    constructor <;> linarith

lemma yB_abs_bnd {m n2 : ℕ} (hm : n2 = 2 * m) (r : Fin (n2 + 1)) :
    1 ≤ |yB m n2 r| ∧ |yB m n2 r| ≤ 2 := by
  have hz := zB_abs_bnd hm r
  have he := etaB_pos n2
  have heb := (etaB_bounds n2).2
  have hz2 : (zB m n2 r) ^ 2 ≤ ((n2 : ℝ) + 2) ^ 2 := by
    have ha : |zB m n2 r| ≤ (n2 : ℝ) + 2 := hz.2.trans (by linarith)
    nlinarith [sq_abs (zB m n2 r), abs_nonneg (zB m n2 r)]
  have hsq : 0 ≤ etaB n2 * (zB m n2 r) ^ 2 ∧ etaB n2 * (zB m n2 r) ^ 2 ≤ 1 / 8 := by
    refine ⟨mul_nonneg he.le (sq_nonneg _), ?_⟩
    exact (mul_le_mul_of_nonneg_left hz2 he.le).trans heb
  unfold yB
  split_ifs
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [abs_neg, abs_of_nonneg (by linarith)]
    constructor <;> linarith

lemma zB_abs_gap {m n2 : ℕ} (r s : Fin (n2 + 1)) (hrs : r ≠ s) :
    1 / 2 ≤ |(|zB m n2 r| - |zB m n2 s|)| := by
  unfold zB
  split_ifs with hr hs hs
  · have hpos1 : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((s.1 + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_pos hpos1, abs_of_pos hpos2]
    have hne : r.1 + 1 ≠ s.1 + 1 := fun h => hrs (Fin.ext (by omega))
    exact le_trans (by norm_num) (nat_ne_abs_sub_ge_one hne)
  · have hpos1 : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((s.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
    rw [abs_of_pos hpos1, abs_neg, abs_of_pos hpos2]
    have heq : 2 * (((r.1 + 1 : ℕ) : ℝ) - (((s.1 - m : ℕ) : ℝ) + 1 / 2)) =
        2 * ((((r.1 + 1 : ℕ) : ℤ) - ((s.1 - m : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1 := by
      push_cast
      ring
    have h1 := int_odd_abs_ge_one (((r.1 + 1 : ℕ) : ℤ) - ((s.1 - m : ℕ) : ℤ) - 1)
    have h2 : (1 : ℝ) ≤ |2 * (((r.1 + 1 : ℕ) : ℝ) - (((s.1 - m : ℕ) : ℝ) + 1 / 2))| := by
      rw [heq]
      exact h1
    rw [abs_mul, abs_two] at h2
    linarith
  · have hpos1 : (0 : ℝ) < ((r.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
    have hpos2 : (0 : ℝ) < ((s.1 + 1 : ℕ) : ℝ) := by positivity
    rw [abs_neg, abs_of_pos hpos1, abs_of_pos hpos2]
    have heq : 2 * ((((r.1 - m : ℕ) : ℝ) + 1 / 2) - ((s.1 + 1 : ℕ) : ℝ)) =
        2 * ((((r.1 - m : ℕ) : ℤ) - ((s.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 := by
      push_cast
      ring
    have h1 := int_odd_abs_ge_one (((r.1 - m : ℕ) : ℤ) - ((s.1 + 1 : ℕ) : ℤ))
    have h2 : (1 : ℝ) ≤ |2 * ((((r.1 - m : ℕ) : ℝ) + 1 / 2) - ((s.1 + 1 : ℕ) : ℝ))| := by
      rw [heq]
      exact h1
    rw [abs_mul, abs_two] at h2
    linarith
  · have hpos1 : (0 : ℝ) < ((r.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
    have hpos2 : (0 : ℝ) < ((s.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
    rw [abs_neg, abs_of_pos hpos1, abs_neg, abs_of_pos hpos2]
    have hne : r.1 - m ≠ s.1 - m := fun h => hrs (Fin.ext (by omega))
    have h1 := nat_ne_abs_sub_ge_one hne
    have hsub : (((r.1 - m : ℕ) : ℝ) + 1 / 2) - (((s.1 - m : ℕ) : ℝ) + 1 / 2) =
        ((r.1 - m : ℕ) : ℝ) - ((s.1 - m : ℕ) : ℝ) := by ring
    rw [hsub]
    exact le_trans (by norm_num) h1

lemma zB_sub_ge_one_same {m n2 : ℕ} {r s : Fin (n2 + 1)} (hrs : r ≠ s)
    (hbranch : (r.1 < m ∧ s.1 < m) ∨ (m ≤ r.1 ∧ m ≤ s.1)) :
    1 ≤ |zB m n2 r - zB m n2 s| := by
  unfold zB
  rcases hbranch with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · simp only [hr, hs, ↓reduceIte]
    exact nat_ne_abs_sub_ge_one (fun h => hrs (Fin.ext (by omega)))
  · have hnr : ¬r.1 < m := not_lt.mpr hr
    have hns : ¬s.1 < m := not_lt.mpr hs
    simp only [hnr, hns, ↓reduceIte]
    have hsub : -(((r.1 - m : ℕ) : ℝ) + 1 / 2) - -(((s.1 - m : ℕ) : ℝ) + 1 / 2) =
        -(((r.1 - m : ℕ) : ℝ) - ((s.1 - m : ℕ) : ℝ)) := by ring
    rw [hsub, abs_neg]
    exact nat_ne_abs_sub_ge_one (fun h => hrs (Fin.ext (by omega)))

lemma yz_side2_bnd {m n2 : ℕ} (hm : n2 = 2 * m) {r0 r1 r2 : Fin (n2 + 1)}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    let vB : Fin (n2 + 1) → Pt2 := fun r => (yB m n2 r, zB m n2 r)
    etaB n2 ≤ |side2 (vB r0) (vB r1) (vB r2)| ∧
      |side2 (vB r0) (vB r1) (vB r2)| ≤ 16 * ((n2 : ℝ) + 2) := by
  intro vB
  have hswap12 : ∀ a b c : Pt2, side2 a b c = -side2 b a c := fun a b c => by
    unfold side2 det2; ring
  have hswap23 : ∀ a b c : Pt2, side2 a b c = -side2 a c b := fun a b c => by
    unfold side2 det2; ring
  have heta : 0 < etaB n2 := etaB_pos n2
  have heb := (etaB_bounds n2).2
  have hz0 := zB_abs_bnd hm r0
  have hz1 := zB_abs_bnd hm r1
  have hz2 := zB_abs_bnd hm r2
  have hy0 := yB_abs_bnd hm r0
  have hy1 := yB_abs_bnd hm r1
  have hy2 := yB_abs_bnd hm r2
  have hyB_lt : ∀ u : Fin (n2 + 1), u.1 < m →
      yB m n2 u = 1 + etaB n2 * (zB m n2 u) ^ 2 := fun u hu => by unfold yB; simp [hu]
  have hyB_ge : ∀ u : Fin (n2 + 1), m ≤ u.1 →
      yB m n2 u = -(1 + etaB n2 * (zB m n2 u) ^ 2) := fun u hu => by
    unfold yB; simp [not_lt.mpr hu]
  have heta_le1 : etaB n2 ≤ 1 := by
    unfold etaB
    have h1 : (1 : ℝ) ≤ 8 * ((n2 + 2 : ℕ) : ℝ) ^ 4 := by
      have hcast : ((n2 + 2 : ℕ) : ℝ) = (n2 : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hn0 : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
      have h2 : (2 : ℝ) ≤ (n2 : ℝ) + 2 := by linarith
      have h4 : (16 : ℝ) ≤ ((n2 : ℝ) + 2) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ ((n2 : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      linarith
    exact div_le_one_of_le₀ h1 (by positivity)
  constructor
  · have hsame3 : ∀ a b c : Fin (n2 + 1), a ≠ b → a ≠ c → b ≠ c →
        ((a.1 < m ∧ b.1 < m ∧ c.1 < m) ∨ (m ≤ a.1 ∧ m ≤ b.1 ∧ m ≤ c.1)) →
        etaB n2 ≤ |side2 (vB a) (vB b) (vB c)| := by
      intro a b c hab hac hbc hbr
      rcases hbr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · have hid : side2 (vB a) (vB b) (vB c) =
            etaB n2 * (zB m n2 b - zB m n2 a) * (zB m n2 c - zB m n2 a) *
              (zB m n2 b - zB m n2 c) := by
          dsimp only [vB]
          unfold side2 det2
          rw [hyB_lt a ha, hyB_lt b hb, hyB_lt c hc]
          ring
        rw [hid, abs_mul, abs_mul, abs_mul, abs_of_pos heta]
        have g1 := zB_sub_ge_one_same hab.symm (Or.inl ⟨hb, ha⟩)
        have g2 := zB_sub_ge_one_same hac.symm (Or.inl ⟨hc, ha⟩)
        have g3 := zB_sub_ge_one_same hbc (Or.inl ⟨hb, hc⟩)
        calc etaB n2 = etaB n2 * 1 * 1 * 1 := by ring
          _ ≤ etaB n2 * |zB m n2 b - zB m n2 a| * |zB m n2 c - zB m n2 a| *
              |zB m n2 b - zB m n2 c| := by gcongr
      · have hid : side2 (vB a) (vB b) (vB c) =
            -etaB n2 * (zB m n2 b - zB m n2 a) * (zB m n2 c - zB m n2 a) *
              (zB m n2 b - zB m n2 c) := by
          dsimp only [vB]
          unfold side2 det2
          rw [hyB_ge a ha, hyB_ge b hb, hyB_ge c hc]
          ring
        rw [hid, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos heta]
        have g1 := zB_sub_ge_one_same hab.symm (Or.inr ⟨hb, ha⟩)
        have g2 := zB_sub_ge_one_same hac.symm (Or.inr ⟨hc, ha⟩)
        have g3 := zB_sub_ge_one_same hbc (Or.inr ⟨hb, hc⟩)
        calc etaB n2 = etaB n2 * 1 * 1 * 1 := by ring
          _ ≤ etaB n2 * |zB m n2 b - zB m n2 a| * |zB m n2 c - zB m n2 a| *
              |zB m n2 b - zB m n2 c| := by gcongr
    have hsplit21 : ∀ a b c : Fin (n2 + 1), a ≠ b →
        ((a.1 < m ∧ b.1 < m ∧ m ≤ c.1) ∨ (m ≤ a.1 ∧ m ≤ b.1 ∧ c.1 < m)) →
        etaB n2 ≤ |side2 (vB a) (vB b) (vB c)| := by
      intro a b c hab hbr
      have hza := zB_abs_bnd hm a
      have hzb := zB_abs_bnd hm b
      have hzc := zB_abs_bnd hm c
      have hba : |zB m n2 b + zB m n2 a| ≤ (n2 : ℝ) + 2 := by
        rw [abs_le] at hza hzb ⊢
        unfold zB at hza hzb ⊢
        rcases hbr with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
        · simp only [ha, hb, ↓reduceIte] at hza hzb ⊢
          have ha2 : ((a.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt ha
          have hb2 : ((b.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hb
          have hn : (n2 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
          constructor <;> linarith
        · simp only [not_lt.mpr ha, not_lt.mpr hb, ↓reduceIte] at hza hzb ⊢
          have h1 : ((a.1 - m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show a.1 - m ≤ m by omega)
          have h2 : ((b.1 - m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show b.1 - m ≤ m by omega)
          have hn : (n2 : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
          constructor <;> linarith
      have hca : |zB m n2 c - zB m n2 a| ≤ 2 * ((n2 : ℝ) + 2) := by
        calc |zB m n2 c - zB m n2 a| ≤ |zB m n2 c| + |zB m n2 a| := abs_sub _ _
          _ ≤ ((n2 : ℝ) + 1) + ((n2 : ℝ) + 1) := add_le_add hzc.2 hza.2
          _ ≤ 2 * ((n2 : ℝ) + 2) := by linarith
      have hprod : |etaB n2 * (zB m n2 b + zB m n2 a) * (zB m n2 c - zB m n2 a)| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos heta]
        calc etaB n2 * |zB m n2 b + zB m n2 a| * |zB m n2 c - zB m n2 a|
            ≤ etaB n2 * ((n2 : ℝ) + 2) * (2 * ((n2 : ℝ) + 2)) := by gcongr
          _ = 2 * (etaB n2 * ((n2 : ℝ) + 2) ^ 2) := by ring
          _ ≤ 2 * (1 / 8) := by gcongr
          _ = 1 / 4 := by norm_num
      rcases hbr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · have hid : side2 (vB a) (vB b) (vB c) =
            (zB m n2 b - zB m n2 a) * (etaB n2 * (zB m n2 b + zB m n2 a) *
              (zB m n2 c - zB m n2 a) + (2 + etaB n2 * (zB m n2 a) ^ 2 +
                etaB n2 * (zB m n2 c) ^ 2)) := by
          dsimp only [vB]
          unfold side2 det2
          rw [hyB_lt a ha, hyB_lt b hb, hyB_ge c hc]
          ring
        rw [hid, abs_mul]
        have g1 := zB_sub_ge_one_same hab.symm (Or.inl ⟨hb, ha⟩)
        have h2 : 1 ≤ |etaB n2 * (zB m n2 b + zB m n2 a) * (zB m n2 c - zB m n2 a) +
            (2 + etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2)| := by
          rw [abs_le] at hprod
          have hpos_sq : 0 ≤ etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2 := by
            positivity [heta.le]
          rw [abs_of_nonneg (by linarith)]
          linarith
        calc etaB n2 ≤ 1 := heta_le1
          _ = 1 * 1 := (one_mul 1).symm
          _ ≤ |zB m n2 b - zB m n2 a| *
              |etaB n2 * (zB m n2 b + zB m n2 a) * (zB m n2 c - zB m n2 a) +
                (2 + etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2)| := by gcongr
      · have hid : side2 (vB a) (vB b) (vB c) =
            (zB m n2 b - zB m n2 a) * (-etaB n2 * (zB m n2 b + zB m n2 a) *
              (zB m n2 c - zB m n2 a) - (2 + etaB n2 * (zB m n2 a) ^ 2 +
                etaB n2 * (zB m n2 c) ^ 2)) := by
          dsimp only [vB]
          unfold side2 det2
          rw [hyB_ge a ha, hyB_ge b hb, hyB_lt c hc]
          ring
        rw [hid, abs_mul]
        have g1 := zB_sub_ge_one_same hab.symm (Or.inr ⟨hb, ha⟩)
        have h2 : 1 ≤ |-etaB n2 * (zB m n2 b + zB m n2 a) * (zB m n2 c - zB m n2 a) -
            (2 + etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2)| := by
          rw [abs_le] at hprod
          have hpos_sq : 0 ≤ etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2 := by
            positivity [heta.le]
          rw [abs_of_neg (by linarith)]
          linarith
        calc etaB n2 ≤ 1 := heta_le1
          _ = 1 * 1 := (one_mul 1).symm
          _ ≤ |zB m n2 b - zB m n2 a| *
              |-etaB n2 * (zB m n2 b + zB m n2 a) * (zB m n2 c - zB m n2 a) -
                (2 + etaB n2 * (zB m n2 a) ^ 2 + etaB n2 * (zB m n2 c) ^ 2)| := by gcongr
    by_cases hr0 : r0.1 < m <;> by_cases hr1 : r1.1 < m <;> by_cases hr2 : r2.1 < m
    · exact hsame3 r0 r1 r2 h01 h02 h12 (Or.inl ⟨hr0, hr1, hr2⟩)
    · exact hsplit21 r0 r1 r2 h01 (Or.inl ⟨hr0, hr1, not_lt.mp hr2⟩)
    · rw [hswap23 (vB r0) (vB r1) (vB r2), abs_neg]
      exact hsplit21 r0 r2 r1 h02 (Or.inl ⟨hr0, hr2, not_lt.mp hr1⟩)
    · rw [hswap12 (vB r0) (vB r1) (vB r2), hswap23 (vB r1) (vB r0) (vB r2), abs_neg, abs_neg]
      exact hsplit21 r1 r2 r0 h12 (Or.inr ⟨not_lt.mp hr1, not_lt.mp hr2, hr0⟩)
    · rw [hswap12 (vB r0) (vB r1) (vB r2), hswap23 (vB r1) (vB r0) (vB r2), abs_neg, abs_neg]
      exact hsplit21 r1 r2 r0 h12 (Or.inl ⟨hr1, hr2, not_lt.mp hr0⟩)
    · rw [hswap23 (vB r0) (vB r1) (vB r2), abs_neg]
      exact hsplit21 r0 r2 r1 h02 (Or.inr ⟨not_lt.mp hr0, not_lt.mp hr2, hr1⟩)
    · exact hsplit21 r0 r1 r2 h01 (Or.inr ⟨not_lt.mp hr0, not_lt.mp hr1, hr2⟩)
    · exact hsame3 r0 r1 r2 h01 h02 h12 (Or.inr ⟨not_lt.mp hr0, not_lt.mp hr1, not_lt.mp hr2⟩)
  · dsimp only [vB]
    unfold side2 det2
    have dy10 : |yB m n2 r1 - yB m n2 r0| ≤ 4 := by
      calc |yB m n2 r1 - yB m n2 r0| ≤ |yB m n2 r1| + |yB m n2 r0| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add hy1.2 hy0.2
        _ = 4 := by norm_num
    have dy20 : |yB m n2 r2 - yB m n2 r0| ≤ 4 := by
      calc |yB m n2 r2 - yB m n2 r0| ≤ |yB m n2 r2| + |yB m n2 r0| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add hy2.2 hy0.2
        _ = 4 := by norm_num
    have dz10 : |zB m n2 r1 - zB m n2 r0| ≤ 2 * ((n2 : ℝ) + 2) := by
      calc |zB m n2 r1 - zB m n2 r0| ≤ |zB m n2 r1| + |zB m n2 r0| := abs_sub _ _
        _ ≤ ((n2 : ℝ) + 1) + ((n2 : ℝ) + 1) := add_le_add hz1.2 hz0.2
        _ ≤ 2 * ((n2 : ℝ) + 2) := by linarith
    have dz20 : |zB m n2 r2 - zB m n2 r0| ≤ 2 * ((n2 : ℝ) + 2) := by
      calc |zB m n2 r2 - zB m n2 r0| ≤ |zB m n2 r2| + |zB m n2 r0| := abs_sub _ _
        _ ≤ ((n2 : ℝ) + 1) + ((n2 : ℝ) + 1) := add_le_add hz2.2 hz0.2
        _ ≤ 2 * ((n2 : ℝ) + 2) := by linarith
    calc |(yB m n2 r1 - yB m n2 r0) * (zB m n2 r2 - zB m n2 r0) -
          (zB m n2 r1 - zB m n2 r0) * (yB m n2 r2 - yB m n2 r0)|
        ≤ |(yB m n2 r1 - yB m n2 r0) * (zB m n2 r2 - zB m n2 r0)| +
          |(zB m n2 r1 - zB m n2 r0) * (yB m n2 r2 - yB m n2 r0)| := abs_sub _ _
      _ = |yB m n2 r1 - yB m n2 r0| * |zB m n2 r2 - zB m n2 r0| +
          |zB m n2 r1 - zB m n2 r0| * |yB m n2 r2 - yB m n2 r0| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * (2 * ((n2 : ℝ) + 2)) + 2 * ((n2 : ℝ) + 2) * 4 := by gcongr
      _ = 16 * ((n2 : ℝ) + 2) := by ring

lemma dB_formula {m n2 : ℕ} (hm : n2 = 2 * m) (r s : Fin (n2 + 1)) :
    dB m n2 r s = zB m n2 r * zB m n2 s * (|zB m n2 s| - |zB m n2 r|) *
      (1 / (|zB m n2 r| * |zB m n2 s|) - etaB n2) := by
  have hy_eq : ∀ u : Fin (n2 + 1),
      yB m n2 u = zB m n2 u * (1 / |zB m n2 u| + etaB n2 * |zB m n2 u|) := by
    intro u
    unfold yB zB
    split_ifs
    · have hp : (0 : ℝ) < ((u.1 + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_pos hp]
      field_simp [hp.ne']
    · have hp : (0 : ℝ) < ((u.1 - m : ℕ) : ℝ) + 1 / 2 := by positivity
      rw [abs_neg, abs_of_pos hp]
      field_simp [hp.ne']
  have hzr := zB_abs_bnd hm r
  have hzs := zB_abs_bnd hm s
  have hrne : |zB m n2 r| ≠ 0 := by linarith
  have hsne : |zB m n2 s| ≠ 0 := by linarith
  unfold dB
  rw [hy_eq r, hy_eq s]
  field_simp [hrne, hsne]
  ring

lemma dB_bnd_sign {m n2 : ℕ} (hm : n2 = 2 * m) {r s : Fin (n2 + 1)} (hrs : r ≠ s) :
    1 / (16 * ((n2 : ℝ) + 2) ^ 2) ≤ |dB m n2 r s| ∧
    (0 < dB m n2 r s ↔ 0 < zB m n2 r * zB m n2 s * (|zB m n2 s| - |zB m n2 r|)) ∧
    (dB m n2 r s < 0 ↔ zB m n2 r * zB m n2 s * (|zB m n2 s| - |zB m n2 r|) < 0) := by
  have hzr := zB_abs_bnd hm r
  have hzs := zB_abs_bnd hm s
  have hgap := zB_abs_gap (m := m) r s hrs
  have hgap' : 1 / 2 ≤ |(|zB m n2 s| - |zB m n2 r|)| := by rw [abs_sub_comm]; exact hgap
  have hprod : |zB m n2 r| * |zB m n2 s| ≤ ((n2 : ℝ) + 2) ^ 2 := by
    nlinarith [hzr.1, hzr.2, hzs.1, hzs.2]
  have hr_pos : 0 < |zB m n2 r| := by linarith [hzr.1]
  have hs_pos : 0 < |zB m n2 s| := by linarith [hzs.1]
  have hpos_prod : 0 < |zB m n2 r| * |zB m n2 s| := mul_pos hr_pos hs_pos
  have hfac : 1 / (2 * ((n2 : ℝ) + 2) ^ 2) ≤ 1 / (|zB m n2 r| * |zB m n2 s|) - etaB n2 := by
    have h1 : 1 / ((n2 : ℝ) + 2) ^ 2 ≤ 1 / (|zB m n2 r| * |zB m n2 s|) :=
      div_le_div_of_nonneg_left zero_le_one hpos_prod hprod
    have h2 : etaB n2 ≤ 1 / (2 * ((n2 : ℝ) + 2) ^ 2) := by
      unfold etaB
      have hcast : ((n2 + 2 : ℕ) : ℝ) = (n2 : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
      have hn1 : (2 : ℝ) ≤ (n2 : ℝ) + 2 := by linarith
      have hpos_sq : 0 ≤ ((n2 : ℝ) + 2) ^ 2 := by positivity
      calc 1 * (2 * ((n2 : ℝ) + 2) ^ 2) = 2 * ((n2 : ℝ) + 2) ^ 2 := by ring
        _ ≤ 8 * ((n2 : ℝ) + 2) ^ 2 * 4 := by linarith [hpos_sq]
        _ ≤ 8 * ((n2 : ℝ) + 2) ^ 2 * ((n2 : ℝ) + 2) ^ 2 := by
            gcongr
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ ((n2 : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hn1 2
        _ = 1 * (8 * ((n2 : ℝ) + 2) ^ 4) := by ring
    have h2_half : 1 / (2 * ((n2 : ℝ) + 2) ^ 2) + 1 / (2 * ((n2 : ℝ) + 2) ^ 2) =
        1 / ((n2 : ℝ) + 2) ^ 2 := by
      rw [← add_div]
      have h11 : (1 : ℝ) + 1 = 2 * 1 := by norm_num
      rw [h11, mul_div_mul_left 1 (((n2 : ℝ) + 2) ^ 2) two_ne_zero]
    linarith
  have hfac_pos : 0 < 1 / (|zB m n2 r| * |zB m n2 s|) - etaB n2 :=
    lt_of_lt_of_le (by positivity) hfac
  rw [dB_formula hm r s]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hfac_pos]
    have hr1 := hzr.1
    have hs1 := hzs.1
    have h1 : 1 / 8 ≤ |zB m n2 r| * |zB m n2 s| * |(|zB m n2 s| - |zB m n2 r|)| := by
      calc (1 / 8 : ℝ) = (1 / 2) * (1 / 2) * (1 / 2) := by norm_num
        _ ≤ |zB m n2 r| * |zB m n2 s| * |(|zB m n2 s| - |zB m n2 r|)| := by gcongr
    have hmul_eq : 1 / (16 * ((n2 : ℝ) + 2) ^ 2) =
        (1 / 8) * (1 / (2 * ((n2 : ℝ) + 2) ^ 2)) := by
      rw [one_div, one_div, one_div, ← mul_inv]
      congr 1
      ring
    calc 1 / (16 * ((n2 : ℝ) + 2) ^ 2) = (1 / 8) * (1 / (2 * ((n2 : ℝ) + 2) ^ 2)) := hmul_eq
      _ ≤ (|zB m n2 r| * |zB m n2 s| * |(|zB m n2 s| - |zB m n2 r|)|) *
            (1 / (|zB m n2 r| * |zB m n2 s|) - etaB n2) := by gcongr
  · exact mul_pos_iff_of_pos_right hfac_pos
  · exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

lemma mul_sub_pos_iff {a x y : ℝ} (ha : 0 < a) : 0 < a * (x - y) ↔ y < x := by
  rw [mul_pos_iff_of_pos_left ha]
  exact sub_pos

lemma mul_sub_neg_iff {a x y : ℝ} (ha : 0 < a) : a * (x - y) < 0 ↔ x < y := by
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

lemma dB_bal {m n2 : ℕ} (hm : n2 = 2 * m) (r : Fin (n2 + 1)) :
    (Finset.univ.filter fun s : Fin (n2 + 1) => 0 < dB m n2 r s).card = m ∧
    (Finset.univ.filter fun s : Fin (n2 + 1) => dB m n2 r s < 0).card = m := by
  classical
  have hsplit : ∀ (P : Fin (n2 + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun j : Fin m => P ⟨j.1, by omega⟩).card +
        (Finset.univ.filter fun k : Fin (m + 1) => P ⟨m + k.1, by omega⟩).card := by
    intro P _
    let Ps : Fin m ⊕ Fin (m + 1) → Prop := fun x =>
      match x with
      | Sum.inl j => P ⟨j.1, by omega⟩
      | Sum.inr k => P ⟨m + k.1, by omega⟩
    have instPs : DecidablePred Ps := fun x => match x with
      | Sum.inl j => inferInstanceAs (Decidable (P ⟨j.1, by omega⟩))
      | Sum.inr k => inferInstanceAs (Decidable (P ⟨m + k.1, by omega⟩))
    have hc : (Finset.univ.filter P).card =
        (@Finset.filter _ Ps instPs Finset.univ).card := by
      refine Finset.card_bij (fun (s : Fin (n2 + 1)) _ =>
        if h : s.1 < m then Sum.inl ⟨s.1, h⟩ else Sum.inr ⟨s.1 - m, by omega⟩) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        dsimp only [Ps]
        split_ifs with h
        · exact hs
        · convert hs using 1
          exact Fin.ext (by dsimp; omega)
      · intro s1 _ s2 _ h12
        by_cases h1 : s1.1 < m <;> by_cases h2 : s2.1 < m
        · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at h12
          exact Fin.ext h12
        · simp only [h1, h2, ↓reduceDIte] at h12
          exact absurd h12 Sum.inl_ne_inr
        · simp only [h1, h2, ↓reduceDIte] at h12
          exact absurd h12 Sum.inr_ne_inl
        · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h12
          exact Fin.ext (by omega)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases x with j | k
        · refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hx
          · simp only [j.2, ↓reduceDIte]
        · refine ⟨⟨m + k.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hx
          · have hn : ¬(m + k.1 < m) := by omega
            simp only [hn, ↓reduceDIte]
            congr 1
            exact Fin.ext (by dsimp; omega)
    rw [hc, @card_sum_filter (Fin m) (Fin (m + 1)) _ _ Ps instPs]
    have hfl : (@Finset.filter (Fin m) (fun a => Ps (Sum.inl a))
        (fun a => instPs (Sum.inl a)) Finset.univ) =
        Finset.univ.filter fun j : Fin m => P ⟨j.1, by omega⟩ := by
      ext j; simp [Ps]
    have hfr : (@Finset.filter (Fin (m + 1)) (fun b => Ps (Sum.inr b))
        (fun b => instPs (Sum.inr b)) Finset.univ) =
        Finset.univ.filter fun k : Fin (m + 1) => P ⟨m + k.1, by omega⟩ := by
      ext k; simp [Ps]
    rw [hfl, hfr]
  have hz_lt : ∀ j : Fin m, zB m n2 ⟨j.1, by omega⟩ = ((j.1 + 1 : ℕ) : ℝ) := by
    intro j
    unfold zB
    simp [j.2]
  have hz_ge : ∀ k : Fin (m + 1),
      zB m n2 ⟨m + k.1, by omega⟩ = -(((k.1 : ℕ) : ℝ) + 1 / 2) := by
    intro k
    unfold zB
    have hn : ¬(m + k.1 < m) := by omega
    simp only [hn, ↓reduceIte]
    have hsub : m + k.1 - m = k.1 := by omega
    rw [hsub]
  have hself : ¬(0 < dB m n2 r r) ∧ ¬(dB m n2 r r < 0) := by
    have hd0 : dB m n2 r r = 0 := by unfold dB; ring
    rw [hd0]
    exact ⟨lt_irrefl 0, lt_irrefl 0⟩
  constructor <;> rw [hsplit]
  · by_cases hr : r.1 < m
    · have hz_r : zB m n2 r = ((r.1 + 1 : ℕ) : ℝ) := by unfold zB; simp [hr]
      have hl : (Finset.univ.filter fun j : Fin m => 0 < dB m n2 r ⟨j.1, by omega⟩).card =
          m - 1 - r.1 := by
        have hf : (Finset.univ.filter fun j : Fin m => 0 < dB m n2 r ⟨j.1, by omega⟩) =
            Finset.univ.filter fun j : Fin m => r.1 < j.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjr : (⟨j.1, by omega⟩ : Fin (n2 + 1)) = r
          · have hjr1 : j.1 = r.1 := congrArg Fin.val hjr
            rw [hjr, hjr1]
            exact ⟨fun h => absurd h hself.1, fun h => absurd h (lt_irrefl _)⟩
          · rw [(dB_bnd_sign hm (Ne.symm hjr)).2.1, hz_lt j, hz_r,
              abs_of_pos (by positivity), abs_of_pos (by positivity)]
            have h1 : 0 < ((r.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := by positivity
            rw [mul_sub_pos_iff h1]
            rw [Nat.cast_lt]
            exact ⟨fun h => by omega, fun h => by omega⟩
        rw [hf, card_fin_gt hr]
      have hri : (Finset.univ.filter fun k : Fin (m + 1) =>
          0 < dB m n2 r ⟨m + k.1, by omega⟩).card = r.1 + 1 := by
        have hf : (Finset.univ.filter fun k : Fin (m + 1) =>
            0 < dB m n2 r ⟨m + k.1, by omega⟩) =
            Finset.univ.filter fun k : Fin (m + 1) => k.1 < r.1 + 1 := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne : r ≠ ⟨m + k.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [(dB_bnd_sign hm hne).2.1, hz_ge k, hz_r,
            abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hneg : 0 < ((r.1 + 1 : ℕ) : ℝ) * (((k.1 : ℕ) : ℝ) + 1 / 2) := by positivity
          have hrw : ((r.1 + 1 : ℕ) : ℝ) * -(((k.1 : ℕ) : ℝ) + 1 / 2) *
              ((((k.1 : ℕ) : ℝ) + 1 / 2) - ((r.1 + 1 : ℕ) : ℝ)) =
              (((r.1 + 1 : ℕ) : ℝ) * (((k.1 : ℕ) : ℝ) + 1 / 2)) *
                (((r.1 + 1 : ℕ) : ℝ) - (((k.1 : ℕ) : ℝ) + 1 / 2)) := by ring
          rw [hrw, mul_sub_pos_iff hneg]
          push_cast
          constructor <;> intro h
          · by_contra hge
            have : (r.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (show r.1 + 1 ≤ k.1 by omega)
            linarith
          · have : (k.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (show k.1 ≤ r.1 by omega)
            linarith
        rw [hf, card_fin_lt]
        omega
      rw [hl, hri]
      omega
    · have hmr : m ≤ r.1 := not_lt.mp hr
      have hz_r : zB m n2 r = -(((r.1 - m : ℕ) : ℝ) + 1 / 2) := by unfold zB; simp [hr]
      have hl : (Finset.univ.filter fun j : Fin m => 0 < dB m n2 r ⟨j.1, by omega⟩).card =
          r.1 - m := by
        have hf : (Finset.univ.filter fun j : Fin m => 0 < dB m n2 r ⟨j.1, by omega⟩) =
            Finset.univ.filter fun j : Fin m => j.1 < r.1 - m := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne : r ≠ ⟨j.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [(dB_bnd_sign hm hne).2.1, hz_lt j, hz_r,
            abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hpos : 0 < (((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ) := by positivity
          have hrw : -(((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ) *
              (((j.1 + 1 : ℕ) : ℝ) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) =
              ((((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ)) *
                ((((r.1 - m : ℕ) : ℝ) + 1 / 2) - ((j.1 + 1 : ℕ) : ℝ)) := by ring
          rw [hrw, mul_sub_pos_iff hpos]
          push_cast
          constructor <;> intro h
          · by_contra hge
            have : ((r.1 - m : ℕ) : ℝ) ≤ (j.1 : ℝ) := by
              exact_mod_cast (show r.1 - m ≤ j.1 by omega)
            linarith
          · have : (j.1 : ℝ) + 1 ≤ ((r.1 - m : ℕ) : ℝ) := by
              exact_mod_cast (show j.1 + 1 ≤ r.1 - m by omega)
            linarith
        rw [hf, card_fin_lt]
        omega
      have hri : (Finset.univ.filter fun k : Fin (m + 1) =>
          0 < dB m n2 r ⟨m + k.1, by omega⟩).card = m - (r.1 - m) := by
        have hf : (Finset.univ.filter fun k : Fin (m + 1) =>
            0 < dB m n2 r ⟨m + k.1, by omega⟩) =
            Finset.univ.filter fun k : Fin (m + 1) => r.1 - m < k.1 := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hkr : (⟨m + k.1, by omega⟩ : Fin (n2 + 1)) = r
          · have hkr1 : r.1 - m = k.1 := by
              have := congrArg Fin.val hkr; dsimp at this; omega
            rw [hkr, ← hkr1]
            exact ⟨fun h => absurd h hself.1, fun h => absurd h (lt_irrefl _)⟩
          · rw [(dB_bnd_sign hm (Ne.symm hkr)).2.1, hz_ge k, hz_r,
              abs_neg, abs_of_pos (by positivity), abs_neg, abs_of_pos (by positivity)]
            have hpos : 0 < (((r.1 - m : ℕ) : ℝ) + 1 / 2) * (((k.1 : ℕ) : ℝ) + 1 / 2) := by
              positivity
            have hrw : -(((r.1 - m : ℕ) : ℝ) + 1 / 2) * -(((k.1 : ℕ) : ℝ) + 1 / 2) *
                ((((k.1 : ℕ) : ℝ) + 1 / 2) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) =
                ((((r.1 - m : ℕ) : ℝ) + 1 / 2) * (((k.1 : ℕ) : ℝ) + 1 / 2)) *
                  ((((k.1 : ℕ) : ℝ) + 1 / 2) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) := by ring
            rw [hrw, mul_sub_pos_iff hpos]
            constructor <;> intro h
            · have : ((r.1 - m : ℕ) : ℝ) < (k.1 : ℝ) := by linarith
              exact_mod_cast this
            · have : ((r.1 - m : ℕ) : ℝ) < (k.1 : ℝ) := by exact_mod_cast h
              linarith
        have hlt : r.1 - m < m + 1 := by omega
        rw [hf, card_fin_gt hlt]
        omega
      rw [hl, hri]
      omega
  · by_cases hr : r.1 < m
    · have hz_r : zB m n2 r = ((r.1 + 1 : ℕ) : ℝ) := by unfold zB; simp [hr]
      have hl : (Finset.univ.filter fun j : Fin m => dB m n2 r ⟨j.1, by omega⟩ < 0).card =
          r.1 := by
        have hf : (Finset.univ.filter fun j : Fin m => dB m n2 r ⟨j.1, by omega⟩ < 0) =
            Finset.univ.filter fun j : Fin m => j.1 < r.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjr : (⟨j.1, by omega⟩ : Fin (n2 + 1)) = r
          · have hjr1 : j.1 = r.1 := congrArg Fin.val hjr
            rw [hjr, hjr1]
            exact ⟨fun h => absurd h hself.2, fun h => absurd h (lt_irrefl _)⟩
          · rw [(dB_bnd_sign hm (Ne.symm hjr)).2.2, hz_lt j, hz_r,
              abs_of_pos (by positivity), abs_of_pos (by positivity)]
            have h1 : 0 < ((r.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := by positivity
            rw [mul_sub_neg_iff h1]
            rw [Nat.cast_lt]
            exact ⟨fun h => by omega, fun h => by omega⟩
        rw [hf, card_fin_lt]
        omega
      have hri : (Finset.univ.filter fun k : Fin (m + 1) =>
          dB m n2 r ⟨m + k.1, by omega⟩ < 0).card = m - r.1 := by
        have hf : (Finset.univ.filter fun k : Fin (m + 1) =>
            dB m n2 r ⟨m + k.1, by omega⟩ < 0) =
            Finset.univ.filter fun k : Fin (m + 1) => r.1 + 1 ≤ k.1 := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne : r ≠ ⟨m + k.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [(dB_bnd_sign hm hne).2.2, hz_ge k, hz_r,
            abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hpos : 0 < ((r.1 + 1 : ℕ) : ℝ) * (((k.1 : ℕ) : ℝ) + 1 / 2) := by positivity
          have hrw : ((r.1 + 1 : ℕ) : ℝ) * -(((k.1 : ℕ) : ℝ) + 1 / 2) *
              ((((k.1 : ℕ) : ℝ) + 1 / 2) - ((r.1 + 1 : ℕ) : ℝ)) =
              (((r.1 + 1 : ℕ) : ℝ) * (((k.1 : ℕ) : ℝ) + 1 / 2)) *
                (((r.1 + 1 : ℕ) : ℝ) - (((k.1 : ℕ) : ℝ) + 1 / 2)) := by ring
          rw [hrw, mul_sub_neg_iff hpos]
          push_cast
          constructor <;> intro h
          · by_contra hlt
            have : (k.1 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast (show k.1 ≤ r.1 by omega)
            linarith
          · have : (r.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (show r.1 + 1 ≤ k.1 by omega)
            linarith
        rw [hf, card_fin_ge]
        omega
      rw [hl, hri]
      omega
    · have hmr : m ≤ r.1 := not_lt.mp hr
      have hz_r : zB m n2 r = -(((r.1 - m : ℕ) : ℝ) + 1 / 2) := by unfold zB; simp [hr]
      have hl : (Finset.univ.filter fun j : Fin m => dB m n2 r ⟨j.1, by omega⟩ < 0).card =
          m - (r.1 - m) := by
        have hf : (Finset.univ.filter fun j : Fin m => dB m n2 r ⟨j.1, by omega⟩ < 0) =
            Finset.univ.filter fun j : Fin m => r.1 - m ≤ j.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne : r ≠ ⟨j.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [(dB_bnd_sign hm hne).2.2, hz_lt j, hz_r,
            abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hpos : 0 < (((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ) := by positivity
          have hrw : -(((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ) *
              (((j.1 + 1 : ℕ) : ℝ) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) =
              ((((r.1 - m : ℕ) : ℝ) + 1 / 2) * ((j.1 + 1 : ℕ) : ℝ)) *
                ((((r.1 - m : ℕ) : ℝ) + 1 / 2) - ((j.1 + 1 : ℕ) : ℝ)) := by ring
          rw [hrw, mul_sub_neg_iff hpos]
          push_cast
          constructor <;> intro h
          · by_contra hlt
            have : (j.1 : ℝ) + 1 ≤ ((r.1 - m : ℕ) : ℝ) := by
              exact_mod_cast (show j.1 + 1 ≤ r.1 - m by omega)
            linarith
          · have : ((r.1 - m : ℕ) : ℝ) ≤ (j.1 : ℝ) := by
              exact_mod_cast (show r.1 - m ≤ j.1 by omega)
            linarith
        rw [hf, card_fin_ge]
        omega
      have hri : (Finset.univ.filter fun k : Fin (m + 1) =>
          dB m n2 r ⟨m + k.1, by omega⟩ < 0).card = r.1 - m := by
        have hf : (Finset.univ.filter fun k : Fin (m + 1) =>
            dB m n2 r ⟨m + k.1, by omega⟩ < 0) =
            Finset.univ.filter fun k : Fin (m + 1) => k.1 < r.1 - m := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hkr : (⟨m + k.1, by omega⟩ : Fin (n2 + 1)) = r
          · have hkr1 : r.1 - m = k.1 := by
              have := congrArg Fin.val hkr; dsimp at this; omega
            rw [hkr, ← hkr1]
            exact ⟨fun h => absurd h hself.2, fun h => absurd h (lt_irrefl _)⟩
          · rw [(dB_bnd_sign hm (Ne.symm hkr)).2.2, hz_ge k, hz_r,
              abs_neg, abs_of_pos (by positivity), abs_neg, abs_of_pos (by positivity)]
            have hpos : 0 < (((r.1 - m : ℕ) : ℝ) + 1 / 2) * (((k.1 : ℕ) : ℝ) + 1 / 2) := by
              positivity
            have hrw : -(((r.1 - m : ℕ) : ℝ) + 1 / 2) * -(((k.1 : ℕ) : ℝ) + 1 / 2) *
                ((((k.1 : ℕ) : ℝ) + 1 / 2) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) =
                ((((r.1 - m : ℕ) : ℝ) + 1 / 2) * (((k.1 : ℕ) : ℝ) + 1 / 2)) *
                  ((((k.1 : ℕ) : ℝ) + 1 / 2) - (((r.1 - m : ℕ) : ℝ) + 1 / 2)) := by ring
            rw [hrw, mul_sub_neg_iff hpos]
            constructor <;> intro h
            · have : (k.1 : ℝ) < ((r.1 - m : ℕ) : ℝ) := by linarith
              exact_mod_cast this
            · have : (k.1 : ℝ) < ((r.1 - m : ℕ) : ℝ) := by exact_mod_cast h
              linarith
        rw [hf, card_fin_lt]
        omega
      rw [hl, hri]
      omega

lemma side_swap01 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P b a c d := by
  unfold side det3
  simp only [Pi.sub_apply]
  ring

lemma side_swap12 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P a c b d := by
  unfold side det3
  simp only [Pi.sub_apply]
  ring

lemma side_swap23 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P a b d c := by
  unfold side det3
  simp only [Pi.sub_apply]
  ring

lemma side_swap02 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P c b a d := by
  rw [side_swap01, side_swap12, side_swap01]
  ring

lemma side_swap03 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P d b c a := by
  rw [side_swap01, side_swap12, side_swap23, side_swap12, side_swap01]
  ring

lemma side_swap13 {n : ℕ} (P : Fin n → Point) (a b c d : Fin n) :
    side P a b c d = -side P a d c b := by
  rw [side_swap12, side_swap23, side_swap12]
  ring

lemma mul_pos_iff_neg_left' {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

lemma mul_neg_iff_pos_left' {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

lemma mul_neg_iff_neg_left' {a b : ℝ} (ha : a < 0) : a * b < 0 ↔ 0 < b :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

def PA3 {n2 : ℕ} (q2 : Fin n2 → Pt2) (eps3 muA RA : ℝ) (i : Fin n2) : Point :=
  mk3 (q2 i).1 (eps3 * (q2 i).2) (muA * RA ^ (i : ℕ))

def PB3 (m n2 : ℕ) (muB RB : ℝ) (r : Fin (n2 + 1)) : Point :=
  mk3 (muB * RB ^ (r : ℕ)) (yB m n2 r) (zB m n2 r)

lemma det3_self_sub_mid (u v w : Point) : det3 u (v - v) w = 0 := by
  unfold det3
  simp only [Pi.sub_apply]
  ring

lemma det3_self_sub_last (u v w : Point) : det3 u v (w - w) = 0 := by
  unfold det3
  simp only [Pi.sub_apply]
  ring

lemma det3_self_same12 (u v : Point) : det3 u u v = 0 := by
  unfold det3
  ring

lemma det3_self_same23 (u v : Point) : det3 u v v = 0 := by
  unfold det3
  ring

lemma det3_h31_aux {m n2 : ℕ} (hm : n2 = 2 * m) (q2 : Fin n2 → Pt2)
    {Y2 M δ2 eps3 muA RA RN_A muB RB RN_B : ℝ}
    (hY2 : ∀ i : Fin n2, |(q2 i).2| ≤ Y2)
    (hq2_x : ∀ i : Fin n2, 1 ≤ (q2 i).1 ∧ (q2 i).1 ≤ 4)
    (hM_yB : 2 * ((n2 : ℝ) + 8) ≤ M) (hM_pos : 0 ≤ M)
    (heps3_pos : 0 < eps3) (hδ2_pos : 0 < δ2)
    (hδ2 : ∀ a b c : Fin n2, a ≠ b → a ≠ c → b ≠ c → δ2 ≤ |side2 (q2 a) (q2 b) (q2 c)|)
    (heps3_y : 2 * eps3 * Y2 ≤ 1 / 2)
    (hmuA_pos : 0 < muA) (hmuB_pos : 0 < muB) (hRNA_pos : 0 < RN_A) (hRNB_pos : 0 < RN_B)
    (hzA_bnd : ∀ i : Fin n2, |muA * RA ^ (i : ℕ)| ≤ muA * RN_A)
    (hxB_bnd : ∀ r : Fin (n2 + 1), |muB * RB ^ (r : ℕ)| ≤ muB * RN_B)
    (hmuA_half : 2 * muA * RN_A ≤ 1 / 4) (hmuB_half : 2 * muB * RN_B ≤ 1 / 4)
    (hmuA_31 : 18 * (M + 1) ^ 2 * (2 * muA * RN_A) ≤ eps3 * δ2 / 16)
    (hmuB_31 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ eps3 * δ2 / 16)
    {i0 i1 i2 : Fin n2} (r : Fin (n2 + 1)) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    (0 < det3 (PA3 q2 eps3 muA RA i1 - PA3 q2 eps3 muA RA i0)
        (PA3 q2 eps3 muA RA i2 - PA3 q2 eps3 muA RA i0)
        (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA i0) ↔
      0 < zB m n2 r * eps3 * side2 (q2 i0) (q2 i1) (q2 i2)) ∧
    (det3 (PA3 q2 eps3 muA RA i1 - PA3 q2 eps3 muA RA i0)
        (PA3 q2 eps3 muA RA i2 - PA3 q2 eps3 muA RA i0)
        (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA i0) < 0 ↔
      zB m n2 r * eps3 * side2 (q2 i0) (q2 i1) (q2 i2) < 0) ∧
    det3 (PA3 q2 eps3 muA RA i1 - PA3 q2 eps3 muA RA i0)
      (PA3 q2 eps3 muA RA i2 - PA3 q2 eps3 muA RA i0)
      (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA i0) ≠ 0 := by
  let v1 := mk3 ((q2 i1).1 - (q2 i0).1) (eps3 * (q2 i1).2 - eps3 * (q2 i0).2) 0
  let v2 := mk3 ((q2 i2).1 - (q2 i0).1) (eps3 * (q2 i2).2 - eps3 * (q2 i0).2) 0
  let v3 := mk3 (-(q2 i0).1) (yB m n2 r - eps3 * (q2 i0).2) (zB m n2 r)
  have hdet_v : det3 v1 v2 v3 = zB m n2 r * eps3 * side2 (q2 i0) (q2 i1) (q2 i2) := by
    unfold det3 side2 det2 v1 v2 v3 mk3
    ring
  have hz_ge : 1 / 2 ≤ |zB m n2 r| := (zB_abs_bnd hm r).1
  have hlb : (1 / 2 : ℝ) * (eps3 * δ2) ≤ |det3 v1 v2 v3| := by
    rw [hdet_v, abs_mul, abs_mul, abs_of_pos heps3_pos]
    have hd := hδ2 i0 i1 i2 h01 h02 h12
    calc (1 / 2 : ℝ) * (eps3 * δ2) = (1 / 2 : ℝ) * eps3 * δ2 := by ring
      _ ≤ |zB m n2 r| * eps3 * |side2 (q2 i0) (q2 i1) (q2 i2)| := by gcongr
  have hM_8 : 8 ≤ M := by
    have : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
    linarith
  have hv1 : ∀ k : Fin 3, |v1 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v1, mk3]
    · have := hq2_x i0; have := hq2_x i1; rw [abs_le]; constructor <;> linarith
    · have hya : |eps3 * (q2 i1).2 - eps3 * (q2 i0).2| ≤ 1 / 2 := by
        calc |eps3 * (q2 i1).2 - eps3 * (q2 i0).2|
            ≤ |eps3 * (q2 i1).2| + |eps3 * (q2 i0).2| := abs_sub _ _
          _ = eps3 * |(q2 i1).2| + eps3 * |(q2 i0).2| := by
              rw [abs_mul, abs_mul, abs_of_pos heps3_pos]
          _ ≤ eps3 * Y2 + eps3 * Y2 := by gcongr <;> [exact hY2 i1; exact hY2 i0]
          _ = 2 * eps3 * Y2 := by ring
          _ ≤ 1 / 2 := heps3_y
      linarith
    · rw [abs_zero]; exact hM_pos
  have hv2 : ∀ k : Fin 3, |v2 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v2, mk3]
    · have := hq2_x i0; have := hq2_x i2; rw [abs_le]; constructor <;> linarith
    · have hya : |eps3 * (q2 i2).2 - eps3 * (q2 i0).2| ≤ 1 / 2 := by
        calc |eps3 * (q2 i2).2 - eps3 * (q2 i0).2|
            ≤ |eps3 * (q2 i2).2| + |eps3 * (q2 i0).2| := abs_sub _ _
          _ = eps3 * |(q2 i2).2| + eps3 * |(q2 i0).2| := by
              rw [abs_mul, abs_mul, abs_of_pos heps3_pos]
          _ ≤ eps3 * Y2 + eps3 * Y2 := by gcongr <;> [exact hY2 i2; exact hY2 i0]
          _ = 2 * eps3 * Y2 := by ring
          _ ≤ 1 / 2 := heps3_y
      linarith
    · rw [abs_zero]; exact hM_pos
  have hv3 : ∀ k : Fin 3, |v3 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v3, mk3]
    · rw [abs_neg]; have := hq2_x i0; rw [abs_of_pos (by linarith)]; linarith
    · have hyr := (yB_abs_bnd hm r).2
      have hy0 : |eps3 * (q2 i0).2| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos heps3_pos]
        calc eps3 * |(q2 i0).2| ≤ eps3 * Y2 := by gcongr; exact hY2 i0
          _ ≤ 1 / 4 := by linarith
      calc |yB m n2 r - eps3 * (q2 i0).2| ≤ |yB m n2 r| + |eps3 * (q2 i0).2| := abs_sub _ _
        _ ≤ 2 + 1 / 4 := add_le_add hyr hy0
        _ ≤ M := by linarith
    · have := (zB_abs_bnd hm r).2; linarith
  let d31 := 2 * muA * RN_A + 2 * muB * RN_B
  have hd31_pos : 0 ≤ d31 := by positivity [hmuA_pos.le, hmuB_pos.le, hRNA_pos.le, hRNB_pos.le]
  have hd31_le1 : d31 ≤ 1 := by linarith
  have he1 : ∀ k : Fin 3, |(PA3 q2 eps3 muA RA i1 - PA3 q2 eps3 muA RA i0) k - v1 k| ≤ d31 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, v1, mk3]
      · rw [sub_self, abs_zero]; exact hd31_pos
      · rw [sub_self, abs_zero]; exact hd31_pos
      · rw [sub_zero]
        calc |muA * RA ^ (i1 : ℕ) - muA * RA ^ (i0 : ℕ)|
            ≤ |muA * RA ^ (i1 : ℕ)| + |muA * RA ^ (i0 : ℕ)| := abs_sub _ _
          _ ≤ muA * RN_A + muA * RN_A := add_le_add (hzA_bnd i1) (hzA_bnd i0)
          _ ≤ d31 := by dsimp only [d31]; linarith [mul_nonneg hmuB_pos.le hRNB_pos.le]
  have he2 : ∀ k : Fin 3, |(PA3 q2 eps3 muA RA i2 - PA3 q2 eps3 muA RA i0) k - v2 k| ≤ d31 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, v2, mk3]
      · rw [sub_self, abs_zero]; exact hd31_pos
      · rw [sub_self, abs_zero]; exact hd31_pos
      · rw [sub_zero]
        calc |muA * RA ^ (i2 : ℕ) - muA * RA ^ (i0 : ℕ)|
            ≤ |muA * RA ^ (i2 : ℕ)| + |muA * RA ^ (i0 : ℕ)| := abs_sub _ _
          _ ≤ muA * RN_A + muA * RN_A := add_le_add (hzA_bnd i2) (hzA_bnd i0)
          _ ≤ d31 := by dsimp only [d31]; linarith [mul_nonneg hmuB_pos.le hRNB_pos.le]
  have he3 : ∀ k : Fin 3, |(PB3 m n2 muB RB r - PA3 q2 eps3 muA RA i0) k - v3 k| ≤ d31 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, PB3, v3, mk3]
      · have heq : muB * RB ^ (r : ℕ) - (q2 i0).1 - -(q2 i0).1 = muB * RB ^ (r : ℕ) := by ring
        rw [heq]
        calc |muB * RB ^ (r : ℕ)| ≤ muB * RN_B := hxB_bnd r
          _ ≤ d31 := by dsimp only [d31]; linarith [mul_nonneg hmuA_pos.le hRNA_pos.le,
              mul_nonneg hmuB_pos.le hRNB_pos.le]
      · rw [sub_self, abs_zero]; exact hd31_pos
      · have heq : zB m n2 r - muA * RA ^ (i0 : ℕ) - zB m n2 r =
            -(muA * RA ^ (i0 : ℕ)) := by ring
        rw [heq, abs_neg]
        calc |muA * RA ^ (i0 : ℕ)| ≤ muA * RN_A := hzA_bnd i0
          _ ≤ d31 := by dsimp only [d31]; linarith [mul_nonneg hmuA_pos.le hRNA_pos.le,
              mul_nonneg hmuB_pos.le hRNB_pos.le]
  have hsh := det3_shift_bound hM_pos hd31_pos hd31_le1 hv1 hv2 hv3 he1 he2 he3
  have hsh_bnd : 18 * (M + 1) ^ 2 * d31 ≤ eps3 * δ2 / 8 := by
    calc 18 * (M + 1) ^ 2 * d31
        = 18 * (M + 1) ^ 2 * (2 * muA * RN_A) + 18 * (M + 1) ^ 2 * (2 * muB * RN_B) := by
          dsimp only [d31]; ring
      _ ≤ eps3 * δ2 / 16 + eps3 * δ2 / 16 := add_le_add hmuA_31 hmuB_31
      _ = eps3 * δ2 / 8 := by ring
  have hsp := sign_preserve hlb (hsh.trans hsh_bnd) (by linarith [mul_pos heps3_pos hδ2_pos])
  rw [hdet_v] at hsp
  refine ⟨hsp.1, hsp.2.1, fun h0 => ?_⟩
  rw [h0, abs_zero] at hsp
  linarith [hsp.2.2, mul_pos heps3_pos hδ2_pos]

lemma det3_h13_aux {m n2 : ℕ} (hm : n2 = 2 * m) (q2 : Fin n2 → Pt2)
    {Y2 M eps3 muA RA RN_A muB RB RN_B : ℝ}
    (hY2 : ∀ i : Fin n2, |(q2 i).2| ≤ Y2)
    (hq2_x : ∀ i : Fin n2, 1 ≤ (q2 i).1 ∧ (q2 i).1 ≤ 4)
    (hM_yB : 2 * ((n2 : ℝ) + 8) ≤ M) (hM_pos : 0 ≤ M)
    (heps3_pos : 0 < eps3) (heps3_y : 2 * eps3 * Y2 ≤ 1 / 2)
    (_hmuA_pos : 0 < muA) (hmuB_pos : 0 < muB) (_hRNA_pos : 0 < RN_A) (hRNB_pos : 0 < RN_B)
    (hzA_bnd : ∀ i : Fin n2, |muA * RA ^ (i : ℕ)| ≤ muA * RN_A)
    (hxB_bnd : ∀ r : Fin (n2 + 1), |muB * RB ^ (r : ℕ)| ≤ muB * RN_B)
    (hmuA_half : 2 * muA * RN_A ≤ 1 / 4) (hmuB_half : 2 * muB * RN_B ≤ 1 / 4)
    (hmuB_13 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ etaB n2 / 4)
    {r0 r1 r2 : Fin (n2 + 1)} (i : Fin n2) (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    det3 (PB3 m n2 muB RB r1 - PB3 m n2 muB RB r0)
      (PB3 m n2 muB RB r2 - PB3 m n2 muB RB r0)
      (PA3 q2 eps3 muA RA i - PB3 m n2 muB RB r0) ≠ 0 := by
  let vB : Fin (n2 + 1) → Pt2 := fun r => (yB m n2 r, zB m n2 r)
  let v1 := mk3 0 (yB m n2 r1 - yB m n2 r0) (zB m n2 r1 - zB m n2 r0)
  let v2 := mk3 0 (yB m n2 r2 - yB m n2 r0) (zB m n2 r2 - zB m n2 r0)
  let v3 := mk3 (q2 i).1 (eps3 * (q2 i).2 - yB m n2 r0) (muA * RA ^ (i : ℕ) - zB m n2 r0)
  have hdet_v : det3 v1 v2 v3 = (q2 i).1 * side2 (vB r0) (vB r1) (vB r2) := by
    unfold det3 side2 det2 v1 v2 v3 vB mk3
    ring
  have hlb : etaB n2 ≤ |det3 v1 v2 v3| := by
    rw [hdet_v, abs_mul, abs_of_nonneg (by linarith [(hq2_x i).1])]
    have h1 : 1 * etaB n2 ≤ (q2 i).1 * |side2 (vB r0) (vB r1) (vB r2)| :=
      mul_le_mul (hq2_x i).1 (yz_side2_bnd hm h01 h02 h12).1 (etaB_pos n2).le
        (by linarith [(hq2_x i).1])
    linarith
  have hM_8 : 8 ≤ M := by
    have : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
    linarith
  have hv1 : ∀ k : Fin 3, |v1 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v1, mk3]
    · rw [abs_zero]; exact hM_pos
    · have := (yB_abs_bnd hm r1).2; have := (yB_abs_bnd hm r0).2
      calc |yB m n2 r1 - yB m n2 r0| ≤ |yB m n2 r1| + |yB m n2 r0| := abs_sub _ _
        _ ≤ M := by linarith
    · have := (zB_abs_bnd hm r1).2; have := (zB_abs_bnd hm r0).2
      calc |zB m n2 r1 - zB m n2 r0| ≤ |zB m n2 r1| + |zB m n2 r0| := abs_sub _ _
        _ ≤ 2 * ((n2 : ℝ) + 1) := by linarith
        _ ≤ M := by linarith
  have hv2 : ∀ k : Fin 3, |v2 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v2, mk3]
    · rw [abs_zero]; exact hM_pos
    · have := (yB_abs_bnd hm r2).2; have := (yB_abs_bnd hm r0).2
      calc |yB m n2 r2 - yB m n2 r0| ≤ |yB m n2 r2| + |yB m n2 r0| := abs_sub _ _
        _ ≤ M := by linarith
    · have := (zB_abs_bnd hm r2).2; have := (zB_abs_bnd hm r0).2
      calc |zB m n2 r2 - zB m n2 r0| ≤ |zB m n2 r2| + |zB m n2 r0| := abs_sub _ _
        _ ≤ 2 * ((n2 : ℝ) + 1) := by linarith
        _ ≤ M := by linarith
  have hv3 : ∀ k : Fin 3, |v3 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v3, mk3]
    · have := (hq2_x i).1; have := (hq2_x i).2; rw [abs_of_pos (by linarith)]; linarith
    · have hyr := (yB_abs_bnd hm r0).2
      have hyi : |eps3 * (q2 i).2| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos heps3_pos]
        calc eps3 * |(q2 i).2| ≤ eps3 * Y2 := by gcongr; exact hY2 i
          _ ≤ 1 / 4 := by linarith
      calc |eps3 * (q2 i).2 - yB m n2 r0| ≤ |eps3 * (q2 i).2| + |yB m n2 r0| := abs_sub _ _
        _ ≤ 1 / 4 + 2 := add_le_add hyi hyr
        _ ≤ M := by linarith
    · have hzr := (zB_abs_bnd hm r0).2
      have hza : |muA * RA ^ (i : ℕ)| ≤ 1 / 4 := by
        calc |muA * RA ^ (i : ℕ)| ≤ muA * RN_A := hzA_bnd i
          _ ≤ 1 / 4 := by linarith
      calc |muA * RA ^ (i : ℕ) - zB m n2 r0| ≤ |muA * RA ^ (i : ℕ)| + |zB m n2 r0| := abs_sub _ _
        _ ≤ M := by linarith
  let d13 := 2 * muB * RN_B
  have hd13_pos : 0 ≤ d13 := by positivity [hmuB_pos.le, hRNB_pos.le]
  have hd13_le1 : d13 ≤ 1 := by linarith
  have he1 : ∀ k : Fin 3, |(PB3 m n2 muB RB r1 - PB3 m n2 muB RB r0) k - v1 k| ≤ d13 :=
    fun k => by
      fin_cases k <;> dsimp [PB3, v1, mk3]
      · rw [sub_zero]
        calc |muB * RB ^ (r1 : ℕ) - muB * RB ^ (r0 : ℕ)|
            ≤ |muB * RB ^ (r1 : ℕ)| + |muB * RB ^ (r0 : ℕ)| := abs_sub _ _
          _ ≤ muB * RN_B + muB * RN_B := add_le_add (hxB_bnd r1) (hxB_bnd r0)
          _ = d13 := by ring
      · rw [sub_self, abs_zero]; exact hd13_pos
      · rw [sub_self, abs_zero]; exact hd13_pos
  have he2 : ∀ k : Fin 3, |(PB3 m n2 muB RB r2 - PB3 m n2 muB RB r0) k - v2 k| ≤ d13 :=
    fun k => by
      fin_cases k <;> dsimp [PB3, v2, mk3]
      · rw [sub_zero]
        calc |muB * RB ^ (r2 : ℕ) - muB * RB ^ (r0 : ℕ)|
            ≤ |muB * RB ^ (r2 : ℕ)| + |muB * RB ^ (r0 : ℕ)| := abs_sub _ _
          _ ≤ muB * RN_B + muB * RN_B := add_le_add (hxB_bnd r2) (hxB_bnd r0)
          _ = d13 := by ring
      · rw [sub_self, abs_zero]; exact hd13_pos
      · rw [sub_self, abs_zero]; exact hd13_pos
  have he3 : ∀ k : Fin 3, |(PA3 q2 eps3 muA RA i - PB3 m n2 muB RB r0) k - v3 k| ≤ d13 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, PB3, v3, mk3]
      · have heq : (q2 i).1 - muB * RB ^ (r0 : ℕ) - (q2 i).1 = -(muB * RB ^ (r0 : ℕ)) := by ring
        rw [heq, abs_neg]
        calc |muB * RB ^ (r0 : ℕ)| ≤ muB * RN_B := hxB_bnd r0
          _ ≤ d13 := by dsimp only [d13]; linarith [mul_nonneg hmuB_pos.le hRNB_pos.le]
      · rw [sub_self, abs_zero]; exact hd13_pos
      · rw [sub_self, abs_zero]; exact hd13_pos
  have hsh := det3_shift_bound hM_pos hd13_pos hd13_le1 hv1 hv2 hv3 he1 he2 he3
  have hsp := sign_preserve hlb (hsh.trans hmuB_13) (by linarith [etaB_pos n2])
  intro h0
  rw [h0, abs_zero] at hsp
  linarith [hsp.2.2, etaB_pos n2]

lemma det3_h22_aux {m n2 : ℕ} (hm : n2 = 2 * m) (q2 : Fin n2 → Pt2)
    {Y2 M Xmin dBmin eps3 muA RA RN_A muB RB RN_B : ℝ}
    (hY2 : ∀ i : Fin n2, |(q2 i).2| ≤ Y2) (hY2_0 : 0 ≤ Y2)
    (hq2_x : ∀ i : Fin n2, 1 ≤ (q2 i).1 ∧ (q2 i).1 ≤ 4)
    (hM_yB : 2 * ((n2 : ℝ) + 8) ≤ M) (hM_pos : 0 ≤ M)
    (hXmin_pos : 0 < Xmin) (hXmin : ∀ i j : Fin n2, i ≠ j → Xmin ≤ |(q2 i).1 - (q2 j).1|)
    (hdBmin_pos : 0 < dBmin) (hdBmin_eq : dBmin = 1 / (16 * ((n2 : ℝ) + 2) ^ 2))
    (heps3_pos : 0 < eps3) (hmuA_pos : 0 < muA) (hmuB_pos : 0 < muB)
    (hRNA_pos : 0 < RN_A) (hRNB_pos : 0 < RN_B)
    (hzA_bnd : ∀ i : Fin n2, |muA * RA ^ (i : ℕ)| ≤ muA * RN_A)
    (hxB_bnd : ∀ r : Fin (n2 + 1), |muB * RB ^ (r : ℕ)| ≤ muB * RN_B)
    (heps3_y : 2 * eps3 * Y2 ≤ 1 / 2)
    (hmuA_half : 2 * muA * RN_A ≤ 1 / 4) (hmuB_half : 2 * muB * RN_B ≤ 1 / 4)
    (heps3_22 : 18 * (M + 1) ^ 2 * (2 * eps3 * Y2) ≤ Xmin * dBmin / 4)
    (hmuA_22 : 18 * (M + 1) ^ 2 * (2 * muA * RN_A) ≤ Xmin * dBmin / 8)
    (hmuB_22 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ Xmin * dBmin / 8)
    {p q : Fin n2} {r s : Fin (n2 + 1)} (hpq : p ≠ q) (hrs : r ≠ s) :
    (0 < det3 (PA3 q2 eps3 muA RA q - PA3 q2 eps3 muA RA p)
        (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA p)
        (PB3 m n2 muB RB s - PA3 q2 eps3 muA RA p) ↔
      0 < ((q2 q).1 - (q2 p).1) * dB m n2 r s) ∧
    (det3 (PA3 q2 eps3 muA RA q - PA3 q2 eps3 muA RA p)
        (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA p)
        (PB3 m n2 muB RB s - PA3 q2 eps3 muA RA p) < 0 ↔
      ((q2 q).1 - (q2 p).1) * dB m n2 r s < 0) ∧
    det3 (PA3 q2 eps3 muA RA q - PA3 q2 eps3 muA RA p)
      (PB3 m n2 muB RB r - PA3 q2 eps3 muA RA p)
      (PB3 m n2 muB RB s - PA3 q2 eps3 muA RA p) ≠ 0 := by
  let v1 := mk3 ((q2 q).1 - (q2 p).1) 0 0
  let v2 := mk3 (-(q2 p).1) (yB m n2 r) (zB m n2 r)
  let v3 := mk3 (-(q2 p).1) (yB m n2 s) (zB m n2 s)
  have hdet_v : det3 v1 v2 v3 = ((q2 q).1 - (q2 p).1) * dB m n2 r s := by
    unfold det3 dB v1 v2 v3 mk3
    ring
  have hlb : Xmin * dBmin ≤ |det3 v1 v2 v3| := by
    rw [hdet_v, abs_mul]
    have hdB := (dB_bnd_sign hm hrs).1
    rw [← hdBmin_eq] at hdB
    exact mul_le_mul (hXmin q p hpq.symm) hdB hdBmin_pos.le (abs_nonneg _)
  have hM_8 : 8 ≤ M := by
    have : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
    linarith
  have hv1 : ∀ k : Fin 3, |v1 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v1, mk3]
    · have := hq2_x p; have := hq2_x q; rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; exact hM_pos
    · rw [abs_zero]; exact hM_pos
  have hv2 : ∀ k : Fin 3, |v2 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v2, mk3]
    · rw [abs_neg]; have := hq2_x p; rw [abs_of_pos (by linarith)]; linarith
    · exact (yB_abs_bnd hm r).2.trans (by linarith)
    · exact (zB_abs_bnd hm r).2.trans (by linarith)
  have hv3 : ∀ k : Fin 3, |v3 k| ≤ M := fun k => by
    fin_cases k <;> dsimp [v3, mk3]
    · rw [abs_neg]; have := hq2_x p; rw [abs_of_pos (by linarith)]; linarith
    · exact (yB_abs_bnd hm s).2.trans (by linarith)
    · exact (zB_abs_bnd hm s).2.trans (by linarith)
  let d22 := 2 * eps3 * Y2 + 2 * muA * RN_A + 2 * muB * RN_B
  have hd22_pos : 0 ≤ d22 := by
    positivity [heps3_pos.le, hY2_0, hmuA_pos.le, hRNA_pos.le, hmuB_pos.le, hRNB_pos.le]
  have hd22_le1 : d22 ≤ 1 := by linarith
  have he1 : ∀ k : Fin 3, |(PA3 q2 eps3 muA RA q - PA3 q2 eps3 muA RA p) k - v1 k| ≤ d22 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, v1, mk3]
      · rw [sub_self, abs_zero]; exact hd22_pos
      · rw [sub_zero]
        calc |eps3 * (q2 q).2 - eps3 * (q2 p).2|
            ≤ |eps3 * (q2 q).2| + |eps3 * (q2 p).2| := abs_sub _ _
          _ = eps3 * |(q2 q).2| + eps3 * |(q2 p).2| := by
              rw [abs_mul, abs_mul, abs_of_pos heps3_pos]
          _ ≤ eps3 * Y2 + eps3 * Y2 := by gcongr <;> [exact hY2 q; exact hY2 p]
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg hmuA_pos.le hRNA_pos.le,
              mul_nonneg hmuB_pos.le hRNB_pos.le]
      · rw [sub_zero]
        calc |muA * RA ^ (q : ℕ) - muA * RA ^ (p : ℕ)|
            ≤ |muA * RA ^ (q : ℕ)| + |muA * RA ^ (p : ℕ)| := abs_sub _ _
          _ ≤ muA * RN_A + muA * RN_A := add_le_add (hzA_bnd q) (hzA_bnd p)
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuB_pos.le hRNB_pos.le]
  have he2 : ∀ k : Fin 3, |(PB3 m n2 muB RB r - PA3 q2 eps3 muA RA p) k - v2 k| ≤ d22 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, PB3, v2, mk3]
      · have heq : muB * RB ^ (r : ℕ) - (q2 p).1 - -(q2 p).1 = muB * RB ^ (r : ℕ) := by ring
        rw [heq]
        calc |muB * RB ^ (r : ℕ)| ≤ muB * RN_B := hxB_bnd r
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
      · have heq : yB m n2 r - eps3 * (q2 p).2 - yB m n2 r = -(eps3 * (q2 p).2) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_pos heps3_pos]
        calc eps3 * |(q2 p).2| ≤ eps3 * Y2 := by gcongr; exact hY2 p
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
      · have heq : zB m n2 r - muA * RA ^ (p : ℕ) - zB m n2 r = -(muA * RA ^ (p : ℕ)) := by ring
        rw [heq, abs_neg]
        calc |muA * RA ^ (p : ℕ)| ≤ muA * RN_A := hzA_bnd p
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
  have he3 : ∀ k : Fin 3, |(PB3 m n2 muB RB s - PA3 q2 eps3 muA RA p) k - v3 k| ≤ d22 :=
    fun k => by
      fin_cases k <;> dsimp [PA3, PB3, v3, mk3]
      · have heq : muB * RB ^ (s : ℕ) - (q2 p).1 - -(q2 p).1 = muB * RB ^ (s : ℕ) := by ring
        rw [heq]
        calc |muB * RB ^ (s : ℕ)| ≤ muB * RN_B := hxB_bnd s
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
      · have heq : yB m n2 s - eps3 * (q2 p).2 - yB m n2 s = -(eps3 * (q2 p).2) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_pos heps3_pos]
        calc eps3 * |(q2 p).2| ≤ eps3 * Y2 := by gcongr; exact hY2 p
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
      · have heq : zB m n2 s - muA * RA ^ (p : ℕ) - zB m n2 s = -(muA * RA ^ (p : ℕ)) := by ring
        rw [heq, abs_neg]
        calc |muA * RA ^ (p : ℕ)| ≤ muA * RN_A := hzA_bnd p
          _ ≤ d22 := by dsimp only [d22]; linarith [mul_nonneg heps3_pos.le hY2_0,
              mul_nonneg hmuA_pos.le hRNA_pos.le, mul_nonneg hmuB_pos.le hRNB_pos.le]
  have hsh := det3_shift_bound hM_pos hd22_pos hd22_le1 hv1 hv2 hv3 he1 he2 he3
  have hsh_bnd : 18 * (M + 1) ^ 2 * d22 ≤ Xmin * dBmin / 2 := by
    calc 18 * (M + 1) ^ 2 * d22
        = 18 * (M + 1) ^ 2 * (2 * eps3 * Y2) + 18 * (M + 1) ^ 2 * (2 * muA * RN_A) +
          18 * (M + 1) ^ 2 * (2 * muB * RN_B) := by dsimp only [d22]; ring
      _ ≤ Xmin * dBmin / 4 + Xmin * dBmin / 8 + Xmin * dBmin / 8 :=
          add_le_add (add_le_add heps3_22 hmuA_22) hmuB_22
      _ = Xmin * dBmin / 2 := by ring
  have hsp := sign_preserve hlb (hsh.trans hsh_bnd) (by linarith [mul_pos hXmin_pos hdBmin_pos])
  rw [hdet_v] at hsp
  refine ⟨hsp.1, hsp.2.1, fun h0 => ?_⟩
  rw [h0, abs_zero] at hsp
  linarith [hsp.2.2, mul_pos hXmin_pos hdBmin_pos]

lemma exists_halving_3d (o : ℕ) :
    ∃ P : Fin (2 * nV o + 1) → Point, GeneralPosition P ∧
      mE o * (nV o + 1) ≤ halvingCount P := by
  obtain ⟨n2, eV, q2, hn2_eq, hn2_ge, hn2_ev, hq2_x, hq2_xne, hq2_gp, hq2_bal⟩ := exists_gp_2d o
  rw [← hn2_eq]
  let m := n2 / 2
  have hm : n2 = 2 * m := by omega
  let N := 2 * n2 + 1
  obtain ⟨Xmin, hXmin_pos, hXmin⟩ := exists_pos_forall_lt
    (fun p : Fin n2 × Fin n2 => p.1 ≠ p.2)
    (fun p => |(q2 p.1).1 - (q2 p.2).1|)
    (fun p hp => abs_pos.mpr (sub_ne_zero.mpr (hq2_xne p.1 p.2 hp)))
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := exists_pos_forall_lt
    (fun t : Fin n2 × Fin n2 × Fin n2 => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (fun t => |side2 (q2 t.1) (q2 t.2.1) (q2 t.2.2)|)
    (fun t ht => abs_pos.mpr (hq2_gp t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2))
  obtain ⟨e0⟩ : Nonempty (E o) := Fintype.card_pos_iff.mp (mE_pos o)
  have hn2_pos : 0 < n2 := by omega
  let i0 : Fin n2 := ⟨0, hn2_pos⟩
  let Y2 : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i : Fin n2 => |(q2 i).2| + 1)
  have hY2 : ∀ i : Fin n2, |(q2 i).2| ≤ Y2 := fun i => by
    have hv := Finset.le_sup' (fun j : Fin n2 => |(q2 j).2| + 1) (Finset.mem_univ i)
    linarith
  have hY2_pos : 1 ≤ Y2 := by
    have hv := Finset.le_sup' (fun j : Fin n2 => |(q2 j).2| + 1) (Finset.mem_univ i0)
    have h0 : 0 ≤ |(q2 i0).2| := abs_nonneg _
    linarith
  have hYp1 : Y2 + 1 ≠ 0 := by linarith
  let M : ℝ := 2 * ((n2 : ℝ) + Y2 + 8)
  have hM_pos : 0 ≤ M := by positivity
  have hM_yB : 2 * ((n2 : ℝ) + 8) ≤ M := by dsimp only [M]; linarith
  have hMp1 : M + 1 ≠ 0 := by linarith
  let dBmin : ℝ := 1 / (16 * ((n2 : ℝ) + 2) ^ 2)
  have hdBmin_pos : 0 < dBmin := by positivity
  let vB : Fin (n2 + 1) → Pt2 := fun r => (yB m n2 r, zB m n2 r)
  let RB : ℝ := 3 * (16 * ((n2 : ℝ) + 2)) / etaB n2 + 1
  have hRB_pos : 1 ≤ RB := by
    dsimp only [RB]
    have : 0 ≤ 3 * (16 * ((n2 : ℝ) + 2)) / etaB n2 := div_nonneg (by positivity) (etaB_pos n2).le
    linarith
  let RA : ℝ := 3 * (16 * Y2) / δ2 + 1
  have hRA_pos : 1 ≤ RA := by
    dsimp only [RA]
    have : 0 ≤ 3 * (16 * Y2) / δ2 := div_nonneg (by positivity) hδ2_pos.le
    linarith
  let eps3 : ℝ := min (1 / (4 * (Y2 + 1))) ((Xmin * dBmin) / (144 * (M + 1) ^ 2 * (Y2 + 1)))
  have heps3_pos : 0 < eps3 := by positivity
  have heps3_y : 2 * eps3 * Y2 ≤ 1 / 2 := by
    have h1 : eps3 ≤ 1 / (4 * (Y2 + 1)) := min_le_left _ _
    calc 2 * eps3 * Y2 ≤ 2 * (1 / (4 * (Y2 + 1))) * Y2 := by gcongr
      _ ≤ 2 * (1 / (4 * (Y2 + 1))) * (Y2 + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [hYp1]; ring
  have heps3_22 : 18 * (M + 1) ^ 2 * (2 * eps3 * Y2) ≤ Xmin * dBmin / 4 := by
    have h1 : eps3 ≤ (Xmin * dBmin) / (144 * (M + 1) ^ 2 * (Y2 + 1)) := min_le_right _ _
    calc 18 * (M + 1) ^ 2 * (2 * eps3 * Y2)
        ≤ 18 * (M + 1) ^ 2 * (2 * ((Xmin * dBmin) / (144 * (M + 1) ^ 2 * (Y2 + 1))) *
            (Y2 + 1)) := by gcongr; linarith
      _ = Xmin * dBmin / 4 := by field_simp [hMp1, hYp1]; ring
  let RN_A : ℝ := RA ^ n2
  have hRNA_pos : 0 < RN_A := pow_pos (by linarith) n2
  let boundA : ℝ := min (1 / 4) (min (Xmin * dBmin / 8) (eps3 * δ2 / 16) / (18 * (M + 1) ^ 2))
  let muA : ℝ := boundA / (2 * RN_A)
  have hboundA_pos : 0 < boundA := by positivity
  have hmuA_pos : 0 < muA := by positivity
  have hmuA_eq : 2 * muA * RN_A = boundA := by dsimp only [muA]; field_simp [hRNA_pos.ne']
  have hmuA_half : 2 * muA * RN_A ≤ 1 / 4 := by
    rw [hmuA_eq]
    exact min_le_left _ _
  have hmuA_22 : 18 * (M + 1) ^ 2 * (2 * muA * RN_A) ≤ Xmin * dBmin / 8 := by
    rw [hmuA_eq]
    have h2 : boundA ≤ min (Xmin * dBmin / 8) (eps3 * δ2 / 16) / (18 * (M + 1) ^ 2) :=
      min_le_right _ _
    calc 18 * (M + 1) ^ 2 * boundA
        ≤ 18 * (M + 1) ^ 2 * (min (Xmin * dBmin / 8) (eps3 * δ2 / 16) / (18 * (M + 1) ^ 2)) := by
          gcongr
      _ = min (Xmin * dBmin / 8) (eps3 * δ2 / 16) := by field_simp [hMp1]
      _ ≤ Xmin * dBmin / 8 := min_le_left _ _
  have hmuA_31 : 18 * (M + 1) ^ 2 * (2 * muA * RN_A) ≤ eps3 * δ2 / 16 := by
    rw [hmuA_eq]
    have h2 : boundA ≤ min (Xmin * dBmin / 8) (eps3 * δ2 / 16) / (18 * (M + 1) ^ 2) :=
      min_le_right _ _
    calc 18 * (M + 1) ^ 2 * boundA
        ≤ 18 * (M + 1) ^ 2 * (min (Xmin * dBmin / 8) (eps3 * δ2 / 16) / (18 * (M + 1) ^ 2)) := by
          gcongr
      _ = min (Xmin * dBmin / 8) (eps3 * δ2 / 16) := by field_simp [hMp1]
      _ ≤ eps3 * δ2 / 16 := min_le_right _ _
  let RN_B : ℝ := RB ^ (n2 + 1)
  have hRNB_pos : 0 < RN_B := pow_pos (by linarith) (n2 + 1)
  let tgtB : ℝ := min (min (Xmin * dBmin / 8) (eps3 * δ2 / 16)) (etaB n2 / 4)
  have htgtB_pos : 0 < tgtB := by positivity [etaB_pos n2]
  let boundB : ℝ := min (1 / 4) (tgtB / (18 * (M + 1) ^ 2))
  let muB : ℝ := boundB / (2 * RN_B)
  have hboundB_pos : 0 < boundB := by positivity
  have hmuB_pos : 0 < muB := by positivity
  have hmuB_half : 2 * muB * RN_B ≤ 1 / 4 := by
    have h1 : 2 * muB * RN_B = boundB := by dsimp only [muB]; field_simp [hRNB_pos.ne']
    rw [h1]
    exact min_le_left _ _
  have hmuB_tgt : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ tgtB := by
    have h1 : 2 * muB * RN_B = boundB := by dsimp only [muB]; field_simp [hRNB_pos.ne']
    rw [h1]
    have h2 : boundB ≤ tgtB / (18 * (M + 1) ^ 2) := min_le_right _ _
    calc 18 * (M + 1) ^ 2 * boundB
        ≤ 18 * (M + 1) ^ 2 * (tgtB / (18 * (M + 1) ^ 2)) := by gcongr
      _ = tgtB := by field_simp [hMp1]
  have hmuB_22 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ Xmin * dBmin / 8 :=
    hmuB_tgt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmuB_31 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ eps3 * δ2 / 16 :=
    hmuB_tgt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmuB_13 : 18 * (M + 1) ^ 2 * (2 * muB * RN_B) ≤ etaB n2 / 4 :=
    hmuB_tgt.trans (min_le_right _ _)
  let PA : Fin n2 → Point := PA3 q2 eps3 muA RA
  let PB : Fin (n2 + 1) → Point := PB3 m n2 muB RB
  let liftA : Fin n2 → Fin N := fun i => ⟨i.1, by omega⟩
  let liftB : Fin (n2 + 1) → Fin N := fun r => ⟨n2 + r.1, by omega⟩
  let P : Fin N → Point := fun k =>
    if hk : k.1 < n2 then PA ⟨k.1, hk⟩ else PB ⟨k.1 - n2, by omega⟩
  have hPA_eq : ∀ i : Fin n2, P (liftA i) = PA i := fun i => by
    dsimp only [P, liftA]
    simp only [i.2, ↓reduceDIte]
  have hPB_eq : ∀ r : Fin (n2 + 1), P (liftB r) = PB r := fun r => by
    dsimp only [P, liftB]
    have hn : ¬(n2 + r.1 < n2) := by omega
    simp only [hn, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hzA_bnd : ∀ i : Fin n2, |muA * RA ^ (i : ℕ)| ≤ muA * RN_A := fun i => by
    rw [abs_of_nonneg (mul_nonneg hmuA_pos.le (pow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRA_pos i.2.le) hmuA_pos.le
  have hxB_bnd : ∀ r : Fin (n2 + 1), |muB * RB ^ (r : ℕ)| ≤ muB * RN_B := fun r => by
    rw [abs_of_nonneg (mul_nonneg hmuB_pos.le (pow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRB_pos r.2.le) hmuB_pos.le
  have h40 : ∀ i0 i1 i2 i3 : Fin n2, i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      det3 (PA i1 - PA i0) (PA i2 - PA i0) (PA i3 - PA i0) ≠ 0 := by
    intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
    let vA : Fin n2 → Pt2 := fun i => ((q2 i).1, eps3 * (q2 i).2)
    have hside : ∀ a b c : Fin n2,
        side2 (vA a) (vA b) (vA c) = eps3 * side2 (q2 a) (q2 b) (q2 c) := by
      intro a b c
      dsimp only [vA]
      unfold side2 det2
      ring
    have hmax : ∀ a b c : Fin n2, |side2 (q2 a) (q2 b) (q2 c)| ≤ 16 * Y2 := by
      intro a b c
      unfold side2 det2
      have ha1 := hq2_x a
      have hb1 := hq2_x b
      have hc1 := hq2_x c
      have ha2 := hY2 a
      have hb2 := hY2 b
      have hc2 := hY2 c
      have dx1 : |(q2 b).1 - (q2 a).1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
      have dx2 : |(q2 c).1 - (q2 a).1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
      have dy1 : |(q2 b).2 - (q2 a).2| ≤ 2 * Y2 := by
        calc |(q2 b).2 - (q2 a).2| ≤ |(q2 b).2| + |(q2 a).2| := abs_sub _ _
          _ ≤ Y2 + Y2 := add_le_add hb2 ha2
          _ = 2 * Y2 := by ring
      have dy2 : |(q2 c).2 - (q2 a).2| ≤ 2 * Y2 := by
        calc |(q2 c).2 - (q2 a).2| ≤ |(q2 c).2| + |(q2 a).2| := abs_sub _ _
          _ ≤ Y2 + Y2 := add_le_add hc2 ha2
          _ = 2 * Y2 := by ring
      calc |((q2 b).1 - (q2 a).1) * ((q2 c).2 - (q2 a).2) -
            ((q2 b).2 - (q2 a).2) * ((q2 c).1 - (q2 a).1)|
          ≤ |((q2 b).1 - (q2 a).1) * ((q2 c).2 - (q2 a).2)| +
            |((q2 b).2 - (q2 a).2) * ((q2 c).1 - (q2 a).1)| := abs_sub _ _
        _ = |(q2 b).1 - (q2 a).1| * |(q2 c).2 - (q2 a).2| +
            |(q2 b).2 - (q2 a).2| * |(q2 c).1 - (q2 a).1| := by rw [abs_mul, abs_mul]
        _ ≤ 4 * (2 * Y2) + (2 * Y2) * 4 := by gcongr
        _ = 16 * Y2 := by ring
    have hR : 3 * (eps3 * (16 * Y2)) / (eps3 * δ2) + 1 ≤ RA := by
      rw [show 3 * (eps3 * (16 * Y2)) / (eps3 * δ2) = 3 * (16 * Y2) / δ2 by
        field_simp [heps3_pos.ne', hδ2_pos.ne']]
    have hbnd : ∀ a b c : Fin n2, a ≠ b → a ≠ c → b ≠ c →
        eps3 * δ2 ≤ |side2 (vA a) (vA b) (vA c)| ∧
        |side2 (vA a) (vA b) (vA c)| ≤ eps3 * (16 * Y2) := by
      intro a b c hab hac hbc
      rw [hside, abs_mul, abs_of_pos heps3_pos]
      exact ⟨mul_le_mul_of_nonneg_left (hδ2 (a, b, c) ⟨hab, hac, hbc⟩) heps3_pos.le,
        mul_le_mul_of_nonneg_left (hmax a b c) heps3_pos.le⟩
    exact det3_vandermonde_4_xy vA muA RA (eps3 * δ2) (eps3 * (16 * Y2))
      hmuA_pos (mul_pos heps3_pos hδ2_pos) hR hbnd h01 h02 h03 h12 h13 h23
  have h04 : ∀ r0 r1 r2 r3 : Fin (n2 + 1),
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      det3 (PB r1 - PB r0) (PB r2 - PB r0) (PB r3 - PB r0) ≠ 0 := by
    intro r0 r1 r2 r3 h01 h02 h03 h12 h13 h23
    have hbnd : ∀ a b c : Fin (n2 + 1), a ≠ b → a ≠ c → b ≠ c →
        etaB n2 ≤ |side2 (vB a) (vB b) (vB c)| ∧
        |side2 (vB a) (vB b) (vB c)| ≤ 16 * ((n2 : ℝ) + 2) :=
      fun a b c => yz_side2_bnd hm
    exact det3_vandermonde_4_yz vB muB RB (etaB n2) (16 * ((n2 : ℝ) + 2))
      hmuB_pos (etaB_pos n2) (le_refl RB) hbnd h01 h02 h03 h12 h13 h23
  have h31 : ∀ (i0 i1 i2 : Fin n2) (r : Fin (n2 + 1)), i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
      (0 < det3 (PA i1 - PA i0) (PA i2 - PA i0) (PB r - PA i0) ↔
        0 < zB m n2 r * eps3 * side2 (q2 i0) (q2 i1) (q2 i2)) ∧
      (det3 (PA i1 - PA i0) (PA i2 - PA i0) (PB r - PA i0) < 0 ↔
        zB m n2 r * eps3 * side2 (q2 i0) (q2 i1) (q2 i2) < 0) ∧
      det3 (PA i1 - PA i0) (PA i2 - PA i0) (PB r - PA i0) ≠ 0 :=
    fun i0 i1 i2 r h01 h02 h12 =>
      det3_h31_aux hm q2 hY2 hq2_x hM_yB hM_pos heps3_pos hδ2_pos
        (fun a b c hab hac hbc => hδ2 (a, b, c) ⟨hab, hac, hbc⟩)
        heps3_y hmuA_pos hmuB_pos hRNA_pos hRNB_pos hzA_bnd hxB_bnd
        hmuA_half hmuB_half hmuA_31 hmuB_31 r h01 h02 h12
  have h13 : ∀ (r0 r1 r2 : Fin (n2 + 1)) (i : Fin n2), r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
      det3 (PB r1 - PB r0) (PB r2 - PB r0) (PA i - PB r0) ≠ 0 :=
    fun r0 r1 r2 i h01 h02 h12 =>
      det3_h13_aux hm q2 hY2 hq2_x hM_yB hM_pos heps3_pos heps3_y
        hmuA_pos hmuB_pos hRNA_pos hRNB_pos hzA_bnd hxB_bnd
        hmuA_half hmuB_half hmuB_13 i h01 h02 h12
  have h22 : ∀ (p q : Fin n2) (r s : Fin (n2 + 1)), p ≠ q → r ≠ s →
      (0 < det3 (PA q - PA p) (PB r - PA p) (PB s - PA p) ↔
        0 < ((q2 q).1 - (q2 p).1) * dB m n2 r s) ∧
      (det3 (PA q - PA p) (PB r - PA p) (PB s - PA p) < 0 ↔
        ((q2 q).1 - (q2 p).1) * dB m n2 r s < 0) ∧
      det3 (PA q - PA p) (PB r - PA p) (PB s - PA p) ≠ 0 :=
    fun p q r s hpq hrs =>
      det3_h22_aux hm q2 hY2 (by linarith) hq2_x hM_yB hM_pos hXmin_pos
        (fun i j hij => hXmin (i, j) hij) hdBmin_pos rfl
        heps3_pos hmuA_pos hmuB_pos hRNA_pos hRNB_pos hzA_bnd hxB_bnd
        heps3_y hmuA_half hmuB_half heps3_22 hmuA_22 hmuB_22 hpq hrs
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro x1 x2 hx
    by_cases h1 : x1.1 < n2 <;> by_cases h2 : x2.1 < n2
    · have h0 : (PA ⟨x1.1, h1⟩) 0 = (PA ⟨x2.1, h2⟩) 0 := by
        have hx' := congrFun hx 0
        dsimp only [P] at hx'
        simpa [h1, h2] using hx'
      dsimp only [PA, PA3, mk3] at h0
      by_cases heq : (⟨x1.1, h1⟩ : Fin n2) = ⟨x2.1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val heq)
      · exact absurd h0 (hq2_xne _ _ heq)
    · exfalso
      have h0 : (PA ⟨x1.1, h1⟩) 0 = (PB ⟨x2.1 - n2, by omega⟩) 0 := by
        have hx' := congrFun hx 0
        dsimp only [P] at hx'
        simpa [h1, h2] using hx'
      dsimp only [PA, PA3, PB, PB3, mk3] at h0
      have hge1 := (hq2_x ⟨x1.1, h1⟩).1
      have hleB : (muB * RB ^ (⟨x2.1 - n2, by omega⟩ : Fin (n2 + 1)).1) ≤ 1 / 4 := by
        have hb := hxB_bnd ⟨x2.1 - n2, by omega⟩
        rw [abs_le] at hb
        linarith [hb.2]
      linarith
    · exfalso
      have h0 : (PB ⟨x1.1 - n2, by omega⟩) 0 = (PA ⟨x2.1, h2⟩) 0 := by
        have hx' := congrFun hx 0
        dsimp only [P] at hx'
        simpa [h1, h2] using hx'
      dsimp only [PA, PA3, PB, PB3, mk3] at h0
      have hge1 := (hq2_x ⟨x2.1, h2⟩).1
      have hleB : (muB * RB ^ (⟨x1.1 - n2, by omega⟩ : Fin (n2 + 1)).1) ≤ 1 / 4 := by
        have hb := hxB_bnd ⟨x1.1 - n2, by omega⟩
        rw [abs_le] at hb
        linarith [hb.2]
      linarith
    · have h2z : (PB ⟨x1.1 - n2, by omega⟩) 2 = (PB ⟨x2.1 - n2, by omega⟩) 2 := by
        have hx' := congrFun hx 2
        dsimp only [P] at hx'
        simpa [h1, h2] using hx'
      dsimp only [PB, PB3, mk3] at h2z
      by_cases heq : (⟨x1.1 - n2, by omega⟩ : Fin (n2 + 1)) = ⟨x2.1 - n2, by omega⟩
      · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · exfalso
        have hgap := zB_abs_gap (m := m) ⟨x1.1 - n2, by omega⟩ ⟨x2.1 - n2, by omega⟩ heq
        rw [h2z, sub_self, abs_zero] at hgap
        linarith
  · intro i j k t hij hik hit hjk hjt hkt
    let dec : Fin N → Fin n2 ⊕ Fin (n2 + 1) := fun x =>
      if hx : x.1 < n2 then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1 - n2, by omega⟩
    have hP_inl : ∀ (x : Fin N) (a : Fin n2), dec x = Sum.inl a → P x = PA a := by
      intro x a h
      dsimp only [dec, P] at h ⊢
      by_cases hx : x.1 < n2
      · simp only [hx, ↓reduceDIte, Sum.inl.injEq] at h ⊢
        subst h
        rfl
      · simp only [hx, ↓reduceDIte] at h
        exact absurd h Sum.inr_ne_inl
    have hP_inr : ∀ (x : Fin N) (b : Fin (n2 + 1)), dec x = Sum.inr b → P x = PB b := by
      intro x b h
      dsimp only [dec, P] at h ⊢
      by_cases hx : x.1 < n2
      · simp only [hx, ↓reduceDIte] at h
        exact absurd h Sum.inl_ne_inr
      · simp only [hx, ↓reduceDIte, Sum.inr.injEq] at h ⊢
        subst h
        rfl
    have hinjA : ∀ {x y : Fin N} {a b : Fin n2}, x ≠ y → dec x = Sum.inl a →
        dec y = Sum.inl b → a ≠ b := by
      intro x y a b hxy hx hy hab
      dsimp only [dec] at hx hy
      by_cases h1 : x.1 < n2 <;> by_cases h2 : y.1 < n2 <;>
          simp only [h1, h2, ↓reduceDIte] at hx hy
      · apply hxy
        apply Fin.ext
        have h1' := congrArg Fin.val (Sum.inl.inj hx)
        have h2' := congrArg Fin.val (Sum.inl.inj hy)
        have h3 := congrArg Fin.val hab
        dsimp at h1' h2' h3
        omega
      · exact absurd hy Sum.inr_ne_inl
      · exact absurd hx Sum.inr_ne_inl
      · exact absurd hx Sum.inr_ne_inl
    have hinjB : ∀ {x y : Fin N} {a b : Fin (n2 + 1)}, x ≠ y → dec x = Sum.inr a →
        dec y = Sum.inr b → a ≠ b := by
      intro x y a b hxy hx hy hab
      dsimp only [dec] at hx hy
      by_cases h1 : x.1 < n2 <;> by_cases h2 : y.1 < n2 <;>
          simp only [h1, h2, ↓reduceDIte] at hx hy
      · exact absurd hx Sum.inl_ne_inr
      · exact absurd hx Sum.inl_ne_inr
      · exact absurd hy Sum.inl_ne_inr
      · apply hxy
        apply Fin.ext
        have h1' := congrArg Fin.val (Sum.inr.inj hx)
        have h2' := congrArg Fin.val (Sum.inr.inj hy)
        have h3 := congrArg Fin.val hab
        dsimp at h1' h2' h3
        omega
    have h4A : ∀ {x0 x1 x2 x3 : Fin N} {a0 a1 a2 a3 : Fin n2},
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        dec x0 = Sum.inl a0 → dec x1 = Sum.inl a1 → dec x2 = Sum.inl a2 → dec x3 = Sum.inl a3 →
        side P x0 x1 x2 x3 ≠ 0 := by
      intro x0 x1 x2 x3 a0 a1 a2 a3 h01 h02 h03 h12 h13 h23 e0 e1 e2 e3
      unfold side
      rw [hP_inl x0 a0 e0, hP_inl x1 a1 e1, hP_inl x2 a2 e2, hP_inl x3 a3 e3]
      exact h40 a0 a1 a2 a3 (hinjA h01 e0 e1) (hinjA h02 e0 e2) (hinjA h03 e0 e3)
        (hinjA h12 e1 e2) (hinjA h13 e1 e3) (hinjA h23 e2 e3)
    have h4B : ∀ {x0 x1 x2 x3 : Fin N} {b0 b1 b2 b3 : Fin (n2 + 1)},
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        dec x0 = Sum.inr b0 → dec x1 = Sum.inr b1 → dec x2 = Sum.inr b2 → dec x3 = Sum.inr b3 →
        side P x0 x1 x2 x3 ≠ 0 := by
      intro x0 x1 x2 x3 b0 b1 b2 b3 h01 h02 h03 h12 h13 h23 e0 e1 e2 e3
      unfold side
      rw [hP_inr x0 b0 e0, hP_inr x1 b1 e1, hP_inr x2 b2 e2, hP_inr x3 b3 e3]
      exact h04 b0 b1 b2 b3 (hinjB h01 e0 e1) (hinjB h02 e0 e2) (hinjB h03 e0 e3)
        (hinjB h12 e1 e2) (hinjB h13 e1 e3) (hinjB h23 e2 e3)
    have h3A1B : ∀ {x0 x1 x2 x3 : Fin N} {a0 a1 a2 : Fin n2} {b : Fin (n2 + 1)},
        x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
        dec x0 = Sum.inl a0 → dec x1 = Sum.inl a1 → dec x2 = Sum.inl a2 → dec x3 = Sum.inr b →
        side P x0 x1 x2 x3 ≠ 0 := by
      intro x0 x1 x2 x3 a0 a1 a2 b h01 h02 h12 e0 e1 e2 e3
      unfold side
      rw [hP_inl x0 a0 e0, hP_inl x1 a1 e1, hP_inl x2 a2 e2, hP_inr x3 b e3]
      exact (h31 a0 a1 a2 b (hinjA h01 e0 e1) (hinjA h02 e0 e2) (hinjA h12 e1 e2)).2.2
    have h2A2B : ∀ {x0 x1 x2 x3 : Fin N} {a0 a1 : Fin n2} {b0 b1 : Fin (n2 + 1)},
        x0 ≠ x1 → x2 ≠ x3 →
        dec x0 = Sum.inl a0 → dec x1 = Sum.inl a1 → dec x2 = Sum.inr b0 → dec x3 = Sum.inr b1 →
        side P x0 x1 x2 x3 ≠ 0 := by
      intro x0 x1 x2 x3 a0 a1 b0 b1 h01 h23 e0 e1 e2 e3
      unfold side
      rw [hP_inl x0 a0 e0, hP_inl x1 a1 e1, hP_inr x2 b0 e2, hP_inr x3 b1 e3]
      exact (h22 a0 a1 b0 b1 (hinjA h01 e0 e1) (hinjB h23 e2 e3)).2.2
    have h1A3B : ∀ {x0 x1 x2 x3 : Fin N} {a : Fin n2} {b0 b1 b2 : Fin (n2 + 1)},
        x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        dec x0 = Sum.inl a → dec x1 = Sum.inr b0 → dec x2 = Sum.inr b1 → dec x3 = Sum.inr b2 →
        side P x0 x1 x2 x3 ≠ 0 := by
      intro x0 x1 x2 x3 a b0 b1 b2 k12 k13 k23 e0 e1 e2 e3
      rw [side_swap01, side_swap12, side_swap23]
      simp only [neg_ne_zero]
      unfold side
      rw [hP_inr x1 b0 e1, hP_inr x2 b1 e2, hP_inr x3 b2 e3, hP_inl x0 a e0]
      exact h13 b0 b1 b2 a (hinjB k12 e1 e2) (hinjB k13 e1 e3) (hinjB k23 e2 e3)
    rcases hi : dec i with a0 | b0 <;> rcases hj : dec j with a1 | b1 <;>
        rcases hk : dec k with a2 | b2 <;> rcases ht : dec t with a3 | b3
    · exact h4A hij hik hit hjk hjt hkt hi hj hk ht
    · exact h3A1B hij hik hjk hi hj hk ht
    · rw [side_swap23]; exact neg_ne_zero.mpr (h3A1B hij hit hjt hi hj ht hk)
    · exact h2A2B hij hkt hi hj hk ht
    · rw [side_swap12, side_swap23]; simp only [neg_ne_zero]
      exact h3A1B hik hit hkt hi hk ht hj
    · rw [side_swap12]; exact neg_ne_zero.mpr (h2A2B hik hjt hi hk hj ht)
    · rw [side_swap23, side_swap12]; simp only [neg_ne_zero]
      exact h2A2B hit hjk hi ht hj hk
    · exact h1A3B hjk hjt hkt hi hj hk ht
    · rw [side_swap01, side_swap12, side_swap23]; simp only [neg_ne_zero]
      exact h3A1B hjk hjt hkt hj hk ht hi
    · rw [side_swap02]; exact neg_ne_zero.mpr (h2A2B hjk.symm hit hk hj hi ht)
    · rw [side_swap01, side_swap23, side_swap12]; simp only [neg_ne_zero]
      exact h2A2B hjt hik hj ht hi hk
    · rw [side_swap01]; exact neg_ne_zero.mpr (h1A3B hik hit hkt hj hi hk ht)
    · rw [side_swap02, side_swap13]; simp only [neg_ne_zero]
      exact h2A2B hkt hij hk ht hi hj
    · rw [side_swap02]; exact neg_ne_zero.mpr (h1A3B hij.symm hjt hit hk hj hi ht)
    · rw [side_swap03]; exact neg_ne_zero.mpr (h1A3B hjk hij.symm hik.symm ht hj hk hi)
    · exact h4B hij hik hit hjk hjt hkt hi hj hk ht
  · have hhalv : ∀ (e : E o) (r : Fin (n2 + 1)),
        let u := eV (plainEnd o e)
        let v := eV (boldEnd o e)
        let p := min u v
        let q := max u v
        p < q ∧ q.1 < (liftB r).1 ∧ IsHalving P (liftA p) (liftA q) (liftB r) := by
      intro e r u v p q
      have huv : u ≠ v := fun h => plainEnd_ne_boldEnd o e (eV.injective h)
      have hpq : p < q := by
        rcases lt_or_gt_of_ne huv with h | h
        · simp [p, q, h.le]; exact h
        · simp [p, q, h.le]; exact h
      have hql : (liftA q).1 < (liftB r).1 := by
        dsimp [liftA, liftB]
        omega
      refine ⟨hpq, hql, ?_⟩
      have hNsplit : ∀ (Q : Fin N → Prop) [DecidablePred Q],
          (Finset.univ.filter Q).card =
            (Finset.univ.filter fun w : Fin n2 => Q (liftA w)).card +
            (Finset.univ.filter fun s : Fin (n2 + 1) => Q (liftB s)).card := by
        intro Q _
        let Qs : Fin n2 ⊕ Fin (n2 + 1) → Prop := fun x =>
          match x with
          | Sum.inl w => Q (liftA w)
          | Sum.inr s => Q (liftB s)
        have instQs : DecidablePred Qs := fun x => match x with
          | Sum.inl w => inferInstanceAs (Decidable (Q (liftA w)))
          | Sum.inr s => inferInstanceAs (Decidable (Q (liftB s)))
        have hc : (Finset.univ.filter Q).card =
            (@Finset.filter _ Qs instQs Finset.univ).card := by
          refine Finset.card_bij (fun (k : Fin N) _ =>
            if hk : k.1 < n2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n2, by omega⟩) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            dsimp only [Qs]
            split_ifs with h
            · convert hk using 1
            · convert hk using 1
              exact Fin.ext (by dsimp [liftB]; omega)
          · intro k1 _ k2 _ h12
            by_cases h1 : k1.1 < n2 <;> by_cases h2 : k2.1 < n2
            · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at h12
              exact Fin.ext h12
            · simp only [h1, h2, ↓reduceDIte] at h12
              exact absurd h12 Sum.inl_ne_inr
            · simp only [h1, h2, ↓reduceDIte] at h12
              exact absurd h12 Sum.inr_ne_inl
            · simp only [h1, h2, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h12
              exact Fin.ext (by omega)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases x with w | s
            · refine ⟨liftA w, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hx
              · simp only [liftA, w.2, ↓reduceDIte]
            · refine ⟨liftB s, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hx
              · have hn : ¬((liftB s).1 < n2) := by dsimp [liftB]; omega
                simp only [hn, ↓reduceDIte]
                congr 1
                exact Fin.ext (by dsimp [liftB]; omega)
        rw [hc, @card_sum_filter (Fin n2) (Fin (n2 + 1)) _ _ Qs instQs]
        have hfl : (@Finset.filter (Fin n2) (fun w => Qs (Sum.inl w))
            (fun w => instQs (Sum.inl w)) Finset.univ) =
            Finset.univ.filter fun w : Fin n2 => Q (liftA w) := by
          ext w; simp [Qs]
        have hfr : (@Finset.filter (Fin (n2 + 1)) (fun s => Qs (Sum.inr s))
            (fun s => instQs (Sum.inr s)) Finset.univ) =
            Finset.univ.filter fun s : Fin (n2 + 1) => Q (liftB s) := by
          ext s; simp [Qs]
        rw [hfl, hfr]
      have hbalA : (Finset.univ.filter fun w : Fin n2 =>
            0 < side2 (q2 p) (q2 q) (q2 w)).card = (n2 - 2) / 2 ∧
          (Finset.univ.filter fun w : Fin n2 =>
            side2 (q2 p) (q2 q) (q2 w) < 0).card = (n2 - 2) / 2 := by
        have hb := hq2_bal e
        rcases le_total u v with huvle | hvule
        · have hp1 : p = u := min_eq_left huvle
          have hq1 : q = v := max_eq_right huvle
          rw [hp1, hq1]
          exact hb
        · have hp1 : p = v := min_eq_right hvule
          have hq1 : q = u := max_eq_left hvule
          rw [hp1, hq1]
          have hfl : ∀ w : Fin n2, side2 (q2 v) (q2 u) (q2 w) =
              -side2 (q2 u) (q2 v) (q2 w) := fun w => by unfold side2 det2; ring
          have hf1 : (Finset.univ.filter fun w => 0 < side2 (q2 v) (q2 u) (q2 w)) =
              Finset.univ.filter fun w => side2 (q2 u) (q2 v) (q2 w) < 0 := by
            ext w; simp [hfl w]
          have hf2 : (Finset.univ.filter fun w => side2 (q2 v) (q2 u) (q2 w) < 0) =
              Finset.univ.filter fun w => 0 < side2 (q2 u) (q2 v) (q2 w) := by
            ext w; simp [hfl w]
          rw [hf1, hf2]
          exact ⟨hb.2, hb.1⟩
      have hA_eq : ∀ w : Fin n2,
          side P (liftA p) (liftA q) (liftB r) (liftA w) =
            -det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) := fun w => by
        unfold side
        rw [hPA_eq p, hPA_eq q, hPB_eq r, hPA_eq w]
        unfold det3
        simp only [Pi.sub_apply]
        ring
      have hB_eq : ∀ s : Fin (n2 + 1),
          side P (liftA p) (liftA q) (liftB r) (liftB s) =
            det3 (PA q - PA p) (PB r - PA p) (PB s - PA p) := fun s => by
        unfold side
        rw [hPA_eq p, hPA_eq q, hPB_eq r, hPB_eq s]
      have hz_ne : zB m n2 r ≠ 0 := by
        have := (zB_abs_bnd hm r).1
        intro h0
        rw [h0, abs_zero] at this
        linarith
      have hselfA : ∀ w : Fin n2, (w = p ∨ w = q) →
          ¬(0 < side P (liftA p) (liftA q) (liftB r) (liftA w)) ∧
          ¬(side P (liftA p) (liftA q) (liftB r) (liftA w) < 0) ∧
          ¬(0 < side2 (q2 p) (q2 q) (q2 w)) ∧
          ¬(side2 (q2 p) (q2 q) (q2 w) < 0) := by
        intro w hw
        rcases hw with rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hA_eq p, det3_self_sub_mid]; exact lt_irrefl 0
          · rw [hA_eq p, det3_self_sub_mid]; exact lt_irrefl 0
          · unfold side2 det2; ring_nf; exact lt_irrefl 0
          · unfold side2 det2; ring_nf; exact lt_irrefl 0
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hA_eq q, det3_self_same12]; exact lt_irrefl 0
          · rw [hA_eq q, det3_self_same12]; exact lt_irrefl 0
          · unfold side2 det2; ring_nf; exact lt_irrefl 0
          · unfold side2 det2; ring_nf; exact lt_irrefl 0
      have hA_pos_card : (Finset.univ.filter fun w : Fin n2 =>
          0 < side P (liftA p) (liftA q) (liftB r) (liftA w)).card = (n2 - 2) / 2 := by
        rcases lt_or_gt_of_ne hz_ne with hzlt | hzgt
        · have hf : (Finset.univ.filter fun w : Fin n2 =>
              0 < side P (liftA p) (liftA q) (liftB r) (liftA w)) =
              Finset.univ.filter fun w : Fin n2 => 0 < side2 (q2 p) (q2 q) (q2 w) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwp : w = p
            · exact ⟨fun h => absurd h (hselfA w (Or.inl hwp)).1,
                fun h => absurd h (hselfA w (Or.inl hwp)).2.2.1⟩
            · by_cases hwq : w = q
              · exact ⟨fun h => absurd h (hselfA w (Or.inr hwq)).1,
                  fun h => absurd h (hselfA w (Or.inr hwq)).2.2.1⟩
              · rw [hA_eq w]
                have h31s := (h31 p q w r hpq.ne (Ne.symm hwp) (Ne.symm hwq))
                have heq : 0 < -det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) ↔
                    det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) < 0 := by
                  constructor <;> intro h <;> linarith
                rw [heq, h31s.2.1, mul_neg_iff_neg_left' (mul_neg_of_neg_of_pos hzlt heps3_pos)]
          rw [hf, hbalA.1]
        · have hf : (Finset.univ.filter fun w : Fin n2 =>
              0 < side P (liftA p) (liftA q) (liftB r) (liftA w)) =
              Finset.univ.filter fun w : Fin n2 => side2 (q2 p) (q2 q) (q2 w) < 0 := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwp : w = p
            · exact ⟨fun h => absurd h (hselfA w (Or.inl hwp)).1,
                fun h => absurd h (hselfA w (Or.inl hwp)).2.2.2⟩
            · by_cases hwq : w = q
              · exact ⟨fun h => absurd h (hselfA w (Or.inr hwq)).1,
                  fun h => absurd h (hselfA w (Or.inr hwq)).2.2.2⟩
              · rw [hA_eq w]
                have h31s := (h31 p q w r hpq.ne (Ne.symm hwp) (Ne.symm hwq))
                have heq : 0 < -det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) ↔
                    det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) < 0 := by
                  constructor <;> intro h <;> linarith
                rw [heq, h31s.2.1, mul_neg_iff_pos_left' (mul_pos hzgt heps3_pos)]
          rw [hf, hbalA.2]
      have hA_neg_card : (Finset.univ.filter fun w : Fin n2 =>
          side P (liftA p) (liftA q) (liftB r) (liftA w) < 0).card = (n2 - 2) / 2 := by
        rcases lt_or_gt_of_ne hz_ne with hzlt | hzgt
        · have hf : (Finset.univ.filter fun w : Fin n2 =>
              side P (liftA p) (liftA q) (liftB r) (liftA w) < 0) =
              Finset.univ.filter fun w : Fin n2 => side2 (q2 p) (q2 q) (q2 w) < 0 := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwp : w = p
            · exact ⟨fun h => absurd h (hselfA w (Or.inl hwp)).2.1,
                fun h => absurd h (hselfA w (Or.inl hwp)).2.2.2⟩
            · by_cases hwq : w = q
              · exact ⟨fun h => absurd h (hselfA w (Or.inr hwq)).2.1,
                  fun h => absurd h (hselfA w (Or.inr hwq)).2.2.2⟩
              · rw [hA_eq w]
                have h31s := (h31 p q w r hpq.ne (Ne.symm hwp) (Ne.symm hwq))
                have heq : -det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) < 0 ↔
                    0 < det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) := by
                  constructor <;> intro h <;> linarith
                rw [heq, h31s.1, mul_pos_iff_neg_left' (mul_neg_of_neg_of_pos hzlt heps3_pos)]
          rw [hf, hbalA.2]
        · have hf : (Finset.univ.filter fun w : Fin n2 =>
              side P (liftA p) (liftA q) (liftB r) (liftA w) < 0) =
              Finset.univ.filter fun w : Fin n2 => 0 < side2 (q2 p) (q2 q) (q2 w) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hwp : w = p
            · exact ⟨fun h => absurd h (hselfA w (Or.inl hwp)).2.1,
                fun h => absurd h (hselfA w (Or.inl hwp)).2.2.1⟩
            · by_cases hwq : w = q
              · exact ⟨fun h => absurd h (hselfA w (Or.inr hwq)).2.1,
                  fun h => absurd h (hselfA w (Or.inr hwq)).2.2.1⟩
              · rw [hA_eq w]
                have h31s := (h31 p q w r hpq.ne (Ne.symm hwp) (Ne.symm hwq))
                have heq : -det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) < 0 ↔
                    0 < det3 (PA q - PA p) (PA w - PA p) (PB r - PA p) := by
                  constructor <;> intro h <;> linarith
                rw [heq, h31s.1, mul_pos_iff_of_pos_left (mul_pos hzgt heps3_pos)]
          rw [hf, hbalA.1]
      have hx_ne : (q2 q).1 - (q2 p).1 ≠ 0 := sub_ne_zero.mpr (hq2_xne q p hpq.ne.symm)
      have hBbal := dB_bal hm r
      have hB_pos_card : (Finset.univ.filter fun s : Fin (n2 + 1) =>
          0 < side P (liftA p) (liftA q) (liftB r) (liftB s)).card = m := by
        rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
        · have hf : (Finset.univ.filter fun s : Fin (n2 + 1) =>
              0 < side P (liftA p) (liftA q) (liftB r) (liftB s)) =
              Finset.univ.filter fun s : Fin (n2 + 1) => dB m n2 r s < 0 := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_eq s]
            by_cases hsr : r = s
            · subst hsr
              have hs0 : det3 (PA q - PA p) (PB r - PA p) (PB r - PA p) = 0 :=
                det3_self_same23 _ _
              have hd0 : dB m n2 r r = 0 := by unfold dB; ring
              rw [hs0, hd0]
            · rw [(h22 p q r s hpq.ne hsr).1, mul_pos_iff_neg_left' hxlt]
          rw [hf, hBbal.2]
        · have hf : (Finset.univ.filter fun s : Fin (n2 + 1) =>
              0 < side P (liftA p) (liftA q) (liftB r) (liftB s)) =
              Finset.univ.filter fun s : Fin (n2 + 1) => 0 < dB m n2 r s := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_eq s]
            by_cases hsr : r = s
            · subst hsr
              have hs0 : det3 (PA q - PA p) (PB r - PA p) (PB r - PA p) = 0 :=
                det3_self_same23 _ _
              have hd0 : dB m n2 r r = 0 := by unfold dB; ring
              rw [hs0, hd0]
            · rw [(h22 p q r s hpq.ne hsr).1, mul_pos_iff_of_pos_left hxgt]
          rw [hf, hBbal.1]
      have hB_neg_card : (Finset.univ.filter fun s : Fin (n2 + 1) =>
          side P (liftA p) (liftA q) (liftB r) (liftB s) < 0).card = m := by
        rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
        · have hf : (Finset.univ.filter fun s : Fin (n2 + 1) =>
              side P (liftA p) (liftA q) (liftB r) (liftB s) < 0) =
              Finset.univ.filter fun s : Fin (n2 + 1) => 0 < dB m n2 r s := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_eq s]
            by_cases hsr : r = s
            · subst hsr
              have hs0 : det3 (PA q - PA p) (PB r - PA p) (PB r - PA p) = 0 :=
                det3_self_same23 _ _
              have hd0 : dB m n2 r r = 0 := by unfold dB; ring
              rw [hs0, hd0]
            · rw [(h22 p q r s hpq.ne hsr).2.1, mul_neg_iff_neg_left' hxlt]
          rw [hf, hBbal.1]
        · have hf : (Finset.univ.filter fun s : Fin (n2 + 1) =>
              side P (liftA p) (liftA q) (liftB r) (liftB s) < 0) =
              Finset.univ.filter fun s : Fin (n2 + 1) => dB m n2 r s < 0 := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_eq s]
            by_cases hsr : r = s
            · subst hsr
              have hs0 : det3 (PA q - PA p) (PB r - PA p) (PB r - PA p) = 0 :=
                det3_self_same23 _ _
              have hd0 : dB m n2 r r = 0 := by unfold dB; ring
              rw [hs0, hd0]
            · rw [(h22 p q r s hpq.ne hsr).2.1, mul_neg_iff_pos_left' hxgt]
          rw [hf, hBbal.2]
      unfold IsHalving
      rw [hNsplit, hNsplit, hA_pos_card, hB_pos_card, hA_neg_card, hB_neg_card]
      constructor <;> omega
    unfold halvingCount
    have hcard : mE o * (n2 + 1) = Fintype.card (E o × Fin (n2 + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      rfl
    rw [hcard, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun p : E o × Fin (n2 + 1) =>
        (liftA (min (eV (plainEnd o p.1)) (eV (boldEnd o p.1))),
          liftA (max (eV (plainEnd o p.1)) (eV (boldEnd o p.1))), liftB p.2))
      ?_ ?_
    · intro ⟨e, r⟩ _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hhalv e r
      exact ⟨h.1, h.2.1, h.2.2⟩
    · intro ⟨e1, r1⟩ _ ⟨e2, r2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hmin, hmax, hB⟩
      have hr : r1 = r2 := Fin.ext (by
        have := congrArg Fin.val hB; dsimp [liftB] at this; omega)
      have hmin' : min (eV (plainEnd o e1)) (eV (boldEnd o e1)) =
          min (eV (plainEnd o e2)) (eV (boldEnd o e2)) := Fin.ext (by
        have := congrArg Fin.val hmin; exact this)
      have hmax' : max (eV (plainEnd o e1)) (eV (boldEnd o e1)) =
          max (eV (plainEnd o e2)) (eV (boldEnd o e2)) := Fin.ext (by
        have := congrArg Fin.val hmax; exact this)
      have hpairs : (eV (plainEnd o e1) = eV (plainEnd o e2) ∧
            eV (boldEnd o e1) = eV (boldEnd o e2)) ∨
          (eV (plainEnd o e1) = eV (boldEnd o e2) ∧
            eV (boldEnd o e1) = eV (plainEnd o e2)) := by
        rcases le_total (eV (plainEnd o e1)) (eV (boldEnd o e1)) with h1 | h1 <;>
            rcases le_total (eV (plainEnd o e2)) (eV (boldEnd o e2)) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2] at hmin'
          rw [max_eq_right h1, max_eq_right h2] at hmax'
          exact Or.inl ⟨hmin', hmax'⟩
        · rw [min_eq_left h1, min_eq_right h2] at hmin'
          rw [max_eq_right h1, max_eq_left h2] at hmax'
          exact Or.inr ⟨hmin', hmax'⟩
        · rw [min_eq_right h1, min_eq_left h2] at hmin'
          rw [max_eq_left h1, max_eq_right h2] at hmax'
          exact Or.inr ⟨hmax', hmin'⟩
        · rw [min_eq_right h1, min_eq_right h2] at hmin'
          rw [max_eq_left h1, max_eq_left h2] at hmax'
          exact Or.inl ⟨hmax', hmin'⟩
      have he : e1 = e2 := edge_unordered_inj (by
        rcases hpairs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨eV.injective ha, eV.injective hb⟩
        · exact Or.inr ⟨eV.injective ha, eV.injective hb⟩)
      exact Prod.ext he hr

lemma nat_le_four_pow (o : ℕ) : o ≤ 4 ^ o := by
  induction o with
  | zero => norm_num
  | succ o ih =>
    have h1 : 1 ≤ 4 ^ o := Nat.one_le_pow o 4 (by omega)
    rw [pow_succ']
    omega

theorem solution_lower : Boundless.Problems.Reserve.HalvingPlanes.Lower := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro N0
  let o := max N0 20
  have ho_ge20 : 20 ≤ o := le_max_right N0 20
  have ho_geN : N0 ≤ o := le_max_left N0 20
  obtain ⟨P, hGP, hcnt⟩ := exists_halving_3d o
  let n2 := nV o
  let n := 2 * n2 + 1
  have hn_ge : N0 ≤ n := by
    have h1 := nV_ge_four_pow o
    have h2 := nat_le_four_pow o
    change N0 ≤ 2 * nV o + 1
    omega
  refine ⟨n, hn_ge, by omega, P, hGP, ?_⟩
  have hn2_ge : 2 ≤ n2 := (nV_ge_four_pow o).trans' (by
    have : 1 ≤ 4 ^ o := Nat.one_le_pow o 4 (by omega)
    omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hexp
      _ = 1 := Real.log_exp 1
  have hn_le_pow : n ≤ 2 ^ ((o + 4) ^ 2) := by
    have hn2p := nV_le_pow o
    change nV o ≤ _ at hn2p
    have h1 : 2 * n2 + 1 ≤ 2 ^ (o * o + 5 * o + 3) := by
      have h0 : 1 ≤ 2 ^ (o * o + 5 * o + 1) := Nat.one_le_two_pow
      calc 2 * n2 + 1 ≤ 2 * 2 ^ (o * o + 5 * o + 1) + 2 ^ (o * o + 5 * o + 1) := by omega
        _ = 3 * 2 ^ (o * o + 5 * o + 1) := by ring
        _ ≤ 4 * 2 ^ (o * o + 5 * o + 1) := by omega
        _ = 2 ^ 2 * 2 ^ (o * o + 5 * o + 1) := rfl
        _ = 2 ^ (o * o + 5 * o + 3) := by rw [← pow_add]; ring_nf
    calc 2 * n2 + 1 ≤ 2 ^ (o * o + 5 * o + 3) := h1
      _ ≤ 2 ^ ((o + 4) ^ 2) := by
          apply Nat.pow_le_pow_right (by omega)
          nlinarith
  have hlogn_le : Real.log (n : ℝ) ≤ ((o : ℝ) + 4) ^ 2 := by
    have hn_r : (n : ℝ) ≤ ((2 ^ ((o + 4) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hn_le_pow
    push_cast at hn_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ ((o + 4) ^ 2)) :=
          Real.log_le_log hn_pos hn_r
      _ = ((o + 4 : ℕ) : ℝ) ^ 2 * Real.log 2 := by
          rw [Real.log_pow]
          push_cast
          ring
      _ = ((o : ℝ) + 4) ^ 2 * Real.log 2 := by push_cast; ring
      _ ≤ ((o : ℝ) + 4) ^ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left hlog2 (sq_nonneg _)
      _ = ((o : ℝ) + 4) ^ 2 := mul_one _
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ (o : ℝ) + 4 := by
    calc Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (((o : ℝ) + 4) ^ 2) :=
          Real.sqrt_le_sqrt hlogn_le
      _ = (o : ℝ) + 4 := Real.sqrt_sq (by positivity)
  have hexp_le : Real.exp ((1 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤
      (1 / 10 : ℝ) * (8 / 5 : ℝ) ^ o := by
    have hexp_25 : Real.exp (1 / 25 : ℝ) ≤ 25 / 24 := by
      have h1 := Real.add_one_le_exp (-(1 / 25 : ℝ))
      have hpos : (0 : ℝ) < 24 / 25 := by norm_num
      have hmul : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by linarith
      have hexp_neg : Real.exp (-(1 / 25 : ℝ)) = (Real.exp (1 / 25 : ℝ))⁻¹ := Real.exp_neg _
      rw [hexp_neg] at hmul
      have hinv : Real.exp (1 / 25 : ℝ) ≤ (24 / 25 : ℝ)⁻¹ := by
        calc Real.exp (1 / 25 : ℝ) = ((Real.exp (1 / 25 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
          _ ≤ (24 / 25 : ℝ)⁻¹ := inv_anti₀ hpos hmul
      linarith
    have h25_le : (25 / 24 : ℝ) ≤ 8 / 5 := by norm_num
    have h5 : (10 : ℝ) ≤ (8 / 5 : ℝ) ^ 5 := by norm_num
    have hlin : (1 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ ((o - 5 : ℕ) : ℝ) * (1 / 25) := by
      have hc1 : (o : ℝ) + 4 ≤ 4 * (((o - 5 : ℕ) : ℝ)) := by
        have hcast : ((o - 5 : ℕ) : ℝ) = (o : ℝ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ o)]
          push_cast
          ring
        have ho_r : (20 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho_ge20
        linarith
      linarith
    calc Real.exp ((1 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
        ≤ Real.exp (((o - 5 : ℕ) : ℝ) * (1 / 25 : ℝ)) := Real.exp_le_exp.mpr hlin
      _ = (Real.exp (1 / 25 : ℝ)) ^ (o - 5) := by rw [Real.exp_nat_mul]
      _ ≤ (8 / 5 : ℝ) ^ (o - 5) := by
          exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp_25.trans h25_le) (o - 5)
      _ = (1 / 10 : ℝ) * 10 * (8 / 5 : ℝ) ^ (o - 5) := by ring
      _ ≤ (1 / 10 : ℝ) * (8 / 5 : ℝ) ^ 5 * (8 / 5 : ℝ) ^ (o - 5) := by
          gcongr
      _ = (1 / 10 : ℝ) * ((8 / 5 : ℝ) ^ 5 * (8 / 5 : ℝ) ^ (o - 5)) := by ring
      _ = (1 / 10 : ℝ) * (8 / 5 : ℝ) ^ o := by
          rw [← pow_add, show 5 + (o - 5) = o by omega]
  have hmE_lb : (n2 : ℝ) / 2 * (8 / 5 : ℝ) ^ o ≤ (mE o : ℝ) := by
    have hnat : 8 ^ o * n2 ≤ 5 ^ o * (2 * mE o) := edge_ratio_lb o
    have hr : (8 : ℝ) ^ o * (n2 : ℝ) ≤ (5 : ℝ) ^ o * (2 * (mE o : ℝ)) := by exact_mod_cast hnat
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ o := by positivity
    rw [div_pow]
    calc (n2 : ℝ) / 2 * ((8 : ℝ) ^ o / (5 : ℝ) ^ o)
        = ((8 : ℝ) ^ o * (n2 : ℝ)) / (2 * (5 : ℝ) ^ o) := by ring
      _ ≤ ((5 : ℝ) ^ o * (2 * (mE o : ℝ))) / (2 * (5 : ℝ) ^ o) := by gcongr
      _ = (mE o : ℝ) := by field_simp [h5pos.ne']
  have hn_sq : ((n : ℝ) ^ 2) / 5 ≤ (n2 : ℝ) * ((n2 : ℝ) + 1) := by
    have hn2_1 : (1 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n2)
    have hrw : (n : ℝ) = 2 * (n2 : ℝ) + 1 := by push_cast [n]; ring
    rw [hrw]
    nlinarith
  have hcomb : (n : ℝ) ^ 2 * ((1 / 10 : ℝ) * (8 / 5 : ℝ) ^ o) ≤
      ((mE o * (n2 + 1) : ℕ) : ℝ) := by
    push_cast
    have hpow85 : 0 ≤ (8 / 5 : ℝ) ^ o := by positivity
    calc (n : ℝ) ^ 2 * ((1 / 10 : ℝ) * (8 / 5 : ℝ) ^ o)
        = ((n : ℝ) ^ 2 / 5) * ((8 / 5 : ℝ) ^ o / 2) := by ring
      _ ≤ ((n2 : ℝ) * ((n2 : ℝ) + 1)) * ((8 / 5 : ℝ) ^ o / 2) := by gcongr
      _ = ((n2 : ℝ) / 2 * (8 / 5 : ℝ) ^ o) * ((n2 : ℝ) + 1) := by ring
      _ ≤ (mE o : ℝ) * ((n2 : ℝ) + 1) := by gcongr
  have hcnt_r : ((mE o * (n2 + 1) : ℕ) : ℝ) ≤ (halvingCount P : ℝ) := by
    exact_mod_cast hcnt
  calc (n : ℝ) ^ 2 * Real.exp ((1 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
      ≤ (n : ℝ) ^ 2 * ((1 / 10 : ℝ) * (8 / 5 : ℝ) ^ o) := by gcongr
    _ ≤ ((mE o * (n2 + 1) : ℕ) : ℝ) := hcomb
    _ ≤ (halvingCount P : ℝ) := hcnt_r

end

end HalvingPlanesProof

theorem BR.solution : Boundless.Problems.Reserve.HalvingPlanes.Lower :=
  HalvingPlanesProof.solution_lower
