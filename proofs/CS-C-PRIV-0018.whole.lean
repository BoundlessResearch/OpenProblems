import Boundless.Featured.Targets

open PrefixFactorization

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hlt : x < 0 := Rat.not_le.mp hx
    have hpos : 0 < 0 - x := (Rat.lt_iff_sub_pos x 0).mp hlt
    have hneg : 0 ≤ -x := by
      rw [Rat.sub_eq_add_neg, Rat.zero_add] at hpos
      exact Rat.le_of_lt hpos
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : 0 + 0 ≤ a + 0 := Rat.add_le_add_right.mpr ha
  have h2 : a + 0 ≤ a + b := Rat.add_le_add_left.mpr hb
  have h3 := Rat.le_trans h1 h2
  rw [Rat.add_zero] at h3
  exact h3

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem rat_mul_le_mul_of_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := Rat.mul_le_mul_of_nonneg_left hcd ha
  have h2 : a * d ≤ b * d := by
    rw [Rat.mul_comm a d, Rat.mul_comm b d]
    exact Rat.mul_le_mul_of_nonneg_left hab hd
  exact Rat.le_trans h1 h2

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_two_mul (x : Rat) : 2 * x = x + x := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem rat_add_four (a b c d : Rat) : a + b + (c + d) = a + c + (b + d) := by
  rw [Rat.add_assoc a b, ← Rat.add_assoc b c, Rat.add_comm b c, Rat.add_assoc c b, ← Rat.add_assoc]

private theorem rat_lagrange_term (ax bx ay by_ : Rat) :
    (ax * by_ - ay * bx) * (ax * by_ - ay * bx) =
      (ax * ax) * (by_ * by_) + (bx * bx) * (ay * ay) - 2 * (ax * bx) * (ay * by_) := by
  rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
  have h1 : ax * by_ * (ax * by_) = ax * ax * (by_ * by_) := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc by_ ax, Rat.mul_comm by_ ax, Rat.mul_assoc, ← Rat.mul_assoc]
  have h2 : ay * bx * (ay * bx) = bx * bx * (ay * ay) := by
    rw [Rat.mul_comm ay bx, Rat.mul_assoc, ← Rat.mul_assoc ay bx, Rat.mul_comm ay bx,
        Rat.mul_assoc, ← Rat.mul_assoc]
  have h3 : ax * by_ * (ay * bx) = ax * bx * (ay * by_) := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc by_ ay, Rat.mul_comm by_ ay, Rat.mul_assoc,
        Rat.mul_comm by_ bx, ← Rat.mul_assoc ay bx, Rat.mul_comm ay bx, Rat.mul_assoc,
        ← Rat.mul_assoc]
  have h4 : ay * bx * (ax * by_) = ax * bx * (ay * by_) := by
    rw [Rat.mul_comm (ay * bx), h3]
  rw [h1, h2, h3, h4, rat_two_mul, Rat.add_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [Rat.add_comm (-(ax * bx * (ay * by_))) (bx * bx * (ay * ay))]
  exact rat_add_four (ax * ax * (by_ * by_)) (-(ax * bx * (ay * by_)))
    (bx * bx * (ay * ay)) (-(ax * bx * (ay * by_)))

private theorem list_sum_add {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact rat_add_four (f a) (g a) ((t.map f).sum) ((t.map g).sum)

private theorem list_sum_sub {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp [Rat.sub_eq_add_neg, Rat.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    exact rat_add_four (f a) (-g a) ((t.map f).sum) (-(t.map g).sum)

private theorem list_sum_mul_left {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

private theorem list_sum_nonneg {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Rat.le_refl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact rat_add_nonneg (hf a List.mem_cons_self)
      (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

private theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → Rat)
    (hfg : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Rat.le_refl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact rat_add_le_add (hfg a List.mem_cons_self)
      (ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)))

private theorem list_sum_zero_of_all_zero {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem a hx)), Rat.zero_add]

private theorem rat_cs_step_id (p q r s t : Rat) :
    (p + q + (r + s)) + ((-p + -t) + (-t + -u)) =
      (s + -u) + ((q + r) + (-t + -t)) := by
  have hc1 : (p + q) + (r + s) = p + (q + r + s) := by
    rw [Rat.add_assoc p q, ← Rat.add_assoc q r s]
  have hc2 : (-p + -t) + (-t + -u) = -p + ((-t + -t) + -u) := by
    rw [Rat.add_assoc (-p) (-t), ← Rat.add_assoc (-t) (-t) (-u)]
  rw [hc1, hc2, rat_add_four, Rat.add_neg_cancel, Rat.zero_add]
  rw [Rat.add_comm (q + r) s, Rat.add_comm (-t + -t) (-u)]
  exact rat_add_four s (q + r) (-u) (-t + -t)

private theorem list_cauchy_schwarz {α : Type} (l : List α) (a b : α → Rat) :
    (l.map (fun x => a x * b x)).sum * (l.map (fun x => a x * b x)).sum ≤
      (l.map (fun x => a x * a x)).sum * (l.map (fun x => b x * b x)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Rat.le_refl
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    let ax := a x
    let bx := b x
    let A := (t.map (fun y => a y * a y)).sum
    let B := (t.map (fun y => b y * b y)).sum
    let S := (t.map (fun y => a y * b y)).sum
    have hih : 0 ≤ A * B - S * S := (Rat.le_iff_sub_nonneg (S * S) (A * B)).mp ih
    have hlag_nonneg : 0 ≤ (t.map (fun y => (ax * b y - a y * bx) * (ax * b y - a y * bx))).sum :=
      list_sum_nonneg t _ (fun y _ => rat_sq_nonneg _)
    have hlag_eq :
        (t.map (fun y => (ax * b y - a y * bx) * (ax * b y - a y * bx))).sum =
          (ax * ax) * B + (bx * bx) * A - 2 * (ax * bx) * S := by
      have hfn : (fun y => (ax * b y - a y * bx) * (ax * b y - a y * bx)) =
          (fun y => (ax * ax) * (b y * b y) + (bx * bx) * (a y * a y) -
            2 * (ax * bx) * (a y * b y)) := funext (fun y => rat_lagrange_term ax bx (a y) (b y))
      rw [hfn, list_sum_sub, list_sum_add,
          list_sum_mul_left, list_sum_mul_left, list_sum_mul_left]
    rw [hlag_eq] at hlag_nonneg
    have hstep : 0 ≤ (ax * ax + A) * (bx * bx + B) - (ax * bx + S) * (ax * bx + S) := by
      have hsum : 0 ≤ (A * B - S * S) + ((ax * ax) * B + (bx * bx) * A - 2 * (ax * bx) * S) :=
        rat_add_nonneg hih hlag_nonneg
      have hid : (ax * ax + A) * (bx * bx + B) - (ax * bx + S) * (ax * bx + S) =
          (A * B - S * S) + ((ax * ax) * B + (bx * bx) * A - 2 * (ax * bx) * S) := by
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.add_mul, Rat.mul_add, Rat.mul_add]
        have hm1 : ax * ax * (bx * bx) = ax * bx * (ax * bx) := by
          rw [Rat.mul_assoc, ← Rat.mul_assoc ax bx bx, Rat.mul_comm ax bx,
              Rat.mul_assoc, ← Rat.mul_assoc ax bx (ax * bx), Rat.mul_comm bx ax]
        have hm2 : A * (bx * bx) = bx * bx * A := Rat.mul_comm _ _
        have hm3 : S * (ax * bx) = ax * bx * S := Rat.mul_comm _ _
        rw [hm1, hm2, hm3, rat_two_mul, Rat.add_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        exact rat_cs_step_id (ax * bx * (ax * bx)) (ax * ax * B) (bx * bx * A) (A * B)
          (ax * bx * S) (u := S * S)
      rw [hid]
      exact hsum
    exact (Rat.le_iff_sub_nonneg _ _).mpr hstep

private theorem list_sum_const_one {α : Type} (l : List α) :
    (l.map (fun _ => (1 : Rat))).sum = (l.length : Rat) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Rat.natCast_add, Rat.add_comm]
    rfl

private theorem list_sum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    (l : List α) (hnod : l.Nodup) (j : α) (hj : j ∈ l) (f : α → Rat) :
    (l.map (fun h => if h = j then f h else 0)).sum = f j := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnd : a ∉ t ∧ t.Nodup := List.nodup_cons.mp hnod
    by_cases haj : a = j
    · subst haj
      have htail : (t.map (fun h => if h = a then f h else 0)).sum = 0 := by
        apply list_sum_zero_of_all_zero
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        simp [hne]
      simp [htail, Rat.add_zero]
    · have hjt : j ∈ t := by
        cases hj with
        | head => exact absurd rfl haj
        | tail _ h => exact h
      simp [haj, ih hnd.2 hjt, Rat.zero_add]

private theorem lower_bound_one (n : Nat) (hn : 0 < n) : LowerBound n 1 := by
  intro cost hfeas
  rcases hfeas with ⟨w, L, R, rowSq, colSq, _hrow0, hcol0, hprod, hrec, hrow, hcol⟩
  let z : Fin n := ⟨0, hn⟩
  have hdiag : total w (fun h => L z h * R h z) = 1 := by
    have h := hrec z z
    simpa [prefixEntry] using h
  have hcs := list_cauchy_schwarz (List.finRange w) (fun h => L z h) (fun h => R h z)
  have hS1 : (1 : Rat) ≤ total w (fun h => L z h * L z h) * total w (fun h => R h z * R h z) := by
    change (total w (fun h => L z h * R h z)) * (total w (fun h => L z h * R h z)) ≤
      total w (fun h => L z h * L z h) * total w (fun h => R h z * R h z) at hcs
    rw [hdiag, Rat.mul_one] at hcs
    exact hcs
  have hA0 : 0 ≤ total w (fun h => L z h * L z h) :=
    list_sum_nonneg (List.finRange w) _ (fun x _ => rat_sq_nonneg _)
  have hbound : total w (fun h => L z h * L z h) * total w (fun h => R h z * R h z) ≤
      rowSq * colSq :=
    rat_mul_le_mul_of_nonneg hA0 hcol0 (hrow z) (hcol z)
  exact Rat.le_trans hS1 (Rat.le_trans hbound hprod)

private theorem upper_bound_n (n : Nat) : UpperBound n (n : Rat) := by
  refine ⟨n, (fun i h => prefixEntry i h), (fun h j => if h = j then 1 else 0), (n : Rat), 1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Rat.natCast_nonneg
  · exact Rat.natCast_nonneg (a := 1)
  · rw [Rat.mul_one]
    exact Rat.le_refl
  · intro i j
    unfold total
    have hfn : (fun h : Fin n => prefixEntry i h * (if h = j then (1 : Rat) else 0)) =
        (fun h : Fin n => if h = j then prefixEntry i h else 0) := by
      funext h
      by_cases hhj : h = j
      · simp [hhj, Rat.mul_one]
      · simp [hhj, Rat.mul_zero]
    rw [hfn]
    exact list_sum_ite_eq_of_nodup (List.finRange n) (List.nodup_finRange n) j
      (List.mem_finRange j) (fun h => prefixEntry i h)
  · intro i
    unfold total
    have hle : ((List.finRange n).map (fun h => prefixEntry i h * prefixEntry i h)).sum ≤
        ((List.finRange n).map (fun _ => (1 : Rat))).sum := by
      apply list_sum_le_sum
      intro h _
      unfold prefixEntry
      by_cases hle : h ≤ i
      · simp [hle, Rat.mul_one]
      · simp [hle, Rat.mul_zero]
        exact Rat.natCast_nonneg (a := 1)
    rw [list_sum_const_one, List.length_finRange] at hle
    exact hle
  · intro j
    unfold total
    have hfn : (fun h : Fin n => (if h = j then (1 : Rat) else 0) * (if h = j then 1 else 0)) =
        (fun h : Fin n => if h = j then (1 : Rat) else 0) := by
      funext h
      by_cases hhj : h = j
      · simp [hhj, Rat.mul_one]
      · simp [hhj, Rat.mul_zero]
    rw [hfn]
    have heq := list_sum_ite_eq_of_nodup (List.finRange n) (List.nodup_finRange n) j
      (List.mem_finRange j) (fun _ => (1 : Rat))
    rw [heq]
    exact Rat.le_refl

theorem BR.solution : Boundless.Targets.PrefixFactorization_whole := by
  intro n hn
  exact ⟨lower_bound_one n hn, upper_bound_n n⟩
