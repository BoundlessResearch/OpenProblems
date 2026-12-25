import Boundless.Problems.Curated.NoThreeInLine
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NoThreeInLineSmallGrids

open Boundless.Problems.Curated.NoThreeInLine

private abbrev Pt := Nat × Nat

private theorem blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem blt_false {a b : Nat} (h : Nat.blt a b = false) : ¬ (a < b) := by
  intro hlt
  have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
  rw [ht] at h; cases h

private theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : ¬ (a ≤ b) := by
  intro hle
  have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
  rw [ht] at h; cases h

private theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  subst heq
  have ht : Nat.beq a a = true := Nat.beq_refl a
  rw [ht] at h; cases h

private def lexLt (p q : Pt) : Bool :=
  match Nat.blt p.1 q.1 with
  | true => true
  | false =>
    match Nat.beq p.1 q.1 with
    | true => Nat.blt p.2 q.2
    | false => false

private def lexLtProp (p q : Pt) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private theorem lexLt_iff (p q : Pt) : lexLt p q = true ↔ lexLtProp p q := by
  unfold lexLt lexLtProp
  cases h1 : Nat.blt p.1 q.1
  · cases h2 : Nat.beq p.1 q.1
    · simp only [Bool.false_eq_true, false_iff, not_or, not_and]
      have h1' : ¬ (p.1 < q.1) := blt_false h1
      have h2' : p.1 ≠ q.1 := beq_false h2
      exact ⟨h1', fun heq _ => h2' heq⟩
    · simp only [Nat.blt_eq]
      have h1' : ¬ (p.1 < q.1) := blt_false h1
      have h2' : p.1 = q.1 := beq_true h2
      constructor
      · intro h; exact Or.inr ⟨h2', h⟩
      · intro h; rcases h with h | ⟨_, h⟩
        · exact False.elim (h1' h)
        · exact h
  · have h1' : p.1 < q.1 := blt_true h1
    simp [h1']

private theorem lexLtProp_trans {p q r : Pt}
    (h1 : lexLtProp p q) (h2 : lexLtProp q r) : lexLtProp p r := by
  rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
  · left; omega
  · left; omega
  · left; omega
  · right; omega

private theorem lexLtProp_irrefl (p : Pt) : ¬ lexLtProp p p := by
  intro h
  rcases h with h | ⟨_, h⟩ <;> omega

private theorem lexLtProp_total {p q : Pt} (hne : p ≠ q) :
    lexLtProp p q ∨ lexLtProp q p := by
  by_cases hx : p.1 = q.1
  · by_cases hy : p.2 < q.2
    · left; exact Or.inr ⟨hx, hy⟩
    · right
      have hy2 : q.2 < p.2 := by
        rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp only at hx hy
        by_contra hge
        exact hne (by ext <;> omega)
      exact Or.inr ⟨hx.symm, hy2⟩
  · by_cases hlt : p.1 < q.1
    · left; exact Or.inl hlt
    · right; exact Or.inl (by omega)

private def lexSorted : List Pt → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
    match lexLt x y with
    | true => lexSorted (y :: rest)
    | false => false

private theorem lexSorted_tail {x : Pt} {xs : List Pt}
    (h : lexSorted (x :: xs) = true) : lexSorted xs = true := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [lexSorted] at h
    cases hxy : lexLt x y
    · rw [hxy] at h; cases h
    · rw [hxy] at h; exact h

private theorem lexSorted_head_lt {x : Pt} {xs : List Pt}
    (h : lexSorted (x :: xs) = true) : ∀ y ∈ xs, lexLtProp x y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    simp only [lexSorted] at h
    cases hxz : lexLt x z
    · rw [hxz] at h; cases h
    · rw [hxz] at h
      have hxz' : lexLtProp x z := (lexLt_iff x z).mp hxz
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyz
      · exact hxz'
      · exact lexLtProp_trans hxz' (ih h y hyz)

private theorem lexSorted_nodup {xs : List Pt}
    (h : lexSorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (lexSorted_tail h)⟩
    intro hx
    exact lexLtProp_irrefl x (lexSorted_head_lt h x hx)

private theorem lexSorted_order_mem {xs : List Pt} (h : lexSorted xs = true)
    {p q : Pt} (hp : p ∈ xs) (hq : q ∈ xs) (hlt : lexLtProp p q) :
    ∃ pre mid suf, xs = pre ++ p :: mid ++ q :: suf := by
  induction xs with
  | nil => cases hp
  | cons x rest ih =>
    rcases List.mem_cons.mp hp with rfl | hpr
    · rcases List.mem_cons.mp hq with rfl | hqr
      · exact False.elim (lexLtProp_irrefl _ hlt)
      · rcases List.append_of_mem hqr with ⟨mid, suf, hEq⟩
        exact ⟨[], mid, suf, by simp [hEq]⟩
    · rcases List.mem_cons.mp hq with rfl | hqr
      · have hxp : lexLtProp q p := lexSorted_head_lt h p hpr
        exact False.elim (lexLtProp_irrefl _ (lexLtProp_trans hxp hlt))
      · rcases ih (lexSorted_tail h) hpr hqr with ⟨pre, mid, suf, hEq⟩
        exact ⟨x :: pre, mid, suf, by simp [hEq]⟩

private def splitList : List Pt → List Pt × List Pt
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    match splitList rest with
    | (l, r) => (x :: l, y :: r)

private theorem splitList_perm (xs : List Pt) :
    ((splitList xs).1 ++ (splitList xs).2).Perm xs := by
  match xs with
  | [] => exact List.Perm.refl _
  | [x] => exact List.Perm.refl _
  | x :: y :: rest =>
    have ih := splitList_perm rest
    simp only [splitList]
    cases h : splitList rest with
    | mk l r =>
      rw [h] at ih
      simp only [List.cons_append]
      exact (List.Perm.cons x (List.perm_middle.trans (List.Perm.cons y ih)))

private def mergeFuel : Nat → List Pt → List Pt → List Pt
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    match lexLt x y with
    | true => x :: mergeFuel k xs (y :: ys)
    | false => y :: mergeFuel k (x :: xs) ys

private theorem mergeFuel_perm (k : Nat) (xs ys : List Pt) :
    (mergeFuel k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        cases lexLt x y
        · exact (List.Perm.cons y (ih (x :: xs) ys)).trans List.perm_middle.symm
        · exact List.Perm.cons x (ih xs (y :: ys))

private def msortFuel : Nat → List Pt → List Pt
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | k + 1, xs =>
    match splitList xs with
    | (l, r) => mergeFuel 128 (msortFuel k l) (msortFuel k r)

private theorem msortFuel_perm (k : Nat) (xs : List Pt) :
    (msortFuel k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match xs with
    | [] => exact List.Perm.refl _
    | [x] => exact List.Perm.refl _
    | x :: y :: rest =>
      simp only [msortFuel]
      have hs := splitList_perm (x :: y :: rest)
      cases h : splitList (x :: y :: rest) with
      | mk l r =>
        rw [h] at hs
        have hm := mergeFuel_perm 128 (msortFuel k l) (msortFuel k r)
        have ha := List.Perm.append (ih l) (ih r)
        exact hm.trans (ha.trans hs)

private def rot90 (n : Nat) (p : Pt) : Pt :=
  (p.2, n - 1 - p.1)

private def rot180 (n : Nat) (p : Pt) : Pt :=
  (n - 1 - p.1, n - 1 - p.2)

private def rot270 (n : Nat) (p : Pt) : Pt :=
  (n - 1 - p.2, p.1)

private def expandRot4 (n : Nat) : List Pt → List Pt
  | [] => []
  | p :: ps => p :: rot90 n p :: rot180 n p :: rot270 n p :: expandRot4 n ps

private theorem expandRot4_length (n : Nat) (reps : List Pt) :
    (expandRot4 n reps).length = 4 * reps.length := by
  induction reps with
  | nil => rfl
  | cons p ps ih =>
    simp only [expandRot4, List.length_cons]
    omega

private def allBounds (n : Nat) : List Pt → Bool
  | [] => true
  | p :: ps =>
    match Nat.blt p.1 n with
    | true =>
      match Nat.blt p.2 n with
      | true => allBounds n ps
      | false => false
    | false => false

private theorem allBounds_mem {n : Nat} {xs : List Pt}
    (h : allBounds n xs = true) : ∀ p ∈ xs, p.1 < n ∧ p.2 < n := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons x rest ih =>
    simp only [allBounds] at h
    cases h1 : Nat.blt x.1 n
    · rw [h1] at h; cases h
    · rw [h1] at h
      cases h2 : Nat.blt x.2 n
      · rw [h2] at h; cases h
      · rw [h2] at h
        have hx1 : x.1 < n := blt_true h1
        have hx2 : x.2 < n := blt_true h2
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨hx1, hx2⟩
        · exact ih h p hpr

private theorem expandRot4_bounds {n : Nat} {reps : List Pt}
    (h : allBounds n reps = true) : ∀ p ∈ expandRot4 n reps, p.1 < n ∧ p.2 < n := by
  induction reps with
  | nil => intro p hp; cases hp
  | cons r rs ih =>
    have hmem_all := allBounds_mem h
    have hr := hmem_all r (List.mem_cons_self ..)
    have hrs : allBounds n rs = true := by
      simp only [allBounds] at h
      cases h1 : Nat.blt r.1 n <;> rw [h1] at h
      · cases h
      · cases h2 : Nat.blt r.2 n <;> rw [h2] at h
        · cases h
        · exact h
    intro p hp
    simp only [expandRot4, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · exact hr
    · simp only [rot90]; omega
    · simp only [rot180]; omega
    · simp only [rot270]; omega
    · exact ih hrs p hmem

private theorem expandRot4_rot270 {n : Nat} {reps : List Pt}
    (hb : allBounds n reps = true) {p : Pt} (hp : p ∈ expandRot4 n reps) :
    rot270 n p ∈ expandRot4 n reps := by
  induction reps with
  | nil => cases hp
  | cons r rs ih =>
    have hr := allBounds_mem hb r (List.mem_cons_self ..)
    have hrs : allBounds n rs = true := by
      simp only [allBounds] at hb
      cases h1 : Nat.blt r.1 n <;> rw [h1] at hb
      · cases hb
      · cases h2 : Nat.blt r.2 n <;> rw [h2] at hb
        · cases hb
        · exact hb
    simp only [expandRot4, List.mem_cons] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | hmem
    · right; right; right; left; rfl
    · left
      simp only [rot270, rot90]
      ext <;> omega
    · right; left
      simp only [rot270, rot180, rot90]
      ext <;> omega
    · right; right; left
      rfl
    · right; right; right; right
      exact ih hrs hmem

private theorem expandRot4_rot180 {n : Nat} {reps : List Pt}
    (hb : allBounds n reps = true) {p : Pt} (hp : p ∈ expandRot4 n reps) :
    rot180 n p ∈ expandRot4 n reps :=
  expandRot4_rot270 hb (expandRot4_rot270 hb hp)

private inductive SlopeTree where
  | leaf : SlopeTree
  | node : Nat → Nat → SlopeTree → SlopeTree → SlopeTree

private def InTree (dx dy : Nat) : SlopeTree → Prop
  | .leaf => False
  | .node vx vy l r => (dx = vx ∧ dy = vy) ∨ InTree dx dy l ∨ InTree dx dy r

private def TreeOk : SlopeTree → Prop
  | .leaf => True
  | .node vx vy l r =>
    (∀ ux uy, InTree ux uy l → uy * vx < vy * ux) ∧
    (∀ wx wy, InTree wx wy r → vy * wx < wy * vx) ∧
    TreeOk l ∧ TreeOk r

private theorem slope_trans {ux uy vx vy wx wy : Nat}
    (h1 : uy * vx < vy * ux) (h2 : vy * wx < wy * vx) : uy * wx < wy * ux := by
  have hvx : 0 < vx := by
    by_contra h0
    have hv0 : vx = 0 := by omega
    rw [hv0, Nat.mul_zero] at h2
    exact Nat.not_lt_zero _ h2
  have hux : 0 < ux := by
    by_contra h0
    have hu0 : ux = 0 := by omega
    rw [hu0, Nat.mul_zero] at h1
    exact Nat.not_lt_zero _ h1
  have hwy : 0 < wy := by
    by_contra h0
    have hw0 : wy = 0 := by omega
    rw [hw0, Nat.zero_mul] at h2
    exact Nat.not_lt_zero _ h2
  by_cases hwx : wx = 0
  · rw [hwx, Nat.mul_zero]
    exact Nat.mul_pos hwy hux
  · have hwxp : 0 < wx := by omega
    have hmul1 : uy * wx * vx < vy * ux * wx := by
      calc uy * wx * vx = uy * vx * wx := by ring
        _ < vy * ux * wx := Nat.mul_lt_mul_of_pos_right h1 hwxp
    have hmul2 : vy * ux * wx < wy * ux * vx := by
      calc vy * ux * wx = vy * wx * ux := by ring
        _ < wy * vx * ux := Nat.mul_lt_mul_of_pos_right h2 hux
        _ = wy * ux * vx := by ring
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hmul1 hmul2)

private def insertSlope (dx dy : Nat) : SlopeTree → Option SlopeTree
  | .leaf => some (.node dx dy .leaf .leaf)
  | .node vx vy l r =>
    match Nat.blt (Nat.mul dy vx) (Nat.mul vy dx) with
    | true =>
      match insertSlope dx dy l with
      | some l' => some (.node vx vy l' r)
      | none => none
    | false =>
      match Nat.blt (Nat.mul vy dx) (Nat.mul dy vx) with
      | true =>
        match insertSlope dx dy r with
        | some r' => some (.node vx vy l r')
        | none => none
      | false => none

private theorem insertSlope_ok {dx dy : Nat} {t t' : SlopeTree}
    (hok : TreeOk t) (hins : insertSlope dx dy t = some t') :
    TreeOk t' ∧
    (∀ ux uy, InTree ux uy t' ↔ (ux = dx ∧ uy = dy) ∨ InTree ux uy t) ∧
    (∀ ux uy, InTree ux uy t → uy * dx ≠ dy * ux) := by
  induction t generalizing t' with
  | leaf =>
    simp only [insertSlope, Option.some.injEq] at hins
    subst hins
    refine ⟨⟨(by intro _ _ h; cases h), (by intro _ _ h; cases h), trivial, trivial⟩, ?_, ?_⟩
    · intro ux uy; simp [InTree]
    · intro _ _ h; cases h
  | node vx vy l r ihl ihr =>
    rcases hok with ⟨hlv, hrv, hlok, hrok⟩
    simp only [insertSlope] at hins
    cases h1 : Nat.blt (Nat.mul dy vx) (Nat.mul vy dx)
    · rw [h1] at hins
      cases h2 : Nat.blt (Nat.mul vy dx) (Nat.mul dy vx)
      · rw [h2] at hins; cases hins
      · rw [h2] at hins
        have hgt : vy * dx < dy * vx := blt_true h2
        cases hrec : insertSlope dx dy r with
        | none => rw [hrec] at hins; cases hins
        | some r' =>
          rw [hrec] at hins
          simp only [Option.some.injEq] at hins
          subst hins
          rcases ihr hrok hrec with ⟨hr'ok, hr'mem, hr'ne⟩
          refine ⟨⟨hlv, ?_, hlok, hr'ok⟩, ?_, ?_⟩
          · intro wx wy hw
            rcases (hr'mem wx wy).mp hw with ⟨rfl, rfl⟩ | hwr
            · exact hgt
            · exact hrv wx wy hwr
          · intro ux uy
            simp only [InTree, hr'mem]
            tauto
          · intro ux uy hu
            rcases hu with ⟨rfl, rfl⟩ | hul | hur
            · exact Nat.ne_of_lt hgt
            · have htr := slope_trans (hlv ux uy hul) hgt
              exact Nat.ne_of_lt htr
            · exact hr'ne ux uy hur
    · rw [h1] at hins
      have hlt : dy * vx < vy * dx := blt_true h1
      cases hrec : insertSlope dx dy l with
      | none => rw [hrec] at hins; cases hins
      | some l' =>
        rw [hrec] at hins
        simp only [Option.some.injEq] at hins
        subst hins
        rcases ihl hlok hrec with ⟨hl'ok, hl'mem, hl'ne⟩
        refine ⟨⟨?_, hrv, hl'ok, hrok⟩, ?_, ?_⟩
        · intro ux uy hu
          rcases (hl'mem ux uy).mp hu with ⟨rfl, rfl⟩ | hul
          · exact hlt
          · exact hlv ux uy hul
        · intro ux uy
          simp only [InTree, hl'mem]
          tauto
        · intro ux uy hu
          rcases hu with ⟨rfl, rfl⟩ | hul | hur
          · exact Nat.ne_of_gt hlt
          · exact hl'ne ux uy hul
          · have htr := slope_trans hlt (hrv ux uy hur)
            exact Nat.ne_of_gt htr

private def checkUpTail (p : Pt) : List Pt → SlopeTree → Bool
  | [], _ => true
  | q :: qs, t =>
    match Nat.ble p.2 q.2 with
    | true =>
      match insertSlope (Nat.sub q.1 p.1) (Nat.sub q.2 p.2) t with
      | some t' => checkUpTail p qs t'
      | none => false
    | false => checkUpTail p qs t

private theorem checkUpTail_sound {p : Pt} {qs : List Pt} {t : SlopeTree}
    (hok : TreeOk t) (hc : checkUpTail p qs t = true) :
    (∀ q ∈ qs, p.2 ≤ q.2 → ∀ ux uy, InTree ux uy t →
      uy * (q.1 - p.1) ≠ (q.2 - p.2) * ux) ∧
    (∀ pre q mid r suf, qs = pre ++ q :: mid ++ r :: suf →
      p.2 ≤ q.2 → p.2 ≤ r.2 →
      (q.2 - p.2) * (r.1 - p.1) ≠ (r.2 - p.2) * (q.1 - p.1)) := by
  induction qs generalizing t with
  | nil =>
    refine ⟨(by intro _ h; cases h), ?_⟩
    intro pre q mid r suf hEq
    cases pre <;> simp at hEq
  | cons x rest ih =>
    simp only [checkUpTail] at hc
    cases hpx : Nat.ble p.2 x.2
    · rw [hpx] at hc
      have hpx' : ¬ (p.2 ≤ x.2) := ble_false hpx
      rcases ih hok hc with ⟨hrec1, hrec2⟩
      refine ⟨?_, ?_⟩
      · intro q hq hqp ux uy hu
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact False.elim (hpx' hqp)
        · exact hrec1 q hqr hqp ux uy hu
      · intro pre q mid r suf hEq hqp hrp
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, _⟩
          exact False.elim (hpx' hqp)
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          exact hrec2 pre' q mid r suf hEq.2 hqp hrp
    · rw [hpx] at hc
      cases hins : insertSlope (Nat.sub x.1 p.1) (Nat.sub x.2 p.2) t with
      | none => rw [hins] at hc; cases hc
      | some t' =>
        rw [hins] at hc
        rcases insertSlope_ok hok hins with ⟨ht'ok, ht'mem, ht'ne⟩
        rcases ih ht'ok hc with ⟨hrec1, hrec2⟩
        refine ⟨?_, ?_⟩
        · intro q hq hqp ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact ht'ne ux uy hu
          · exact hrec1 q hqr hqp ux uy ((ht'mem ux uy).mpr (Or.inr hu))
        · intro pre q mid r suf hEq hqp hrp
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            have hr_mem : r ∈ rest := by rw [hrest]; simp
            exact hrec1 r hr_mem hrp (x.1 - p.1) (x.2 - p.2)
              ((ht'mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact hrec2 pre' q mid r suf hEq.2 hqp hrp

private def checkUpHalf (n : Nat) : List Pt → Bool
  | [] => true
  | p :: ps =>
    match Nat.blt (Nat.mul 2 p.1) n with
    | true =>
      match checkUpTail p ps .leaf with
      | true => checkUpHalf n ps
      | false => false
    | false => true

private theorem checkUpHalf_sound {n : Nat} {xs : List Pt}
    (hsort : lexSorted xs = true) (hc : checkUpHalf n xs = true) :
    ∀ p q r, p ∈ xs → q ∈ xs → r ∈ xs →
      lexLtProp p q → lexLtProp q r →
      2 * p.1 < n → p.2 ≤ q.2 → p.2 ≤ r.2 →
      (q.2 - p.2) * (r.1 - p.1) ≠ (r.2 - p.2) * (q.1 - p.1) := by
  induction xs with
  | nil => intro _ _ _ hp; cases hp
  | cons x rest ih =>
    intro p q r hp hq hr hpq hqr h2p hpyq hpyr
    simp only [checkUpHalf] at hc
    cases h2x : Nat.blt (Nat.mul 2 x.1) n
    · have h2x' : ¬ (2 * x.1 < n) := blt_false h2x
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact False.elim (h2x' h2p)
      · have hxlt := lexSorted_head_lt hsort p hpr
        rcases hxlt with hxlt | ⟨hxEq, _⟩ <;> omega
    · rw [h2x] at hc
      cases htail : checkUpTail x rest .leaf
      · rw [htail] at hc; cases hc
      · rw [htail] at hc
        rcases List.mem_cons.mp hp with rfl | hpr
        · rcases List.mem_cons.mp hq with rfl | hqr'
          · exact False.elim (lexLtProp_irrefl _ hpq)
          · rcases List.mem_cons.mp hr with rfl | hrr'
            · exact False.elim (lexLtProp_irrefl _ (lexLtProp_trans hpq hqr))
            · rcases lexSorted_order_mem (lexSorted_tail hsort) hqr' hrr' hqr with
                ⟨pre, mid, suf, hEq⟩
              exact (checkUpTail_sound (t := .leaf) trivial htail).2
                pre q mid r suf hEq hpyq hpyr
        · rcases List.mem_cons.mp hq with rfl | hqr'
          · have hxlt := lexSorted_head_lt hsort p hpr
            exact False.elim (lexLtProp_irrefl _ (lexLtProp_trans hxlt hpq))
          · rcases List.mem_cons.mp hr with rfl | hrr'
            · have hxlt := lexSorted_head_lt hsort p hpr
              exact False.elim (lexLtProp_irrefl _
                (lexLtProp_trans hxlt (lexLtProp_trans hpq hqr)))
            · exact ih (lexSorted_tail hsort) hc p q r hpr hqr' hrr' hpq hqr h2p hpyq hpyr

private def checkBothTail (p : Pt) : List Pt → SlopeTree → SlopeTree → Bool
  | [], _, _ => true
  | q :: qs, tUp, tDn =>
    match Nat.ble p.2 q.2 with
    | true =>
      match insertSlope (Nat.sub q.1 p.1) (Nat.sub q.2 p.2) tUp with
      | some tUp' => checkBothTail p qs tUp' tDn
      | none => false
    | false =>
      match insertSlope (Nat.sub q.1 p.1) (Nat.sub p.2 q.2) tDn with
      | some tDn' => checkBothTail p qs tUp tDn'
      | none => false

private theorem checkBothTail_sound {p : Pt} {qs : List Pt} {tUp tDn : SlopeTree}
    (hUp : TreeOk tUp) (hDn : TreeOk tDn) (hc : checkBothTail p qs tUp tDn = true) :
    (∀ q ∈ qs, p.2 ≤ q.2 → ∀ ux uy, InTree ux uy tUp →
      uy * (q.1 - p.1) ≠ (q.2 - p.2) * ux) ∧
    (∀ q ∈ qs, q.2 < p.2 → ∀ ux uy, InTree ux uy tDn →
      uy * (q.1 - p.1) ≠ (p.2 - q.2) * ux) ∧
    (∀ pre q mid r suf, qs = pre ++ q :: mid ++ r :: suf →
      (p.2 ≤ q.2 → p.2 ≤ r.2 →
        (q.2 - p.2) * (r.1 - p.1) ≠ (r.2 - p.2) * (q.1 - p.1)) ∧
      (q.2 < p.2 → r.2 < p.2 →
        (p.2 - q.2) * (r.1 - p.1) ≠ (p.2 - r.2) * (q.1 - p.1))) := by
  induction qs generalizing tUp tDn with
  | nil =>
    refine ⟨(by intro _ h; cases h), (by intro _ h; cases h), ?_⟩
    intro pre q mid r suf hEq
    cases pre <;> simp at hEq
  | cons x rest ih =>
    simp only [checkBothTail] at hc
    cases hpx : Nat.ble p.2 x.2
    · rw [hpx] at hc
      have hpx' : x.2 < p.2 := by
        have : ¬ (p.2 ≤ x.2) := ble_false hpx
        omega
      cases hins : insertSlope (Nat.sub x.1 p.1) (Nat.sub p.2 x.2) tDn with
      | none => rw [hins] at hc; cases hc
      | some tDn' =>
        rw [hins] at hc
        rcases insertSlope_ok hDn hins with ⟨hDn'ok, hDn'mem, hDn'ne⟩
        rcases ih hUp hDn'ok hc with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hq hqp ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · omega
          · exact h1 q hqr hqp ux uy hu
        · intro q hq hqp ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hDn'ne ux uy hu
          · exact h2 q hqr hqp ux uy ((hDn'mem ux uy).mpr (Or.inr hu))
        · intro pre q mid r suf hEq
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            have hr_mem : r ∈ rest := by rw [hrest]; simp
            constructor
            · intro hle _; omega
            · intro _ hrp
              exact h2 r hr_mem hrp (x.1 - p.1) (p.2 - x.2)
                ((hDn'mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact h3 pre' q mid r suf hEq.2
    · rw [hpx] at hc
      have hpx' : p.2 ≤ x.2 := ble_true hpx
      cases hins : insertSlope (Nat.sub x.1 p.1) (Nat.sub x.2 p.2) tUp with
      | none => rw [hins] at hc; cases hc
      | some tUp' =>
        rw [hins] at hc
        rcases insertSlope_ok hUp hins with ⟨hUp'ok, hUp'mem, hUp'ne⟩
        rcases ih hUp'ok hDn hc with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hq hqp ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hUp'ne ux uy hu
          · exact h1 q hqr hqp ux uy ((hUp'mem ux uy).mpr (Or.inr hu))
        · intro q hq hqp ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · omega
          · exact h2 q hqr hqp ux uy hu
        · intro pre q mid r suf hEq
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            have hr_mem : r ∈ rest := by rw [hrest]; simp
            constructor
            · intro _ hrp
              exact h1 r hr_mem hrp (x.1 - p.1) (x.2 - p.2)
                ((hUp'mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
            · intro hlt _; omega
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact h3 pre' q mid r suf hEq.2

private def checkBothAll : List Pt → Bool
  | [] => true
  | p :: ps =>
    match checkBothTail p ps .leaf .leaf with
    | true => checkBothAll ps
    | false => false

private theorem checkBothAll_sound {xs : List Pt}
    (hsort : lexSorted xs = true) (hc : checkBothAll xs = true) :
    ∀ p q r, p ∈ xs → q ∈ xs → r ∈ xs →
      lexLtProp p q → lexLtProp q r →
      (p.2 ≤ q.2 → p.2 ≤ r.2 →
        (q.2 - p.2) * (r.1 - p.1) ≠ (r.2 - p.2) * (q.1 - p.1)) ∧
      (q.2 < p.2 → r.2 < p.2 →
        (p.2 - q.2) * (r.1 - p.1) ≠ (p.2 - r.2) * (q.1 - p.1)) := by
  induction xs with
  | nil => intro _ _ _ hp; cases hp
  | cons x rest ih =>
    simp only [checkBothAll] at hc
    cases htail : checkBothTail x rest .leaf .leaf
    · rw [htail] at hc; cases hc
    · rw [htail] at hc
      intro p q r hp hq hr hpq hqr
      rcases List.mem_cons.mp hp with rfl | hpr
      · rcases List.mem_cons.mp hq with rfl | hqr'
        · exact False.elim (lexLtProp_irrefl _ hpq)
        · rcases List.mem_cons.mp hr with rfl | hrr'
          · exact False.elim (lexLtProp_irrefl _ (lexLtProp_trans hpq hqr))
          · rcases lexSorted_order_mem (lexSorted_tail hsort) hqr' hrr' hqr with
              ⟨pre, mid, suf, hEq⟩
            exact (checkBothTail_sound (tUp := .leaf) (tDn := .leaf) trivial trivial htail).2.2
              pre q mid r suf hEq
      · rcases List.mem_cons.mp hq with rfl | hqr'
        · exact False.elim (lexLtProp_irrefl _
            (lexLtProp_trans (lexSorted_head_lt hsort p hpr) hpq))
        · rcases List.mem_cons.mp hr with rfl | hrr'
          · exact False.elim (lexLtProp_irrefl _
              (lexLtProp_trans (lexSorted_head_lt hsort p hpr) (lexLtProp_trans hpq hqr)))
          · exact ih (lexSorted_tail hsort) hc p q r hpr hqr' hrr' hpq hqr

private def dirSign (p q : Pt) : Bool :=
  match Nat.blt p.1 q.1 with
  | true => Nat.ble p.2 q.2
  | false =>
    match Nat.blt q.1 p.1 with
    | true => Nat.ble q.2 p.2
    | false => true

private def dirVec (p q : Pt) : Nat × Nat :=
  match Nat.blt p.1 q.1 with
  | true =>
    (q.1 - p.1,
      match Nat.ble p.2 q.2 with
      | true => q.2 - p.2
      | false => p.2 - q.2)
  | false =>
    match Nat.blt q.1 p.1 with
    | true =>
      (p.1 - q.1,
        match Nat.ble q.2 p.2 with
        | true => p.2 - q.2
        | false => q.2 - p.2)
    | false => (0, 1)

private def checkAnchorAux (p : Pt) : List Pt → SlopeTree → SlopeTree → Bool
  | [], _, _ => true
  | q :: qs, tUp, tDn =>
    match dirSign p q with
    | true =>
      match insertSlope (dirVec p q).1 (dirVec p q).2 tUp with
      | some tUp' => checkAnchorAux p qs tUp' tDn
      | none => false
    | false =>
      match insertSlope (dirVec p q).1 (dirVec p q).2 tDn with
      | some tDn' => checkAnchorAux p qs tUp tDn'
      | none => false

private theorem checkAnchorAux_sound {p : Pt} {qs : List Pt} {tUp tDn : SlopeTree}
    (hUp : TreeOk tUp) (hDn : TreeOk tDn) (hc : checkAnchorAux p qs tUp tDn = true) :
    (∀ q ∈ qs, dirSign p q = true → ∀ ux uy, InTree ux uy tUp →
      uy * (dirVec p q).1 ≠ (dirVec p q).2 * ux) ∧
    (∀ q ∈ qs, dirSign p q = false → ∀ ux uy, InTree ux uy tDn →
      uy * (dirVec p q).1 ≠ (dirVec p q).2 * ux) ∧
    (∀ pre q mid r suf, qs = pre ++ q :: mid ++ r :: suf →
      dirSign p q = dirSign p r →
      (dirVec p q).2 * (dirVec p r).1 ≠ (dirVec p r).2 * (dirVec p q).1) := by
  induction qs generalizing tUp tDn with
  | nil =>
    refine ⟨(by intro _ h; cases h), (by intro _ h; cases h), ?_⟩
    intro pre q mid r suf hEq
    cases pre <;> simp at hEq
  | cons x rest ih =>
    simp only [checkAnchorAux] at hc
    cases hs : dirSign p x with
    | true =>
      rw [hs] at hc
      cases hins : insertSlope (dirVec p x).1 (dirVec p x).2 tUp with
      | none => rw [hins] at hc; cases hc
      | some tUp' =>
        rw [hins] at hc
        rcases insertSlope_ok hUp hins with ⟨hUp'ok, hUp'mem, hUp'ne⟩
        rcases ih hUp'ok hDn hc with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hq hqs ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hUp'ne ux uy hu
          · exact h1 q hqr hqs ux uy ((hUp'mem ux uy).mpr (Or.inr hu))
        · intro q hq hqs ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · rw [hs] at hqs; cases hqs
          · exact h2 q hqr hqs ux uy hu
        · intro pre q mid r suf hEq hsame
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            have hr_mem : r ∈ rest := by rw [hrest]; simp
            have hrs : dirSign p r = true := by rw [← hsame, hs]
            exact h1 r hr_mem hrs (dirVec p x).1 (dirVec p x).2
              ((hUp'mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact h3 pre' q mid r suf hEq.2 hsame
    | false =>
      rw [hs] at hc
      cases hins : insertSlope (dirVec p x).1 (dirVec p x).2 tDn with
      | none => rw [hins] at hc; cases hc
      | some tDn' =>
        rw [hins] at hc
        rcases insertSlope_ok hDn hins with ⟨hDn'ok, hDn'mem, hDn'ne⟩
        rcases ih hUp hDn'ok hc with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hq hqs ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · rw [hs] at hqs; cases hqs
          · exact h1 q hqr hqs ux uy hu
        · intro q hq hqs ux uy hu
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hDn'ne ux uy hu
          · exact h2 q hqr hqs ux uy ((hDn'mem ux uy).mpr (Or.inr hu))
        · intro pre q mid r suf hEq hsame
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
            rcases hEq with ⟨rfl, hrest⟩
            have hr_mem : r ∈ rest := by rw [hrest]; simp
            have hrs : dirSign p r = false := by rw [← hsame, hs]
            exact h2 r hr_mem hrs (dirVec p x).1 (dirVec p x).2
              ((hDn'mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
          | cons a pre' =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact h3 pre' q mid r suf hEq.2 hsame

private def CollinearPt (p q r : Pt) : Prop :=
  ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (p.2 : Int)) =
    ((q.2 : Int) - (p.2 : Int)) * ((r.1 : Int) - (p.1 : Int))

private theorem collinearPt_symm12 {p q r : Pt} (h : CollinearPt p q r) :
    CollinearPt q p r := by
  unfold CollinearPt at h ⊢; linarith

private theorem collinearPt_symm23 {p q r : Pt} (h : CollinearPt p q r) :
    CollinearPt p r q := by
  unfold CollinearPt at h ⊢; linarith

private theorem collinearPt_symm13 {p q r : Pt} (h : CollinearPt p q r) :
    CollinearPt r q p :=
  collinearPt_symm12 (collinearPt_symm23 (collinearPt_symm12 h))

private theorem collinearPt_rot270 {n : Nat} {p q r : Pt}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : CollinearPt p q r) :
    CollinearPt (rot270 n p) (rot270 n q) (rot270 n r) := by
  unfold CollinearPt at h ⊢
  simp only [rot270]
  have h1 : ((n - 1 - q.2 : Nat) : Int) = (n : Int) - 1 - (q.2 : Int) := by omega
  have h2 : ((n - 1 - p.2 : Nat) : Int) = (n : Int) - 1 - (p.2 : Int) := by omega
  have h3 : ((n - 1 - r.2 : Nat) : Int) = (n : Int) - 1 - (r.2 : Int) := by omega
  rw [h1, h2, h3]
  linarith

private theorem collinearPt_rot180 {n : Nat} {p q r : Pt}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : CollinearPt p q r) :
    CollinearPt (rot180 n p) (rot180 n q) (rot180 n r) := by
  have h1 := collinearPt_rot270 hp hq hr h
  have hp1 : (rot270 n p).1 < n ∧ (rot270 n p).2 < n := by simp [rot270]; omega
  have hq1 : (rot270 n q).1 < n ∧ (rot270 n q).2 < n := by simp [rot270]; omega
  have hr1 : (rot270 n r).1 < n ∧ (rot270 n r).2 < n := by simp [rot270]; omega
  exact collinearPt_rot270 hp1 hq1 hr1 h1

private theorem collinearPt_ordered_cases {p q r : Pt}
    (hpq : lexLtProp p q) (hqr : lexLtProp q r) (hc : CollinearPt p q r) :
    (p.2 ≤ q.2 ∧ q.2 ≤ r.2 ∧
      (q.2 - p.2) * (r.1 - p.1) = (r.2 - p.2) * (q.1 - p.1)) ∨
    (p.1 < q.1 ∧ q.1 < r.1 ∧ r.2 < q.2 ∧ q.2 < p.2 ∧
      (p.2 - q.2) * (r.1 - p.1) = (p.2 - r.2) * (q.1 - p.1)) := by
  unfold CollinearPt at hc
  have hpx : p.1 ≤ q.1 := by rcases hpq with h | ⟨h, _⟩ <;> omega
  have hqx : q.1 ≤ r.1 := by rcases hqr with h | ⟨h, _⟩ <;> omega
  by_cases hpy : p.2 ≤ q.2
  · left
    have hqyr : q.2 ≤ r.2 := by
      by_cases h1 : p.1 = q.1
      · have hpylt : p.2 < q.2 := by rcases hpq with h | ⟨_, h⟩ <;> omega
        have hqx2 : q.1 = r.1 := by
          have h0 : ((q.1 : Int) - (p.1 : Int)) = 0 := by omega
          rw [h0, zero_mul] at hc
          have hpos : (0 : Int) < (q.2 : Int) - (p.2 : Int) := by omega
          have hrp : (r.1 : Int) - (p.1 : Int) = 0 := by nlinarith
          omega
        rcases hqr with h | ⟨_, h⟩ <;> omega
      · have hdiff : ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (q.2 : Int)) =
            ((q.2 : Int) - (p.2 : Int)) * ((r.1 : Int) - (q.1 : Int)) := by linarith
        have hpos : (0 : Int) < (q.1 : Int) - (p.1 : Int) := by omega
        have hnn1 : (0 : Int) ≤ (q.2 : Int) - (p.2 : Int) := by omega
        have hnn2 : (0 : Int) ≤ (r.1 : Int) - (q.1 : Int) := by omega
        have hmul : (0 : Int) ≤ ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (q.2 : Int)) := by
          nlinarith
        have hge : (0 : Int) ≤ (r.2 : Int) - (q.2 : Int) := by nlinarith
        omega
    refine ⟨hpy, hqyr, ?_⟩
    zify [hpx, hpy, show p.1 ≤ r.1 by omega, show p.2 ≤ r.2 by omega]
    linarith
  · right
    have hpxlt : p.1 < q.1 := by rcases hpq with h | ⟨_, h⟩ <;> omega
    have hqylt : q.2 < p.2 := by omega
    have hdiff : ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (q.2 : Int)) =
        ((q.2 : Int) - (p.2 : Int)) * ((r.1 : Int) - (q.1 : Int)) := by linarith
    have hpos : (0 : Int) < (q.1 : Int) - (p.1 : Int) := by omega
    have hneg : (q.2 : Int) - (p.2 : Int) < 0 := by omega
    have hnn : (0 : Int) ≤ (r.1 : Int) - (q.1 : Int) := by omega
    have hle : (r.2 : Int) - (q.2 : Int) ≤ 0 := by nlinarith
    have hqxlt : q.1 < r.1 := by
      rcases hqr with h | ⟨_, h⟩
      · exact h
      · omega
    have hrylt : r.2 < q.2 := by
      have hpos2 : (0 : Int) < (r.1 : Int) - (q.1 : Int) := by omega
      have hneg2 : ((q.1 : Int) - (p.1 : Int)) * ((r.2 : Int) - (q.2 : Int)) < 0 := by nlinarith
      have : (r.2 : Int) - (q.2 : Int) < 0 := by nlinarith
      omega
    refine ⟨hpxlt, hqxlt, hrylt, hqylt, ?_⟩
    zify [show p.1 ≤ q.1 by omega, show p.1 ≤ r.1 by omega,
          show q.2 ≤ p.2 by omega, show r.2 ≤ p.2 by omega]
    linarith

private theorem dirVec_collinear {p q r : Pt}
    (hpq : p ≠ q) (hpr : p ≠ r) (hc : CollinearPt p q r) :
    dirSign p q = dirSign p r ∧
    (dirVec p q).2 * (dirVec p r).1 = (dirVec p r).2 * (dirVec p q).1 := by
  unfold CollinearPt at hc
  have hkey : ∀ a : Pt, p ≠ a →
      ∃ s : Int, s ≠ 0 ∧
        (if dirSign p a = true then
          ((a.1 : Int) - (p.1 : Int) = s * ((dirVec p a).1 : Int) ∧
           (a.2 : Int) - (p.2 : Int) = s * ((dirVec p a).2 : Int))
        else
          ((a.1 : Int) - (p.1 : Int) = s * ((dirVec p a).1 : Int) ∧
           (a.2 : Int) - (p.2 : Int) = -s * ((dirVec p a).2 : Int) ∧
           0 < (dirVec p a).1 ∧ 0 < (dirVec p a).2)) := by
    intro a hpa
    unfold dirSign dirVec
    cases h1 : Nat.blt p.1 a.1
    · have h1' : ¬ (p.1 < a.1) := blt_false h1
      cases h1b : Nat.blt a.1 p.1
      · have h1b' : ¬ (a.1 < p.1) := blt_false h1b
        have hxeq : a.1 = p.1 := by omega
        have hyne : a.2 ≠ p.2 := by
          intro hyeq
          apply hpa
          rcases p with ⟨px, py⟩
          rcases a with ⟨ax, ay⟩
          simp only at hxeq hyeq
          subst hxeq; subst hyeq; rfl
        refine ⟨(a.2 : Int) - (p.2 : Int), by omega, ?_⟩
        simp only [↓reduceIte]
        constructor <;> omega
      · have h1b' : a.1 < p.1 := blt_true h1b
        cases h2 : Nat.ble a.2 p.2
        · have h2' : ¬ (a.2 ≤ p.2) := ble_false h2
          refine ⟨-1, by omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, by omega⟩
        · have h2' : a.2 ≤ p.2 := ble_true h2
          refine ⟨-1, by omega, ?_⟩
          simp only [↓reduceIte]
          constructor <;> omega
    · have h1' : p.1 < a.1 := blt_true h1
      cases h2 : Nat.ble p.2 a.2
      · have h2' : ¬ (p.2 ≤ a.2) := ble_false h2
        refine ⟨1, by omega, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, by omega, by omega, by omega⟩
      · have h2' : p.2 ≤ a.2 := ble_true h2
        refine ⟨1, by omega, ?_⟩
        simp only [↓reduceIte]
        constructor <;> omega
  rcases hkey q hpq with ⟨sq, hsq, hqspec⟩
  rcases hkey r hpr with ⟨sr, hsr, hrspec⟩
  have hqnn : (dirVec p q).1 > 0 ∨ (dirVec p q).2 > 0 := by
    unfold dirVec
    cases h1 : Nat.blt p.1 q.1 <;> dsimp only
    · cases h2 : Nat.blt q.1 p.1 <;> dsimp only
      · right; omega
      · left
        have : q.1 < p.1 := blt_true h2
        omega
    · left
      have : p.1 < q.1 := blt_true h1
      omega
  have hrnn : (dirVec p r).1 > 0 ∨ (dirVec p r).2 > 0 := by
    unfold dirVec
    cases h1 : Nat.blt p.1 r.1 <;> dsimp only
    · cases h2 : Nat.blt r.1 p.1 <;> dsimp only
      · right; omega
      · left
        have : r.1 < p.1 := blt_true h2
        omega
    · left
      have : p.1 < r.1 := blt_true h1
      omega
  cases hsqb : dirSign p q <;> cases hsrb : dirSign p r
  · rw [hsqb] at hqspec; rw [hsrb] at hrspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hqspec hrspec
    refine ⟨rfl, ?_⟩
    have hmul : (sq * sr) * (((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) -
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int)) = 0 := by
      have h1 := hqspec.1; have h2 := hqspec.2.1
      have h3 := hrspec.1; have h4 := hrspec.2.1
      nlinarith
    have hne : sq * sr ≠ 0 := mul_ne_zero hsq hsr
    have hsub : ((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) -
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int) = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact False.elim (hne h)
      · exact h
    zify; linarith
  · rw [hsqb] at hqspec; rw [hsrb] at hrspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hqspec hrspec
    exfalso
    have hmul : (sq * sr) * (((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) +
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int)) = 0 := by
      have h1 := hqspec.1; have h2 := hqspec.2.1
      have h3 := hrspec.1; have h4 := hrspec.2
      nlinarith
    have hne : sq * sr ≠ 0 := mul_ne_zero hsq hsr
    have hsum : ((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) +
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int) = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact False.elim (hne h)
      · exact h
    have hq1 := hqspec.2.2.1
    have hq2 := hqspec.2.2.2
    rcases hrnn with hr1 | hr2 <;> nlinarith
  · rw [hsqb] at hqspec; rw [hsrb] at hrspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hqspec hrspec
    exfalso
    have hmul : (sq * sr) * (((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) +
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int)) = 0 := by
      have h1 := hqspec.1; have h2 := hqspec.2
      have h3 := hrspec.1; have h4 := hrspec.2.1
      nlinarith
    have hne : sq * sr ≠ 0 := mul_ne_zero hsq hsr
    have hsum : ((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) +
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int) = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact False.elim (hne h)
      · exact h
    have hr1 := hrspec.2.2.1
    have hr2 := hrspec.2.2.2
    rcases hqnn with hq1 | hq2 <;> nlinarith
  · rw [hsqb] at hqspec; rw [hsrb] at hrspec
    simp only [↓reduceIte] at hqspec hrspec
    refine ⟨rfl, ?_⟩
    have hmul : (sq * sr) * (((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) -
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int)) = 0 := by
      have h1 := hqspec.1; have h2 := hqspec.2
      have h3 := hrspec.1; have h4 := hrspec.2
      nlinarith
    have hne : sq * sr ≠ 0 := mul_ne_zero hsq hsr
    have hsub : ((dirVec p q).1 : Int) * ((dirVec p r).2 : Int) -
        ((dirVec p q).2 : Int) * ((dirVec p r).1 : Int) = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact False.elim (hne h)
      · exact h
    zify; linarith

private theorem sort_three_distinct {a b c : Pt}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hc : CollinearPt a b c) :
    ∃ p q r, (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧
      (r = a ∨ r = b ∨ r = c) ∧ lexLtProp p q ∧ lexLtProp q r ∧ CollinearPt p q r := by
  rcases lexLtProp_total hab with h1 | h1
  · rcases lexLtProp_total hbc with h2 | h2
    · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h1, h2, hc⟩
    · rcases lexLtProp_total hac with h3 | h3
      · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
          h3, h2, collinearPt_symm23 hc⟩
      · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl),
          h3, h1, collinearPt_symm23 (collinearPt_symm13 hc)⟩
  · rcases lexLtProp_total hac with h2 | h2
    · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl),
        h1, h2, collinearPt_symm12 hc⟩
    · rcases lexLtProp_total hbc with h3 | h3
      · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
          h3, h2, collinearPt_symm23 (collinearPt_symm12 hc)⟩
      · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl,
          h3, h1, collinearPt_symm13 hc⟩

private theorem noThreePt_of_rot4 {n : Nat} {reps : List Pt}
    (hb : allBounds n reps = true)
    (hsort : lexSorted (msortFuel 8 (expandRot4 n reps)) = true)
    (hup : checkUpHalf n (msortFuel 8 (expandRot4 n reps)) = true) :
    ∀ a b c, a ∈ msortFuel 8 (expandRot4 n reps) →
      b ∈ msortFuel 8 (expandRot4 n reps) →
      c ∈ msortFuel 8 (expandRot4 n reps) →
      a ≠ b → b ≠ c → a ≠ c → ¬ CollinearPt a b c := by
  set xs := msortFuel 8 (expandRot4 n reps) with hxs_def
  have hperm : xs.Perm (expandRot4 n reps) := msortFuel_perm 8 (expandRot4 n reps)
  have hmem_iff : ∀ u, u ∈ xs ↔ u ∈ expandRot4 n reps := fun u => hperm.mem_iff
  have hbnd : ∀ u ∈ xs, u.1 < n ∧ u.2 < n := fun u hu =>
    expandRot4_bounds hb u ((hmem_iff u).mp hu)
  have hrot270 : ∀ u ∈ xs, rot270 n u ∈ xs := fun u hu =>
    (hmem_iff _).mpr (expandRot4_rot270 hb ((hmem_iff u).mp hu))
  have hrot180 : ∀ u ∈ xs, rot180 n u ∈ xs := fun u hu =>
    (hmem_iff _).mpr (expandRot4_rot180 hb ((hmem_iff u).mp hu))
  have hup_case : ∀ p q r, p ∈ xs → q ∈ xs → r ∈ xs →
      lexLtProp p q → lexLtProp q r → p.2 ≤ q.2 → q.2 ≤ r.2 →
      ¬ CollinearPt p q r := by
    intro p q r hp hq hr hpq hqr hpyq hqyr hc
    by_cases hhalf : 2 * p.1 < n
    · rcases collinearPt_ordered_cases hpq hqr hc with ⟨_, _, heq⟩ | hbad
      · exact checkUpHalf_sound hsort hup p q r hp hq hr hpq hqr hhalf hpyq (le_trans hpyq hqyr) heq
      · omega
    · set p' := rot180 n r
      set q' := rot180 n q
      set r' := rot180 n p
      have hbp := hbnd p hp
      have hbq := hbnd q hq
      have hbr := hbnd r hr
      have hp' : p' ∈ xs := hrot180 r hr
      have hq' : q' ∈ xs := hrot180 q hq
      have hr' : r' ∈ xs := hrot180 p hp
      have hpq' : lexLtProp p' q' := by
        simp only [p', q', rot180, lexLtProp]
        rcases hqr with h | ⟨h1, h2⟩
        · left; omega
        · right; omega
      have hqr' : lexLtProp q' r' := by
        simp only [q', r', rot180, lexLtProp]
        rcases hpq with h | ⟨h1, h2⟩
        · left; omega
        · right; omega
      have h2p' : 2 * p'.1 < n := by
        have hpr1 : p.1 ≤ r.1 := by
          rcases lexLtProp_trans hpq hqr with h | ⟨h, _⟩ <;> omega
        simp only [p', rot180]
        omega
      have hpyq' : p'.2 ≤ q'.2 := by simp only [p', q', rot180]; omega
      have hpyr' : p'.2 ≤ r'.2 := by simp only [p', r', rot180]; omega
      have hc' : CollinearPt p' q' r' :=
        collinearPt_symm13 (collinearPt_rot180 hbp hbq hbr hc)
      rcases collinearPt_ordered_cases hpq' hqr' hc' with ⟨_, _, heq⟩ | hbad
      · exact checkUpHalf_sound hsort hup p' q' r' hp' hq' hr' hpq' hqr' h2p' hpyq' hpyr' heq
      · omega
  intro a b c ha hb' hc' hab hbc hac hcol
  rcases sort_three_distinct hab hbc hac hcol with ⟨p, q, r, hp, hq, hr, hpq, hqr, hcpqr⟩
  have hpx : p ∈ xs := by rcases hp with rfl | rfl | rfl <;> assumption
  have hqx : q ∈ xs := by rcases hq with rfl | rfl | rfl <;> assumption
  have hrx : r ∈ xs := by rcases hr with rfl | rfl | rfl <;> assumption
  rcases collinearPt_ordered_cases hpq hqr hcpqr with ⟨hpyq, hqyr, _⟩ |
      ⟨hpxlt, hqxlt, hrylt, hqylt, _⟩
  · exact hup_case p q r hpx hqx hrx hpq hqr hpyq hqyr hcpqr
  · set p' := rot270 n p
    set q' := rot270 n q
    set r' := rot270 n r
    have hbp := hbnd p hpx
    have hbq := hbnd q hqx
    have hbr := hbnd r hrx
    have hpq' : lexLtProp p' q' := by
      simp only [p', q', rot270, lexLtProp]; left; omega
    have hqr' : lexLtProp q' r' := by
      simp only [q', r', rot270, lexLtProp]; left; omega
    have hpyq' : p'.2 ≤ q'.2 := by simp only [p', q', rot270]; omega
    have hqyr' : q'.2 ≤ r'.2 := by simp only [q', r', rot270]; omega
    exact hup_case p' q' r' (hrot270 p hpx) (hrot270 q hqx) (hrot270 r hrx)
      hpq' hqr' hpyq' hqyr' (collinearPt_rot270 hbp hbq hbr hcpqr)

private theorem twoN_of_list {n : Nat} (xs : List Pt)
    (hlen : xs.length = 2 * n)
    (hnodup : xs.Nodup)
    (hbnd : ∀ p ∈ xs, p.1 < n ∧ p.2 < n)
    (hno3 : ∀ a b c, a ∈ xs → b ∈ xs → c ∈ xs →
      a ≠ b → b ≠ c → a ≠ c → ¬ CollinearPt a b c) :
    TwoN n := by
  let f : {p : Pt // p ∈ xs} → Fin n × Fin n := fun p =>
    (⟨p.1.1, (hbnd p.1 p.2).1⟩, ⟨p.1.2, (hbnd p.1 p.2).2⟩)
  let L : List (Fin n × Fin n) := xs.attach.map f
  have hfinj : Function.Injective f := by
    intro ⟨⟨x1, y1⟩, h1⟩ ⟨⟨x2, y2⟩, h2⟩ heq
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  have hLnodup : L.Nodup := (List.nodup_attach.mpr hnodup).map hfinj
  refine ⟨L.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hLnodup, List.length_map, List.length_attach, hlen]
  · intro p hp q hq r hr hpq hqr hpr hcol
    rw [List.mem_toFinset] at hp hq hr
    rcases List.mem_map.mp hp with ⟨⟨pa, hpa⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨qa, hqa⟩, _, rfl⟩
    rcases List.mem_map.mp hr with ⟨⟨ra, hra⟩, _, rfl⟩
    have hpq' : pa ≠ qa := fun h => hpq (by simp [f, h])
    have hqr' : qa ≠ ra := fun h => hqr (by simp [f, h])
    have hpr' : pa ≠ ra := fun h => hpr (by simp [f, h])
    exact hno3 pa qa ra hpa hqa hra hpq' hqr' hpr' hcol

private def checkRot4Grid (n : Nat) (reps : List Pt) : Bool :=
  match Nat.beq (Nat.mul 4 reps.length) (Nat.mul 2 n) with
  | false => false
  | true =>
    match allBounds n reps with
    | false => false
    | true =>
      let xs := msortFuel 8 (expandRot4 n reps)
      match lexSorted xs with
      | false => false
      | true => checkUpHalf n xs

private theorem twoN_of_rot4 {n : Nat} (reps : List Pt)
    (hchk : checkRot4Grid n reps = true) : TwoN n := by
  unfold checkRot4Grid at hchk
  dsimp only at hchk
  cases hlen : Nat.beq (Nat.mul 4 reps.length) (Nat.mul 2 n) <;>
    (rw [hlen] at hchk; dsimp only at hchk)
  · cases hchk
  · cases hb : allBounds n reps <;> (rw [hb] at hchk; dsimp only at hchk)
    · cases hchk
    · cases hsort : lexSorted (msortFuel 8 (expandRot4 n reps)) <;>
        (rw [hsort] at hchk; dsimp only at hchk)
      · cases hchk
      · have hlen' : 4 * reps.length = 2 * n := beq_true hlen
        set xs := msortFuel 8 (expandRot4 n reps)
        have hperm : xs.Perm (expandRot4 n reps) := msortFuel_perm 8 (expandRot4 n reps)
        exact twoN_of_list xs
          (by rw [hperm.length_eq, expandRot4_length, hlen'])
          (lexSorted_nodup hsort)
          (fun p hp => expandRot4_bounds hb p (hperm.mem_iff.mp hp))
          (noThreePt_of_rot4 hb hsort hchk)

private def notMemPt (p : Pt) : List Pt → Bool
  | [] => true
  | x :: xs =>
    match Nat.beq p.1 x.1 with
    | true =>
      match Nat.beq p.2 x.2 with
      | true => false
      | false => notMemPt p xs
    | false => notMemPt p xs

private theorem notMemPt_iff {p : Pt} {xs : List Pt} :
    notMemPt p xs = true ↔ p ∉ xs := by
  induction xs with
  | nil => simp [notMemPt]
  | cons x rest ih =>
    simp only [notMemPt, List.mem_cons, not_or]
    cases h1 : Nat.beq p.1 x.1
    · have h1' : p.1 ≠ x.1 := beq_false h1
      have hne : p ≠ x := fun h => h1' (congrArg Prod.fst h)
      simp [ih, hne]
    · have h1' : p.1 = x.1 := beq_true h1
      cases h2 : Nat.beq p.2 x.2
      · have h2' : p.2 ≠ x.2 := beq_false h2
        have hne : p ≠ x := fun h => h2' (congrArg Prod.snd h)
        simp [ih, hne]
      · have h2' : p.2 = x.2 := beq_true h2
        have heq : p = x := Prod.ext h1' h2'
        simp [heq]

private theorem list_order_two {xs : List Pt} {q r : Pt}
    (hq : q ∈ xs) (hr : r ∈ xs) (hqr : q ≠ r) :
    (∃ pre mid suf, xs = pre ++ q :: mid ++ r :: suf) ∨
    (∃ pre mid suf, xs = pre ++ r :: mid ++ q :: suf) := by
  induction xs with
  | nil => cases hq
  | cons x rest ih =>
    rcases List.mem_cons.mp hq with rfl | hqr'
    · rcases List.mem_cons.mp hr with rfl | hrr'
      · exact False.elim (hqr rfl)
      · rcases List.append_of_mem hrr' with ⟨mid, suf, hEq⟩
        left; exact ⟨[], mid, suf, by simp [hEq]⟩
    · rcases List.mem_cons.mp hr with rfl | hrr'
      · rcases List.append_of_mem hqr' with ⟨mid, suf, hEq⟩
        right; exact ⟨[], mid, suf, by simp [hEq]⟩
      · rcases ih hqr' hrr' with ⟨pre, mid, suf, hEq⟩ | ⟨pre, mid, suf, hEq⟩
        · left; exact ⟨x :: pre, mid, suf, by simp [hEq]⟩
        · right; exact ⟨x :: pre, mid, suf, by simp [hEq]⟩

private def ptNeq (p q : Pt) : Bool :=
  match Nat.beq p.1 q.1 with
  | true =>
    match Nat.beq p.2 q.2 with
    | true => false
    | false => true
  | false => true

private theorem ptNeq_iff {p q : Pt} : ptNeq p q = true ↔ p ≠ q := by
  unfold ptNeq
  cases h1 : Nat.beq p.1 q.1
  · have h1' : p.1 ≠ q.1 := beq_false h1
    have hne : p ≠ q := fun h => h1' (congrArg Prod.fst h)
    exact ⟨fun _ => hne, fun _ => rfl⟩
  · have h1' : p.1 = q.1 := beq_true h1
    cases h2 : Nat.beq p.2 q.2
    · have h2' : p.2 ≠ q.2 := beq_false h2
      have hne : p ≠ q := fun h => h2' (congrArg Prod.snd h)
      exact ⟨fun _ => hne, fun _ => rfl⟩
    · have h2' : p.2 = q.2 := beq_true h2
      have heq : p = q := Prod.ext h1' h2'
      exact ⟨(fun h => by cases h), fun h => False.elim (h heq)⟩

private def checkRct4Grid (n : Nat) (reps : List Pt) (d1 : Pt) : Bool :=
  match Nat.beq (Nat.add (Nat.mul 4 reps.length) 2) (Nat.mul 2 n) with
  | false => false
  | true =>
    match allBounds n reps with
    | false => false
    | true =>
      match Nat.blt d1.1 n with
      | false => false
      | true =>
        match Nat.blt d1.2 n with
        | false => false
        | true =>
          let d2 := rot180 n d1
          match ptNeq d1 d2 with
          | false => false
          | true =>
            let r4 := msortFuel 8 (expandRot4 n reps)
            match notMemPt d1 r4 with
            | false => false
            | true =>
              match lexSorted r4 with
              | false => false
              | true =>
                match checkUpHalf n r4 with
                | false => false
                | true => checkAnchorAux d1 (d2 :: r4) .leaf .leaf

private theorem twoN_of_rct4 {n : Nat} (reps : List Pt) (d1 : Pt)
    (hchk : checkRct4Grid n reps d1 = true) : TwoN n := by
  unfold checkRct4Grid at hchk
  dsimp only at hchk
  cases hlen : Nat.beq (Nat.add (Nat.mul 4 reps.length) 2) (Nat.mul 2 n) <;>
    (rw [hlen] at hchk; dsimp only at hchk)
  · cases hchk
  cases hb : allBounds n reps <;> (rw [hb] at hchk; dsimp only at hchk)
  · cases hchk
  cases hd1x : Nat.blt d1.1 n <;> (rw [hd1x] at hchk; dsimp only at hchk)
  · cases hchk
  cases hd1y : Nat.blt d1.2 n <;> (rw [hd1y] at hchk; dsimp only at hchk)
  · cases hchk
  cases hdneq_b : ptNeq d1 (rot180 n d1) <;> (rw [hdneq_b] at hchk; dsimp only at hchk)
  · cases hchk
  cases hnotmem : notMemPt d1 (msortFuel 8 (expandRot4 n reps)) <;>
    (rw [hnotmem] at hchk; dsimp only at hchk)
  · cases hchk
  cases hsort : lexSorted (msortFuel 8 (expandRot4 n reps)) <;>
    (rw [hsort] at hchk; dsimp only at hchk)
  · cases hchk
  cases hup : checkUpHalf n (msortFuel 8 (expandRot4 n reps)) <;>
    (rw [hup] at hchk; dsimp only at hchk)
  · cases hchk
  have hlen' : 4 * reps.length + 2 = 2 * n := beq_true hlen
  have hd1b : d1.1 < n ∧ d1.2 < n :=
    ⟨blt_true hd1x, blt_true hd1y⟩
  have hdneq : d1 ≠ rot180 n d1 := ptNeq_iff.mp hdneq_b
  set r4 := msortFuel 8 (expandRot4 n reps)
  set d2 := rot180 n d1
  have hperm : r4.Perm (expandRot4 n reps) := msortFuel_perm 8 (expandRot4 n reps)
  have hmem_r4 : ∀ u, u ∈ r4 ↔ u ∈ expandRot4 n reps := fun u => hperm.mem_iff
  have hr4_bnd : ∀ u ∈ r4, u.1 < n ∧ u.2 < n := fun u hu =>
    expandRot4_bounds hb u ((hmem_r4 u).mp hu)
  have hr4_rot180 : ∀ u ∈ r4, rot180 n u ∈ r4 := fun u hu =>
    (hmem_r4 _).mpr (expandRot4_rot180 hb ((hmem_r4 u).mp hu))
  have hd2b : d2.1 < n ∧ d2.2 < n := by simp [d2, rot180]; omega
  have hd1_not : d1 ∉ r4 := notMemPt_iff.mp hnotmem
  have hd2_not : d2 ∉ r4 := by
    intro hmem
    have h1 := hr4_rot180 d2 hmem
    have heq : rot180 n d2 = d1 := by simp [d2, rot180]; ext <;> omega
    rw [heq] at h1
    exact hd1_not h1
  have hxs_nodup : (d1 :: d2 :: r4).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hd2_not, lexSorted_nodup hsort⟩⟩
    intro h
    rcases List.mem_cons.mp h with heq | hr4m
    · exact hdneq heq
    · exact hd1_not hr4m
  have hxs_bnd : ∀ p ∈ d1 :: d2 :: r4, p.1 < n ∧ p.2 < n := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hd1b
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact hd2b
      · exact hr4_bnd p hp''
  have hxs_rot180 : ∀ p ∈ d1 :: d2 :: r4, rot180 n p ∈ d1 :: d2 :: r4 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · have heq : rot180 n d2 = d1 := by simp [d2, rot180]; ext <;> omega
        rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr4_rot180 p hp''))
  have hd1_no3 : ∀ q r, q ∈ d2 :: r4 → r ∈ d2 :: r4 → q ≠ r → ¬ CollinearPt d1 q r := by
    intro q r hq hr hqr hcol
    have hqne : d1 ≠ q := by
      intro heq; subst heq
      rcases List.mem_cons.mp hq with h1 | h2
      · exact hdneq h1
      · exact hd1_not h2
    have hrne : d1 ≠ r := by
      intro heq; subst heq
      rcases List.mem_cons.mp hr with h1 | h2
      · exact hdneq h1
      · exact hd1_not h2
    rcases dirVec_collinear hqne hrne hcol with ⟨hsame, hmul⟩
    have hchk2 := (checkAnchorAux_sound (tUp := .leaf) (tDn := .leaf) trivial trivial hchk).2.2
    rcases list_order_two hq hr hqr with ⟨pre, mid, suf, hEq⟩ | ⟨pre, mid, suf, hEq⟩
    · exact hchk2 pre q mid r suf hEq hsame hmul
    · exact hchk2 pre r mid q suf hEq hsame.symm hmul.symm
  have hd1_any : ∀ a b c, a ∈ d1 :: d2 :: r4 → b ∈ d1 :: d2 :: r4 → c ∈ d1 :: d2 :: r4 →
      a ≠ b → b ≠ c → a ≠ c → (a = d1 ∨ b = d1 ∨ c = d1) → ¬ CollinearPt a b c := by
    intro a b c ha hb' hc' hab hbc hac hhas hcol
    have toTail : ∀ u, u ∈ d1 :: d2 :: r4 → u ≠ d1 → u ∈ d2 :: r4 := by
      intro u hu hne
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact False.elim (hne rfl)
      · exact hu'
    rcases hhas with rfl | rfl | rfl
    · exact hd1_no3 b c (toTail b hb' hab.symm) (toTail c hc' hac.symm) hbc hcol
    · exact hd1_no3 a c (toTail a ha hab) (toTail c hc' hbc.symm) hac (collinearPt_symm12 hcol)
    · exact hd1_no3 a b (toTail a ha hac) (toTail b hb' hbc) hab
        (collinearPt_symm23 (collinearPt_symm13 hcol))
  refine twoN_of_list (d1 :: d2 :: r4)
    (by simp [hperm.length_eq, expandRot4_length]; omega) hxs_nodup hxs_bnd ?_
  intro a b c ha hb' hc' hab hbc hac hcol
  by_cases h1 : a = d1 ∨ b = d1 ∨ c = d1
  · exact hd1_any a b c ha hb' hc' hab hbc hac h1 hcol
  · by_cases h2 : a = d2 ∨ b = d2 ∨ c = d2
    · have ha' := hxs_rot180 a ha
      have hb'' := hxs_rot180 b hb'
      have hc'' := hxs_rot180 c hc'
      have hba := hxs_bnd a ha
      have hbb := hxs_bnd b hb'
      have hbc_b := hxs_bnd c hc'
      have hinj : ∀ u v, u.1 < n ∧ u.2 < n → v.1 < n ∧ v.2 < n →
          rot180 n u = rot180 n v → u = v := by
        intro u v hu hv heq
        simp only [rot180, Prod.mk.injEq] at heq
        rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
        simp only at hu hv heq
        ext <;> omega
      have hab' : rot180 n a ≠ rot180 n b := fun h => hab (hinj a b hba hbb h)
      have hbc' : rot180 n b ≠ rot180 n c := fun h => hbc (hinj b c hbb hbc_b h)
      have hac' : rot180 n a ≠ rot180 n c := fun h => hac (hinj a c hba hbc_b h)
      have heqd : rot180 n d2 = d1 := by simp [d2, rot180]; ext <;> omega
      have h1' : rot180 n a = d1 ∨ rot180 n b = d1 ∨ rot180 n c = d1 := by
        rcases h2 with rfl | rfl | rfl
        · left; exact heqd
        · right; left; exact heqd
        · right; right; exact heqd
      exact hd1_any _ _ _ ha' hb'' hc'' hab' hbc' hac' h1'
        (collinearPt_rot180 hba hbb hbc_b hcol)
    · have mem_r4_of : ∀ u, u ∈ d1 :: d2 :: r4 → u ≠ d1 → u ≠ d2 → u ∈ r4 := by
        intro u hu h1u h2u
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact False.elim (h1u rfl)
        · rcases List.mem_cons.mp hu' with rfl | hu''
          · exact False.elim (h2u rfl)
          · exact hu''
      push Not at h1 h2
      exact noThreePt_of_rot4 hb hsort hup a b c
        (mem_r4_of a ha h1.1 h2.1) (mem_r4_of b hb' h1.2.1 h2.2.1)
        (mem_r4_of c hc' h1.2.2 h2.2.2) hab hbc hac hcol

private def checkPlainGrid (n : Nat) (xs : List Pt) : Bool :=
  match Nat.beq xs.length (Nat.mul 2 n) with
  | false => false
  | true =>
    match allBounds n xs with
    | false => false
    | true =>
      match lexSorted xs with
      | false => false
      | true => checkBothAll xs

private theorem twoN_of_plain {n : Nat} (xs : List Pt)
    (hchk : checkPlainGrid n xs = true) : TwoN n := by
  unfold checkPlainGrid at hchk
  cases hlen : Nat.beq xs.length (Nat.mul 2 n) <;> (rw [hlen] at hchk; dsimp only at hchk)
  · cases hchk
  cases hb : allBounds n xs <;> (rw [hb] at hchk; dsimp only at hchk)
  · cases hchk
  cases hsort : lexSorted xs <;> (rw [hsort] at hchk; dsimp only at hchk)
  · cases hchk
  have hlen' : xs.length = 2 * n := beq_true hlen
  refine twoN_of_list xs hlen' (lexSorted_nodup hsort) (allBounds_mem hb) ?_
  intro a b c ha hb' hc' hab hbc hac hcol
  rcases sort_three_distinct hab hbc hac hcol with ⟨p, q, r, hp, hq, hr, hpq, hqr, hcpqr⟩
  have hpx : p ∈ xs := by rcases hp with rfl | rfl | rfl <;> assumption
  have hqx : q ∈ xs := by rcases hq with rfl | rfl | rfl <;> assumption
  have hrx : r ∈ xs := by rcases hr with rfl | rfl | rfl <;> assumption
  have hboth := checkBothAll_sound hsort hchk p q r hpx hqx hrx hpq hqr
  rcases collinearPt_ordered_cases hpq hqr hcpqr with ⟨hpyq, hqyr, heq⟩ |
      ⟨_, _, hrylt, hqylt, heq⟩
  · exact hboth.1 hpyq (le_trans hpyq hqyr) heq
  · exact hboth.2 hqylt (lt_trans hrylt hqylt) heq

private def reps_2 : List Pt := [
  (0,0)
]

private def reps_3 : List Pt := [
  (0,1)
]

private def reps_4 : List Pt := [
  (0,1), (0,2)
]

private def pts_5 : List Pt := [
  (0,0), (0,2), (1,2), (1,4), (2,0), (2,1), (3,3), (3,4), (4,1), (4,3)
]

private def reps_6 : List Pt := [
  (0,2), (0,4), (1,3)
]

private def pts_7 : List Pt := [
  (0,3), (0,6), (1,1), (1,4), (2,0), (2,1), (3,2), (3,4), (4,5), (4,6), (5,2), (5,5), (6,0), (6,3)
]

private def reps_8 : List Pt := [
  (0,3), (0,5), (1,4), (1,5)
]

private def reps_9 : List Pt := [
  (0,4), (0,5), (1,2), (2,5)
]

private def reps_10 : List Pt := [
  (0,4), (0,5), (1,2), (1,7), (3,3)
]

private def pts_11 : List Pt := [
  (0,0), (0,1), (1,4), (1,6), (2,3), (2,5), (3,8), (3,9), (4,0), (4,2), (5,3), (5,7), (6,8),
  (6,10), (7,1), (7,2), (8,5), (8,7), (9,4), (9,6), (10,9), (10,10)
]

private def reps_12 : List Pt := [
  (0,2), (0,8), (1,1), (2,6), (3,4), (4,6)
]

private def pts_13 : List Pt := [
  (0,0), (0,12), (1,4), (1,8), (2,3), (2,9), (3,5), (3,6), (4,2), (4,10), (5,1), (5,11), (6,5),
  (6,7), (7,1), (7,11), (8,2), (8,10), (9,6), (9,7), (10,3), (10,9), (11,4), (11,8), (12,0),
  (12,12)
]

private def reps_14 : List Pt := [
  (0,5), (0,9), (1,3), (1,5), (2,9), (2,10), (6,6)
]

private def pts_15 : List Pt := [
  (0,3), (0,9), (1,8), (1,14), (2,3), (2,4), (3,9), (3,14), (4,1), (4,4), (5,1), (5,7), (6,2),
  (6,12), (7,6), (7,8), (8,2), (8,12), (9,7), (9,13), (10,10), (10,13), (11,0), (11,5), (12,10),
  (12,11), (13,0), (13,6), (14,5), (14,11)
]

private def reps_16 : List Pt := [
  (0,3), (0,4), (1,9), (1,12), (2,8), (2,10), (4,5), (6,8)
]

private def reps_17 : List Pt := [
  (0,3), (0,6), (1,9), (2,9), (2,11), (3,4), (4,11), (6,8)
]

private def reps_18 : List Pt := [
  (0,7), (0,11), (1,4), (1,5), (2,9), (2,11), (3,4), (3,5), (7,9)
]

private def reps_19 : List Pt := [
  (0,10), (0,13), (1,4), (1,7), (2,10), (3,12), (3,14), (5,12), (7,9)
]

private def reps_20 : List Pt := [
  (0,8), (0,14), (1,7), (1,16), (2,2), (3,15), (4,11), (5,6), (6,10), (7,10)
]

private def reps_21 : List Pt := [
  (0,8), (0,15), (1,7), (1,9), (2,8), (2,15), (3,4), (4,11), (6,10), (6,13)
]

private def reps_22 : List Pt := [
  (0,6), (0,8), (1,12), (1,13), (2,4), (2,6), (3,12), (3,14), (4,5), (5,14), (10,10)
]

private def reps_23 : List Pt := [
  (0,12), (0,17), (1,8), (2,8), (2,12), (3,17), (3,18), (4,13), (6,13), (6,15), (7,11)
]

private def reps_24 : List Pt := [
  (0,13), (0,16), (1,7), (1,17), (2,8), (2,10), (3,5), (3,17), (4,8), (4,12), (5,9), (9,12)
]

private def reps_25 : List Pt := [
  (0,9), (0,13), (1,8), (1,18), (2,12), (2,18), (3,20), (4,8), (5,14), (5,17), (7,9), (10,13)
]

private def reps_26 : List Pt := [
  (0,4), (0,8), (1,4), (1,16), (2,13), (2,18), (3,6), (3,8), (5,14), (5,18), (6,15), (9,15),
  (11,13)
]

private def reps_27 : List Pt := [
  (0,6), (0,8), (1,6), (1,9), (2,15), (2,19), (3,4), (4,8), (5,14), (5,15), (7,17), (10,13),
  (10,14)
]

private def reps_28 : List Pt := [
  (0,10), (0,19), (1,6), (1,22), (2,12), (2,17), (3,6), (3,8), (4,11), (4,22), (7,9), (7,11),
  (9,15), (13,13)
]

private def reps_29 : List Pt := [
  (0,15), (0,22), (1,8), (1,18), (2,7), (2,12), (3,13), (3,19), (4,11), (5,19), (5,22), (7,10),
  (8,17), (12,14)
]

private def reps_30 : List Pt := [
  (0,3), (0,9), (1,16), (1,17), (2,21), (2,22), (3,24), (4,7), (4,12), (5,9), (6,16), (6,18),
  (8,10), (10,18), (14,14)
]

private def reps_31 : List Pt := [
  (0,14), (0,19), (1,14), (1,20), (2,8), (2,10), (3,11), (3,17), (4,5), (4,22), (6,9), (6,23),
  (7,18), (9,18), (13,15)
]

private def reps_32 : List Pt := [
  (0,11), (0,19), (1,23), (1,26), (2,8), (2,13), (3,20), (3,21), (4,13), (4,14), (5,22), (6,12),
  (6,24), (7,21), (9,17), (15,15)
]

private def reps_33 : List Pt := [
  (0,9), (0,17), (1,14), (1,22), (2,3), (2,24), (3,10), (4,14), (4,24), (5,12), (5,26), (7,12),
  (7,21), (9,17), (11,19), (13,16)
]

private def reps_34 : List Pt := [
  (0,6), (0,9), (1,14), (1,27), (2,20), (2,23), (3,11), (3,18), (4,8), (4,26), (5,12), (5,19),
  (7,9), (8,12), (10,22), (13,18), (16,16)
]

private def reps_35 : List Pt := [
  (0,12), (0,21), (1,10), (1,25), (2,7), (2,16), (3,13), (3,14), (4,8), (4,23), (5,19), (6,25),
  (6,26), (7,20), (10,22), (11,19), (16,17)
]

private def reps_36 : List Pt := [
  (0,13), (0,14), (1,9), (1,20), (2,12), (2,24), (3,8), (3,14), (4,5), (4,29), (5,10), (6,26),
  (7,11), (7,13), (8,20), (10,19), (12,19), (17,17)
]

private def reps_37 : List Pt := [
  (0,21), (0,22), (1,19), (1,27), (2,22), (3,7), (3,10), (4,9), (4,11), (5,16), (5,30), (6,28),
  (7,13), (8,16), (10,12), (11,24), (13,19), (15,18)
]

private def reps_38 : List Pt := [
  (0,10), (0,22), (1,22), (1,25), (2,17), (2,31), (3,5), (3,13), (4,11), (4,21), (5,13), (6,8),
  (7,11), (7,14), (8,16), (9,25), (9,27), (14,20), (18,18)
]

private def reps_39 : List Pt := [
  (0,7), (0,15), (1,6), (1,14), (2,27), (2,30), (3,21), (3,24), (4,17), (4,25), (5,7), (5,15),
  (6,16), (8,10), (9,26), (10,25), (11,16), (12,20), (18,19)
]

private def reps_40 : List Pt := [
  (0,14), (0,21), (1,10), (1,16), (2,4), (2,26), (3,29), (3,31), (4,6), (5,11), (5,22), (6,11),
  (7,16), (7,24), (8,12), (9,17), (9,27), (13,14), (15,21), (19,19)
]

private def reps_41 : List Pt := [
  (0,13), (0,23), (1,15), (1,21), (2,9), (3,18), (3,29), (4,6), (4,26), (5,17), (5,26), (6,32),
  (7,29), (7,30), (8,16), (9,12), (10,25), (12,16), (13,22), (19,20)
]

private def reps_42 : List Pt := [
  (0,18), (0,30), (1,22), (1,27), (2,11), (2,16), (3,8), (3,31), (4,10), (4,24), (5,14), (5,34),
  (6,8), (6,16), (7,24), (9,28), (9,29), (12,13), (15,22), (15,23), (20,20)
]

private def reps_43 : List Pt := [
  (0,22), (0,26), (1,18), (1,27), (2,12), (2,33), (3,15), (3,36), (4,16), (4,19), (5,13), (5,33),
  (7,10), (7,28), (8,18), (8,23), (10,14), (11,17), (11,29), (12,25), (20,21)
]

private def reps_44 : List Pt := [
  (0,16), (0,26), (1,19), (1,34), (2,9), (2,36), (3,13), (3,26), (4,6), (4,38), (5,23), (6,31),
  (7,16), (8,15), (8,30), (10,11), (10,23), (11,15), (12,25), (14,14), (18,22), (19,22)
]

private def reps_45 : List Pt := [
  (0,22), (0,26), (1,12), (1,19), (2,14), (2,29), (3,36), (3,37), (4,16), (4,20), (5,12), (5,38),
  (6,23), (7,30), (8,34), (9,20), (9,34), (11,17), (11,31), (13,27), (16,25), (18,23)
]

private def reps_46 : List Pt := [
  (0,18), (0,25), (1,29), (1,32), (2,10), (2,19), (3,8), (3,40), (4,12), (4,15), (5,17), (6,12),
  (6,30), (7,18), (7,22), (8,36), (9,31), (10,28), (11,11), (13,29), (14,24), (19,22), (20,24)
]

private def reps_47 : List Pt := [
  (0,10), (0,26), (1,14), (1,34), (2,5), (2,33), (3,25), (3,31), (4,18), (4,19), (5,24), (6,11),
  (6,16), (7,21), (7,35), (8,34), (9,15), (9,29), (10,19), (13,26), (14,29), (16,28), (22,23)
]

private def reps_48 : List Pt := [
  (0,17), (0,32), (1,25), (1,35), (2,9), (2,21), (3,14), (3,39), (4,18), (4,35), (5,20), (5,32),
  (6,24), (6,31), (7,13), (7,39), (9,17), (10,24), (10,33), (11,20), (11,34), (16,18), (19,19),
  (21,25)
]

private def reps_49 : List Pt := [
  (0,26), (0,36), (1,20), (1,30), (2,19), (2,33), (3,12), (3,35), (4,20), (4,25), (5,9), (5,31),
  (6,11), (6,14), (7,16), (7,25), (8,30), (8,38), (9,24), (10,13), (11,16), (14,21), (15,22),
  (19,27)
]

private def reps_50 : List Pt := [
  (0,18), (0,29), (1,11), (1,34), (2,16), (2,35), (3,10), (3,39), (4,13), (4,29), (5,22), (5,24),
  (6,16), (6,40), (7,31), (7,37), (8,14), (8,26), (9,24), (11,12), (13,32), (15,21), (17,19),
  (19,22), (21,26)
]

private def reps_51 : List Pt := [
  (0,16), (0,24), (1,34), (1,39), (2,27), (2,35), (3,43), (4,14), (4,18), (5,10), (5,18), (6,24),
  (6,25), (7,9), (8,14), (8,15), (9,11), (10,28), (12,17), (12,21), (13,17), (13,29), (19,20),
  (19,28), (20,27)
]

private def reps_52 : List Pt := [
  (0,26), (0,28), (1,16), (1,39), (2,39), (2,42), (3,10), (3,21), (4,26), (4,33), (5,6), (5,35),
  (6,22), (7,11), (7,43), (8,33), (9,29), (10,36), (11,38), (13,19), (14,19), (14,31), (15,34),
  (17,21), (20,28), (24,24)
]

private def reps_53 : List Pt := [
  (0,32), (0,36), (1,15), (1,18), (2,27), (2,32), (3,11), (3,28), (4,19), (4,21), (5,44), (6,28),
  (6,38), (7,31), (7,44), (9,13), (9,42), (10,23), (11,22), (12,17), (12,18), (13,33), (14,35),
  (15,30), (16,26), (23,27)
]

private def reps_54 : List Pt := [
  (0,29), (0,31), (1,19), (1,22), (2,12), (2,37), (3,29), (3,46), (4,17), (4,38), (5,9), (5,42),
  (6,9), (6,36), (7,23), (8,20), (8,28), (10,18), (10,19), (11,39), (12,40), (13,32), (14,23),
  (15,20), (16,18), (21,26), (25,27)
]

private def reps_55 : List Pt := [
  (0,25), (0,26), (1,19), (1,23), (2,6), (2,40), (3,12), (3,36), (4,36), (5,22), (5,45), (6,43),
  (7,22), (7,28), (8,34), (8,35), (9,29), (10,15), (10,41), (11,41), (12,33), (14,38), (15,23),
  (16,24), (17,30), (17,34), (21,27)
]

private def reps_56 : List Pt := [
  (0,12), (0,27), (1,3), (1,50), (2,22), (2,42), (3,28), (4,18), (4,22), (5,29), (6,16), (6,38),
  (7,20), (7,32), (8,25), (8,35), (9,41), (9,45), (10,36), (11,14), (11,18), (12,34), (13,26),
  (15,19), (15,25), (16,34), (17,31), (23,31)
]

private def reps_57 : List Pt := [
  (0,26), (0,29), (1,17), (1,33), (2,29), (2,35), (3,39), (3,42), (4,10), (4,51), (5,13), (6,22),
  (6,40), (7,38), (8,25), (8,26), (9,15), (9,33), (10,44), (11,19), (11,40), (12,37), (13,28),
  (14,32), (15,20), (18,25), (20,24), (21,34)
]

private def reps_58 : List Pt := [
  (0,30), (0,36), (1,14), (1,19), (2,19), (2,40), (3,26), (3,27), (4,46), (4,49), (5,15), (5,51),
  (6,37), (7,18), (7,47), (8,40), (9,29), (9,32), (10,32), (11,44), (12,15), (12,29), (13,18),
  (14,22), (16,21), (16,35), (20,24), (23,23), (24,31)
]

private def reps_59 : List Pt := [
  (0,12), (0,34), (1,26), (1,38), (2,27), (2,29), (3,15), (3,35), (4,7), (4,48), (5,21), (5,25),
  (6,39), (6,45), (7,14), (8,16), (8,26), (9,11), (10,27), (11,37), (12,16), (13,34), (14,18),
  (15,25), (17,36), (17,40), (19,30), (20,35), (22,30)
]

private def reps_60 : List Pt := [
  (0,13), (0,39), (1,20), (1,24), (2,17), (2,28), (3,40), (3,44), (4,18), (4,33), (5,10), (5,50),
  (6,36), (6,51), (7,13), (7,30), (8,41), (9,22), (10,28), (11,17), (11,38), (12,12), (14,19),
  (14,29), (15,32), (16,34), (16,36), (21,35), (22,26), (25,32)
]

private theorem twoN_2 : TwoN 2 :=
  twoN_of_rot4 reps_2 rfl

private theorem twoN_3 : TwoN 3 :=
  twoN_of_rct4 reps_3 (0, 0) rfl

private theorem twoN_4 : TwoN 4 :=
  twoN_of_rot4 reps_4 rfl

private theorem twoN_5 : TwoN 5 :=
  twoN_of_plain pts_5 rfl

private theorem twoN_6 : TwoN 6 :=
  twoN_of_rot4 reps_6 rfl

private theorem twoN_7 : TwoN 7 :=
  twoN_of_plain pts_7 rfl

private theorem twoN_8 : TwoN 8 :=
  twoN_of_rot4 reps_8 rfl

private theorem twoN_9 : TwoN 9 :=
  twoN_of_rct4 reps_9 (1, 1) rfl

private theorem twoN_10 : TwoN 10 :=
  twoN_of_rot4 reps_10 rfl

private theorem twoN_11 : TwoN 11 :=
  twoN_of_plain pts_11 rfl

private theorem twoN_12 : TwoN 12 :=
  twoN_of_rot4 reps_12 rfl

private theorem twoN_13 : TwoN 13 :=
  twoN_of_plain pts_13 rfl

private theorem twoN_14 : TwoN 14 :=
  twoN_of_rot4 reps_14 rfl

private theorem twoN_15 : TwoN 15 :=
  twoN_of_plain pts_15 rfl

private theorem twoN_16 : TwoN 16 :=
  twoN_of_rot4 reps_16 rfl

private theorem twoN_17 : TwoN 17 :=
  twoN_of_rct4 reps_17 (1, 1) rfl

private theorem twoN_18 : TwoN 18 :=
  twoN_of_rot4 reps_18 rfl

private theorem twoN_19 : TwoN 19 :=
  twoN_of_rct4 reps_19 (2, 2) rfl

private theorem twoN_20 : TwoN 20 :=
  twoN_of_rot4 reps_20 rfl

private theorem twoN_21 : TwoN 21 :=
  twoN_of_rct4 reps_21 (3, 3) rfl

private theorem twoN_22 : TwoN 22 :=
  twoN_of_rot4 reps_22 rfl

private theorem twoN_23 : TwoN 23 :=
  twoN_of_rct4 reps_23 (1, 1) rfl

private theorem twoN_24 : TwoN 24 :=
  twoN_of_rot4 reps_24 rfl

private theorem twoN_25 : TwoN 25 :=
  twoN_of_rct4 reps_25 (3, 3) rfl

private theorem twoN_26 : TwoN 26 :=
  twoN_of_rot4 reps_26 rfl

private theorem twoN_27 : TwoN 27 :=
  twoN_of_rct4 reps_27 (3, 3) rfl

private theorem twoN_28 : TwoN 28 :=
  twoN_of_rot4 reps_28 rfl

private theorem twoN_29 : TwoN 29 :=
  twoN_of_rct4 reps_29 (4, 4) rfl

private theorem twoN_30 : TwoN 30 :=
  twoN_of_rot4 reps_30 rfl

private theorem twoN_31 : TwoN 31 :=
  twoN_of_rct4 reps_31 (5, 5) rfl

private theorem twoN_32 : TwoN 32 :=
  twoN_of_rot4 reps_32 rfl

private theorem twoN_33 : TwoN 33 :=
  twoN_of_rct4 reps_33 (6, 6) rfl

private theorem twoN_34 : TwoN 34 :=
  twoN_of_rot4 reps_34 rfl

private theorem twoN_35 : TwoN 35 :=
  twoN_of_rct4 reps_35 (5, 5) rfl

private theorem twoN_36 : TwoN 36 :=
  twoN_of_rot4 reps_36 rfl

private theorem twoN_37 : TwoN 37 :=
  twoN_of_rct4 reps_37 (2, 2) rfl

private theorem twoN_38 : TwoN 38 :=
  twoN_of_rot4 reps_38 rfl

private theorem twoN_39 : TwoN 39 :=
  twoN_of_rct4 reps_39 (9, 9) rfl

private theorem twoN_40 : TwoN 40 :=
  twoN_of_rot4 reps_40 rfl

private theorem twoN_41 : TwoN 41 :=
  twoN_of_rct4 reps_41 (2, 2) rfl

private theorem twoN_42 : TwoN 42 :=
  twoN_of_rot4 reps_42 rfl

private theorem twoN_43 : TwoN 43 :=
  twoN_of_rct4 reps_43 (6, 6) rfl

private theorem twoN_44 : TwoN 44 :=
  twoN_of_rot4 reps_44 rfl

private theorem twoN_45 : TwoN 45 :=
  twoN_of_rct4 reps_45 (15, 15) rfl

private theorem twoN_46 : TwoN 46 :=
  twoN_of_rot4 reps_46 rfl

private theorem twoN_47 : TwoN 47 :=
  twoN_of_rct4 reps_47 (8, 8) rfl

private theorem twoN_48 : TwoN 48 :=
  twoN_of_rot4 reps_48 rfl

private theorem twoN_49 : TwoN 49 :=
  twoN_of_rct4 reps_49 (17, 17) rfl

private theorem twoN_50 : TwoN 50 :=
  twoN_of_rot4 reps_50 rfl

private theorem twoN_51 : TwoN 51 :=
  twoN_of_rct4 reps_51 (3, 3) rfl

private theorem twoN_52 : TwoN 52 :=
  twoN_of_rot4 reps_52 rfl

private theorem twoN_53 : TwoN 53 :=
  twoN_of_rct4 reps_53 (5, 5) rfl

private theorem twoN_54 : TwoN 54 :=
  twoN_of_rot4 reps_54 rfl

private theorem twoN_55 : TwoN 55 :=
  twoN_of_rct4 reps_55 (4, 4) rfl

private theorem twoN_56 : TwoN 56 :=
  twoN_of_rot4 reps_56 rfl

private theorem twoN_57 : TwoN 57 :=
  twoN_of_rct4 reps_57 (7, 7) rfl

private theorem twoN_58 : TwoN 58 :=
  twoN_of_rot4 reps_58 rfl

private theorem twoN_59 : TwoN 59 :=
  twoN_of_rct4 reps_59 (9, 9) rfl

private theorem twoN_60 : TwoN 60 :=
  twoN_of_rot4 reps_60 rfl

private theorem smallGrids_proof : SmallGrids := by
  intro n hlo hhi
  match n, hlo, hhi with
  | 0, hlo, _ => omega
  | 1, hlo, _ => omega
  | 2, _, _ => exact twoN_2
  | 3, _, _ => exact twoN_3
  | 4, _, _ => exact twoN_4
  | 5, _, _ => exact twoN_5
  | 6, _, _ => exact twoN_6
  | 7, _, _ => exact twoN_7
  | 8, _, _ => exact twoN_8
  | 9, _, _ => exact twoN_9
  | 10, _, _ => exact twoN_10
  | 11, _, _ => exact twoN_11
  | 12, _, _ => exact twoN_12
  | 13, _, _ => exact twoN_13
  | 14, _, _ => exact twoN_14
  | 15, _, _ => exact twoN_15
  | 16, _, _ => exact twoN_16
  | 17, _, _ => exact twoN_17
  | 18, _, _ => exact twoN_18
  | 19, _, _ => exact twoN_19
  | 20, _, _ => exact twoN_20
  | 21, _, _ => exact twoN_21
  | 22, _, _ => exact twoN_22
  | 23, _, _ => exact twoN_23
  | 24, _, _ => exact twoN_24
  | 25, _, _ => exact twoN_25
  | 26, _, _ => exact twoN_26
  | 27, _, _ => exact twoN_27
  | 28, _, _ => exact twoN_28
  | 29, _, _ => exact twoN_29
  | 30, _, _ => exact twoN_30
  | 31, _, _ => exact twoN_31
  | 32, _, _ => exact twoN_32
  | 33, _, _ => exact twoN_33
  | 34, _, _ => exact twoN_34
  | 35, _, _ => exact twoN_35
  | 36, _, _ => exact twoN_36
  | 37, _, _ => exact twoN_37
  | 38, _, _ => exact twoN_38
  | 39, _, _ => exact twoN_39
  | 40, _, _ => exact twoN_40
  | 41, _, _ => exact twoN_41
  | 42, _, _ => exact twoN_42
  | 43, _, _ => exact twoN_43
  | 44, _, _ => exact twoN_44
  | 45, _, _ => exact twoN_45
  | 46, _, _ => exact twoN_46
  | 47, _, _ => exact twoN_47
  | 48, _, _ => exact twoN_48
  | 49, _, _ => exact twoN_49
  | 50, _, _ => exact twoN_50
  | 51, _, _ => exact twoN_51
  | 52, _, _ => exact twoN_52
  | 53, _, _ => exact twoN_53
  | 54, _, _ => exact twoN_54
  | 55, _, _ => exact twoN_55
  | 56, _, _ => exact twoN_56
  | 57, _, _ => exact twoN_57
  | 58, _, _ => exact twoN_58
  | 59, _, _ => exact twoN_59
  | 60, _, _ => exact twoN_60
  | _ + 61, _, hhi => omega

end NoThreeInLineSmallGrids

theorem BR.solution : Boundless.Problems.Curated.NoThreeInLine.SmallGrids :=
  NoThreeInLineSmallGrids.smallGrids_proof
