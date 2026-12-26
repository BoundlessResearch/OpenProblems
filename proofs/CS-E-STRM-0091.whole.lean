import Boundless.Problems.Curated.RandomOrderIntervalSelectionBeatHalf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Interval selection in random order

Each cut is tied to an actual input endpoint. Keep the two extreme intervals
in each cell, breaking ties inwards, and preserve one three-packing per
adjacent pair of cells whenever one is available. The potential used below
is the sum of a cell index and a prefix packing number. It gains at least
one extra unit on certain blocks of twelve optimal intervals.
-/

open Boundless.Problems.Curated.RandomOrderIntervalSelectionBeatHalf
open scoped Classical
open Finset
noncomputable section
namespace IntervalGains

abbrev I := Interval
abbrev Pool := Finset I
abbrev Mark := I × Bool
abbrev Cuts := List Mark

def Left (x y : I) : Prop := x.hi < y.lo

theorem Left.trans {x y z : I} (h : Left x y) (g : Left y z) : Left x z :=
  lt_trans h (lt_trans y.valid g)

theorem noSelf (x : I) : ¬ Left x x := not_lt_of_ge x.valid.le

-- A true mark cuts just after a right endpoint, a false one just before a left endpoint.
def bit (m : Mark) (p : ℚ) : ℕ :=
  if (if m.2 then m.1.hi < p else m.1.lo ≤ p) then 1 else 0

def r : Cuts → ℚ → ℕ
  | [], _ => 0
  | m :: C, p => r C p + bit m p

theorem bit_le (m : Mark) (p : ℚ) : bit m p ≤ 1 := by unfold bit; split <;> split <;> decide

theorem bit_mono (m : Mark) : Monotone (bit m) := by
  intro p q hpq
  rcases m with ⟨w, _ | _⟩ <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> first | decide | exact (by exfalso; solve_by_elim [le_trans, lt_of_lt_of_le])

theorem mono (C : Cuts) : Monotone (r C) := by
  induction C with
  | nil => exact fun _ _ _ => le_rfl
  | cons m C ih => exact fun _ _ h => Nat.add_le_add (ih h) (bit_mono m h)

theorem bound (C : Cuts) (p : ℚ) : r C p ≤ C.length := by
  induction C with
  | nil => exact le_rfl
  | cons m C ih => exact Nat.add_le_add ih (bit_le m p)

theorem earlier (C : Cuts) {x y : I} (h : r C x.hi < r C y.lo) : Left x y :=
  lt_of_not_ge fun g => (not_le_of_gt h) (mono C g)

def Cell (C : Cuts) (i : ℕ) (x : I) : Prop := r C x.lo = i ∧ r C x.hi = i

def E (y x : I) : Prop := y.hi ≤ x.hi ∧ (y.hi = x.hi → x.lo ≤ y.lo)
def L (y x : I) : Prop := x.lo ≤ y.lo ∧ (y.lo = x.lo → y.hi ≤ x.hi)

theorem E.trans {x y z : I} (h : E x y) (g : E y z) : E x z :=
  ⟨h.1.trans g.1, fun e => (g.2 (le_antisymm g.1 (e ▸ h.1))).trans
    (h.2 (le_antisymm h.1 (e.symm ▸ g.1)))⟩

theorem L.trans {x y z : I} (h : L x y) (g : L y z) : L x z :=
  ⟨g.1.trans h.1, fun e => (h.2 (le_antisymm (e.symm ▸ g.1) h.1)).trans
    (g.2 (le_antisymm (e ▸ h.1) g.1))⟩

def Cover (C : Cuts) (P : Pool) (i : ℕ) (x : I) : Prop :=
  (∃ y ∈ P, Cell C i y ∧ E y x) ∧ (∃ y ∈ P, Cell C i y ∧ L y x)

theorem selfCover {C : Cuts} {P : Pool} {i : ℕ} {x : I} (p : x ∈ P) (h : Cell C i x) :
    Cover C P i x :=
  ⟨⟨x, p, h, le_rfl, fun _ => le_rfl⟩, ⟨x, p, h, le_rfl, fun _ => le_rfl⟩⟩

structure Good (C : Cuts) (P : Pool) (H : List I) : Prop where
  sub : ∀ x ∈ P, x ∈ H
  cover : ∀ i x, x ∈ H → Cell C i x → Cover C P i x
  meet : ∀ i x y, x ∈ H → y ∈ H → Cell C i x → Cell C i y → ¬ Left x y
  full : H ≠ [] → ∀ i ≤ C.length, ∃ x ∈ H, Cell C i x
  zero : H = [] → C = []

-- The two external endpoints are all that is needed to specify the three-packing's window.
def Three (C : Cuts) (P : Pool) (i : ℕ) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, Left a b ∧ Left b c ∧
    i ≤ r C a.lo ∧ r C c.hi ≤ i + 1

structure Trim (C : Cuts) (P Q : Pool) : Prop where
  sub : Q ⊆ P
  size : Q.card ≤ 5 * (C.length + 1)
  cover : ∀ i x, x ∈ P → Cell C i x → Cover C Q i x
  three : ∀ i, Three C P i → Three C Q i

theorem Trim.good {C : Cuts} {P Q : Pool} {H : List I} (t : Trim C P Q) (g : Good C P H) :
    Good C Q H where
  sub := fun x hx => g.sub x (t.sub hx)
  cover := by
    intro i x hx cx
    obtain ⟨⟨y, hy, cy, ey⟩, z, hz, cz, lz⟩ := g.cover i x hx cx
    obtain ⟨a, ha, ca, ea⟩ := (t.cover i y hy cy).1
    obtain ⟨b, hb, cb, lb⟩ := (t.cover i z hz cz).2
    exact ⟨⟨a, ha, ca, ea.trans ey⟩, b, hb, cb, lb.trans lz⟩
  meet := g.meet
  full := g.full
  zero := g.zero

theorem extremes (P : Pool) (ne : P.Nonempty) :
    ∃ a ∈ P, ∃ b ∈ P, ∀ x ∈ P, E a x ∧ L b x := by
  obtain ⟨u, hu, eu⟩ := P.exists_min_image Interval.hi ne
  obtain ⟨v, hv, lv⟩ := P.exists_max_image Interval.lo ne
  obtain ⟨a, ha, la⟩ := (P.filter fun x => x.hi = u.hi).exists_max_image Interval.lo
    ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨b, hb, eb⟩ := (P.filter fun x => x.lo = v.lo).exists_min_image Interval.hi
    ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, lb⟩ := mem_filter.mp hb
  refine ⟨a, ha, b, hb, fun x hx => ⟨⟨ea.symm ▸ eu x hx, ?_⟩, lb.symm ▸ lv x hx, ?_⟩⟩
  · exact fun h => la x (mem_filter.mpr ⟨hx, h.symm.trans ea⟩)
  · exact fun h => eb x (mem_filter.mpr ⟨hx, h.symm.trans lb⟩)

theorem keepTwo (C : Cuts) (P : Pool) (i : ℕ) :
    ∃ Q : Pool, Q ⊆ P ∧ Q.card ≤ 2 ∧ ∀ x ∈ P, Cell C i x → Cover C Q i x := by
  by_cases h : (P.filter (Cell C i)).Nonempty
  · obtain ⟨a, ha, b, hb, hbest⟩ := extremes _ h
    obtain ⟨ha, ca⟩ := mem_filter.mp ha
    obtain ⟨hb, cb⟩ := mem_filter.mp hb
    refine ⟨{a,b}, insert_subset ha (singleton_subset_iff.mpr hb), ?_, ?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro x hx cx
      obtain ⟨e, l⟩ := hbest x (mem_filter.mpr ⟨hx,cx⟩)
      exact ⟨⟨a, by simp, ca, e⟩, b, by simp, cb, l⟩
  · exact ⟨∅, empty_subset _, by simp, fun x hx cx => (h ⟨x, mem_filter.mpr ⟨hx,cx⟩⟩).elim⟩

theorem three_mono {C : Cuts} {P Q : Pool} {i : ℕ} (h : P ⊆ Q) (g : Three C P i) : Three C Q i := by
  obtain ⟨a, ha, b, hb, c, hc, hg⟩ := g
  exact ⟨a, h ha, b, h hb, c, h hc, hg⟩

theorem keepThree (C : Cuts) (P : Pool) (i : ℕ) :
    ∃ Q : Pool, Q ⊆ P ∧ Q.card ≤ 3 ∧ (Three C P i → Three C Q i) := by
  by_cases h : Three C P i
  · obtain ⟨a, ha, b, hb, c, hc, t⟩ := h
    refine ⟨{a,b,c}, insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)), ?_,
      fun _ => ⟨a, by simp, b, by simp, c, by simp, t⟩⟩
    exact (card_insert_le _ _).trans (Nat.add_le_add (card_insert_le _ _) (le_refl 1) |>.trans (by simp))
  · exact ⟨∅, empty_subset _, by simp, fun t => (h t).elim⟩

theorem canTrim (C : Cuts) (P : Pool) : ∃ Q : Pool, Trim C P Q := by
  choose A ha using keepTwo C P
  choose B hb using keepThree C P
  let Q := (range (C.length + 1)).biUnion fun i => A i ∪ B i
  have add {i : ℕ} (hi : i ≤ C.length) : A i ∪ B i ⊆ Q :=
    fun _ hx => mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), hx⟩
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hx
    exact (union_subset (ha i).1 (hb i).1) h
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ range (C.length + 1), (5 : ℕ) := sum_le_sum fun i _ =>
        (card_union_le _ _).trans (Nat.add_le_add (ha i).2.1 (hb i).2.1)
      _ = _ := by simp [Nat.mul_comm]
  · intro i x hx cx
    have h : A i ⊆ Q := subset_union_left.trans (add (cx.1 ▸ bound C x.lo))
    obtain ⟨⟨a, ha', ca⟩, b, hb', cb⟩ := (ha i).2.2 x hx cx
    exact ⟨⟨a, h ha', ca⟩, b, h hb', cb⟩
  · intro i h
    have hi : i ≤ C.length := by
      obtain ⟨a, _, _, _, _, _, _, _, hl, _⟩ := h
      exact hl.trans (bound C a.lo)
    exact three_mono (subset_union_right.trans (add hi)) ((hb i).2.2 h)

end IntervalGains

namespace IntervalGains

/-! ## Adding a cut without knowing the discarded intervals -/

variable {C : Cuts} {P : Pool} {H : List I} {x : I} {i : ℕ}

theorem oldCell {m : Mark} {j : ℕ} (h : Cell (m :: C) j x) :
    Cell C (r C x.lo) x ∧ j = r C x.lo + bit m x.lo := by
  have := mono C x.valid.le
  have := bit_mono m x.valid.le
  unfold Cell at *
  simp only [r] at h
  omega

theorem aligned {m : Mark} {j : ℕ} {y : I} (a : Cell (m :: C) j x) (b : Cell (m :: C) j y) :
    r C x.lo = r C y.lo := by
  obtain ⟨_, ha⟩ := oldCell a
  obtain ⟨_, hb⟩ := oldCell b
  rcases le_total x.lo y.lo with h|h
  · have := mono C h; have := bit_mono m h; omega
  · have := mono C h; have := bit_mono m h; omega

theorem addOld (g : Good C P H) (hx : ∀ j z, z ∈ H → Cell C j z → Cell C j x →
    ¬ Left z x ∧ ¬ Left x z) : Good C (insert x P) (H ++ [x]) where
  sub := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ (g.sub _ h)
  cover := by
    intro j z hz cz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h|rfl
    · obtain ⟨⟨a, ha, u⟩, b, hb, v⟩ := g.cover j z h cz
      exact ⟨⟨a, mem_insert_of_mem ha, u⟩, b, mem_insert_of_mem hb, v⟩
    · exact selfCover (mem_insert_self ..) cz
  meet := by
    intro j z w hz hw cz cw
    simp only [List.mem_append, List.mem_singleton] at hz hw
    rcases hz with h|rfl <;> rcases hw with k|rfl
    · exact g.meet j _ _ h k cz cw
    · exact (hx j _ h cz cw).1
    · exact (hx j _ k cw cz).2
    · exact noSelf _
  full := by
    intro _ j hj
    by_cases he : H = []
    · have := g.zero he
      subst C
      simp only [List.length_nil, Nat.le_zero] at hj
      subst j
      exact ⟨x, by simp, rfl, rfl⟩
    · obtain ⟨y, hy, cy⟩ := g.full he j hj
      exact ⟨y, List.mem_append_left _ hy, cy⟩
  zero := by simp

structure Split (C : Cuts) (P : Pool) (x : I) (i : ℕ) (m : Mark) : Prop where
  src : m.1 ∈ P
  atX : Cell C i x
  both : ∃ u ∈ insert x P, ∃ v ∈ insert x P, Cell C i u ∧ Cell C i v ∧
    Cell (m :: C) i u ∧ Cell (m :: C) (i+1) v
  retain : ∀ H, Good C P H → ∀ j z, z ∈ H → Cell C i z → Cell (m :: C) j z →
    ¬ Cell (m :: C) j x ∧ Cover (m :: C) (insert x P) j z

variable {m : Mark}

theorem Split.other (s : Split C P x i m) {k : ℕ} {y : I} (h : Cell C k y) (hk : k ≠ i) :
    Cell (m :: C) (if k < i then k else k+1) y := by
  obtain ⟨u, _, v, _, cu, cv, du, dv⟩ := s.both
  have hl := du.1
  have hr := dv.2
  simp only [r, cu.1, cv.2] at hl hr
  unfold Cell
  simp only [r, h.1, h.2]
  have mb := bit_mono m y.valid.le
  split
  · have e : y.hi < u.lo := earlier C (by rwa [h.2, cu.1])
    have := bit_mono m e.le; omega
  · have e : v.hi < y.lo := earlier C (by rw [h.1, cv.2]; omega)
    have := bit_mono m e.le
    have := bit_le m y.lo; have := bit_le m y.hi; omega

theorem Split.up (s : Split C P x i m) (g : Good C P H) :
    Good (m :: C) (insert x P) (H ++ [x]) := by
  have sub : ∀ z ∈ insert x P, z ∈ H ++ [x] := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · simp
    · exact List.mem_append_left _ (g.sub _ h)
  have apart : ∀ j z, z ∈ H → Cell (m :: C) j z → ¬ Cell (m :: C) j x := by
    intro j z hz cz cx
    have ez := (aligned cz cx).trans s.atX.1
    exact (s.retain H g j z hz (ez ▸ (oldCell cz).1) cz).1 cx
  refine ⟨sub, ?_, ?_, ?_, by simp⟩
  · intro j z hz cz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h|rfl
    · have ck := (oldCell cz).1
      by_cases he : r C z.lo = i
      · exact (s.retain H g j z h (he ▸ ck) cz).2
      · have ej := ((s.other ck he).1.symm.trans cz.1)
        obtain ⟨⟨a, ha, ca, ea⟩, b, hb, cb, lb⟩ := g.cover _ z h ck
        exact ⟨⟨a, mem_insert_of_mem ha, ej ▸ s.other ca he, ea⟩,
          b, mem_insert_of_mem hb, ej ▸ s.other cb he, lb⟩
    · exact selfCover (mem_insert_self ..) cz
  · intro j z w hz hw cz cw
    simp only [List.mem_append, List.mem_singleton] at hz hw
    rcases hz with h|rfl <;> rcases hw with k|rfl
    · exact g.meet _ _ _ h k (oldCell cz).1 ((aligned cw cz) ▸ (oldCell cw).1)
    · exact (apart j _ h cz cw).elim
    · exact (apart j _ k cw cz).elim
    · exact noSelf _
  · intro _ j hj
    obtain ⟨u, hu, v, hv, _, _, cu, cv⟩ := s.both
    have ne : H ≠ [] := List.ne_nil_of_mem (g.sub _ s.src)
    simp only [List.length_cons] at hj
    by_cases h : j < i
    · obtain ⟨y, hy, cy⟩ := g.full ne j (by have := bound C x.lo; have := s.atX.1; omega)
      exact ⟨y, List.mem_append_left _ hy, by simpa [h] using s.other cy (by omega)⟩
    by_cases e : j = i
    · exact ⟨u, sub _ hu, e.symm ▸ cu⟩
    by_cases f : j = i + 1
    · exact ⟨v, sub _ hv, f.symm ▸ cv⟩
    obtain ⟨y, hy, cy⟩ := g.full ne (j-1) (by omega)
    have t := s.other cy (by omega)
    rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)] at t
    exact ⟨y, List.mem_append_left _ hy, t⟩

-- Cut at the old minimum end, never at a new, arbitrary interior point.
-- An old interval surviving intact on that side has exactly that end.
theorem cutAfter {w : I} (cx : Cell C i x) (hw : w ∈ P) (cw : Cell C i w)
    (h : Left w x) (best : ∀ y ∈ P, Cell C i y → w.hi ≤ y.hi) :
    Split C P x i (w,true) := by
  have moved : Cell ((w,true)::C) (i+1) x := by
    simp [Cell, r, cx.1, cx.2, bit, show w.hi < x.lo from h, lt_trans h x.valid]
  have hold : ∀ y, Cell C i y → y.hi ≤ w.hi → Cell ((w,true)::C) i y := by
    intro y cy e
    simp [Cell, r, cy.1, cy.2, bit, not_lt.mpr e, not_lt.mpr (y.valid.le.trans e)]
  refine ⟨hw, cx, ⟨w, mem_insert_of_mem hw, x, mem_insert_self .., cw, cx, hold w cw le_rfl, moved⟩, ?_⟩
  intro T g j z hz cz dz
  have ha := not_lt.mp (g.meet i w z (g.sub _ hw) hz cw cz)
  have eq : i = j := by simpa [r, cz.1, bit, not_lt.mpr ha] using dz.1
  subst j
  have le : z.hi ≤ w.hi := by
    by_contra! f
    have := dz.2; simp [r, cz.2, bit, f] at this
  obtain ⟨a, pa, ca, ea⟩ := (g.cover i z hz cz).1
  have e := le_antisymm ea.1 (le.trans (best a pa ca))
  have q := hold a ca (ea.1.trans le)
  exact ⟨fun c => by have := c.1; have := moved.1; omega,
    ⟨a, mem_insert_of_mem pa, q, ea⟩, a, mem_insert_of_mem pa, q, ea.2 e, fun _ => ea.1⟩

theorem cutBefore {w : I} (cx : Cell C i x) (hw : w ∈ P) (cw : Cell C i w)
    (h : Left x w) (best : ∀ y ∈ P, Cell C i y → y.lo ≤ w.lo) :
    Split C P x i (w,false) := by
  have moved : Cell ((w,false)::C) i x := by
    simp [Cell, r, cx.1, cx.2, bit, not_le.mpr h, not_le.mpr (lt_trans x.valid h)]
  have hold : ∀ y, Cell C i y → w.lo ≤ y.lo → Cell ((w,false)::C) (i+1) y := by
    intro y cy e
    simp [Cell, r, cy.1, cy.2, bit, e, e.trans y.valid.le]
  refine ⟨hw, cx, ⟨x, mem_insert_self .., w, mem_insert_of_mem hw, cx, cw, moved, hold w cw le_rfl⟩, ?_⟩
  intro T g j z hz cz dz
  have ha := not_lt.mp (g.meet i z w hz (g.sub _ hw) cz cw)
  have eq : i+1 = j := by simpa [r, cz.2, bit, ha] using dz.2
  subst j
  have le : w.lo ≤ z.lo := by
    by_contra f
    have := dz.1; simp [r, cz.1, bit, f] at this
  obtain ⟨a, pa, ca, la⟩ := (g.cover i z hz cz).2
  have e := le_antisymm ((best a pa ca).trans le) la.1
  have q := hold a ca (le.trans la.1)
  exact ⟨fun c => by have := c.1; have := moved.1; omega,
    ⟨a, mem_insert_of_mem pa, q, la.2 e, fun _ => la.1⟩, a, mem_insert_of_mem pa, q, la⟩

structure Next (C D : Cuts) (P : Pool) (x : I) : Prop where
  step : D = C ∨ ∃ m : Mark, m.1 ∈ P ∧ D = m :: C
  valid : ∀ H, Good C P H → Good D (insert x P) (H ++ [x])

theorem canStep (C : Cuts) (P : Pool) (x : I) : ∃ D, Next C D P x := by
  by_cases joint : ∃ i w, w ∈ P ∧ Cell C i w ∧ Cell C i x ∧ (Left w x ∨ Left x w)
  · obtain ⟨i, w, hw, cw, cx, h⟩ := joint
    obtain ⟨a, pa, b, pb, e⟩ := extremes (P.filter (Cell C i)) ⟨w, mem_filter.mpr ⟨hw,cw⟩⟩
    have ee := e w (mem_filter.mpr ⟨hw,cw⟩)
    obtain ⟨ha, ca⟩ := mem_filter.mp pa
    obtain ⟨hb, cb⟩ := mem_filter.mp pb
    rcases h with h|h
    · have s := cutAfter cx ha ca (lt_of_le_of_lt ee.1.1 h)
        (fun y hy cy => (e y (mem_filter.mpr ⟨hy,cy⟩)).1.1)
      exact ⟨_, Or.inr ⟨_, s.src, rfl⟩, fun _ g => s.up g⟩
    · have s := cutBefore cx hb cb (lt_of_lt_of_le h ee.2.1)
        (fun y hy cy => (e y (mem_filter.mpr ⟨hy,cy⟩)).2.1)
      exact ⟨_, Or.inr ⟨_, s.src, rfl⟩, fun _ g => s.up g⟩
  · refine ⟨C, Or.inl rfl, fun H g => addOld g ?_⟩
    intro j z hz cz cx
    obtain ⟨⟨a, ha, ca, ea⟩, b, hb, cb, lb⟩ := g.cover j z hz cz
    exact ⟨fun h => joint ⟨j, a, ha, ca, cx, Or.inl (lt_of_le_of_lt ea.1 h)⟩,
      fun h => joint ⟨j, b, hb, cb, cx, Or.inr (lt_of_lt_of_le h lb.1)⟩⟩

end IntervalGains

namespace IntervalGains

/-! ## Streaming invariant and persistence of the local gain -/

structure Desk where
  C : Cuts
  P : Pool

def push (s : Desk) (x : I) : Desk :=
  let D := (canStep s.C s.P x).choose
  ⟨D, (canTrim D (insert x s.P)).choose⟩

theorem next (s : Desk) (x : I) : Next s.C (push s x).C s.P x := (canStep s.C s.P x).choose_spec

theorem trim (s : Desk) (x : I) : Trim (push s x).C (insert x s.P) (push s x).P :=
  (canTrim _ _).choose_spec

def run (H : List I) : Desk := H.foldl push ⟨[],∅⟩

@[simp] theorem snoc (H : List I) (x : I) : run (H ++ [x]) = push (run H) x := by
  simp [run]

theorem good (H : List I) : Good (run H).C (run H).P H := by
  induction H using List.reverseRecOn with
  | nil => exact ⟨by simp [run], by simp, by simp, by simp, by simp [run]⟩
  | append_singleton H x ih =>
    rw [snoc]
    exact (trim _ _).good ((next _ _).valid H ih)

theorem size (H : List I) : (run H).P.card ≤ 5 * ((run H).C.length + 1) := by
  induction H using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton H x _ => rw [snoc]; exact (trim _ _).size

variable {C D : Cuts} {P : Pool} {a c d e g : I} {i : ℕ}

-- Refinement never reduces the number of cuts between two coordinates.
def Refines (C D : Cuts) : Prop := ∀ p q : ℚ, p ≤ q → r C q + r D p ≤ r C p + r D q

theorem refine_step (s : Desk) (x : I) : Refines s.C (push s x).C := by
  intro p q h
  rcases (next s x).step with h' | ⟨m,_,h'⟩
  · rw [h']; omega
  · rw [h', r, r]
    have := bit_mono m h; omega

theorem Refines.old (f : Refines C D) (h : Cell D i a) : Cell C (r C a.lo) a := by
  have := f _ _ a.valid.le; have := mono C a.valid.le
  unfold Cell at *; omega

theorem Refines.strict (f : Refines C D) {p q : ℚ} (h : r C p < r C q) : r D p < r D q := by
  have := f p q (le_of_not_gt fun t => (not_le_of_gt h) (mono C t.le)); omega

structure Frame (C : Cuts) (i : ℕ) (a c e g : I) : Prop where
  fst : Cell C i a
  snd : Cell C (i+1) c
  thd : Cell C (i+2) e
  last : Cell C (i+3) g

structure Anchors (H : List I) (a c e g : I) : Prop where
  first : a ∈ H
  second : c ∈ H
  third : e ∈ H
  fourth : g ∈ H

theorem Anchors.append {H : List I} (h : Anchors H a c e g) (T : List I) :
    Anchors (H ++ T) a c e g :=
  ⟨List.mem_append_left _ h.first, List.mem_append_left _ h.second,
    List.mem_append_left _ h.third, List.mem_append_left _ h.fourth⟩

theorem diff {H : List I} (ok : Good C P H) {x y : I} (hx : x ∈ H) (hy : y ∈ H)
    (xy : Left x y) (cx : Cell C (r C x.lo) x) (cy : Cell C (r C y.lo) y) :
    r C x.lo < r C y.lo := by
  have h := mono C (le_trans x.valid.le (le_of_lt xy))
  exact lt_of_le_of_ne h fun t => ok.meet _ x y hx hy (t ▸ cx) cy xy

theorem Frame.old {H : List I} (s : Frame D i a c e g) (f : Refines C D)
    (ok : Good C P H) (m : Anchors H a c e g) : Frame C (r C a.lo) a c e g := by
  have ca := f.old s.fst
  have cc := f.old s.snd
  have ce := f.old s.thd
  have cg := f.old s.last
  have ac := diff ok m.first m.second (earlier D (by rw [s.fst.2,s.snd.1]; omega)) ca cc
  have te := diff ok m.second m.third (earlier D (by rw [s.snd.2,s.thd.1]; omega)) cc ce
  have eg := diff ok m.third m.fourth (earlier D (by rw [s.thd.2,s.last.1]; omega)) ce cg
  have gap := f a.lo g.lo (le_of_not_gt fun h => by have := mono C h.le; omega)
  rw [s.fst.1,s.last.1] at gap
  exact ⟨ca, by rwa [show r C a.lo + 1 = r C c.lo by omega],
    by rwa [show r C a.lo + 2 = r C e.lo by omega], by rwa [show r C a.lo + 3 = r C g.lo by omega]⟩

theorem changeWindow (s : Frame D i a c e g) (f : Refines C D)
    (t : Frame C (r C a.lo) a c e g) (w : Three C P (r C a.lo + 1)) : Three D P (i+1) := by
  obtain ⟨x,hx,y,hy,z,hz,h,k,b,q⟩ := w
  have left := f.strict (p := a.lo) (q := x.lo) (by omega)
  have right := f.strict (p := z.hi) (q := g.lo) (by rw [t.last.1]; omega)
  rw [s.fst.1] at left; rw [s.last.1] at right
  exact ⟨x,hx,y,hy,z,hz,h,k,by omega,by omega⟩

def Late (H : List I) (a c d e g : I) : Prop :=
  ∃ S T, H = S ++ [d] ++ T ∧ Anchors S a c e g

-- If the four anchors occupy consecutive cells and precede the middle
-- arrival, all three separating cuts were already present at that arrival.
theorem gain {H : List I} (arrival : Late H a c d e g) (cd : Left c d) (de : Left d e)
    (frame : Frame (run H).C i a c e g) : Three (run H).C (run H).P (i+1) := by
  obtain ⟨S,T,rfl,marks⟩ := arrival
  induction T using List.reverseRecOn generalizing i with
  | nil =>
    rw [List.append_nil, snoc] at frame ⊢
    have f := refine_step (run S) d
    have t := frame.old f (good S) marks
    obtain ⟨x,hx,cx,ex⟩ := ((good S).cover _ _ marks.second t.snd).1
    obtain ⟨z,hz,cz,lz⟩ := ((good S).cover _ _ marks.third t.thd).2
    apply (trim (run S) d).three
    apply changeWindow frame f t
    exact ⟨x, mem_insert_of_mem hx, d, mem_insert_self .., z, mem_insert_of_mem hz,
      lt_of_le_of_lt ex.1 cd, lt_of_lt_of_le de lz.1, cx.1.ge, cz.2.le⟩
  | append_singleton T x ih =>
    rw [← List.append_assoc, snoc] at frame ⊢
    have f := refine_step (run (S ++ [d] ++ T)) x
    have t := frame.old f (good _) ((marks.append [d]).append T)
    apply (trim _ _).three
    exact three_mono (subset_insert ..) (changeWindow frame f t (ih t))

end IntervalGains

namespace IntervalGains

/-! ## Packing numbers and the potential -/

variable {P : Pool} {C : Cuts} {H : List I} {i j : ℕ} {x y : I}

def Pack (P : Pool) (l : List I) : Prop := (∀ a ∈ l, a ∈ P) ∧ l.Pairwise Left

theorem distinct {l : List I} (h : l.Pairwise Left) : l.Nodup :=
  h.imp (R := Left) (S := fun x y => x ≠ y) (by intro a b g t; subst b; exact noSelf _ g)

theorem existsBest (P : Pool) : ∃ l, Pack P l ∧ ∀ t, Pack P t → t.length ≤ l.length := by
  let M := fun n : ℕ => ∃ l, Pack P l ∧ l.length = n
  have h : M 0 := ⟨[], by simp [Pack], rfl⟩
  obtain ⟨l, hl, eq⟩ := Nat.findGreatest_spec (P := M) (Nat.zero_le P.card) h
  refine ⟨l, hl, fun t ht => ?_⟩
  rw [eq]
  have le := (distinct ht.2).length_le_of_subset (l₂ := P.toList)
    (fun a ha => mem_toList.mpr (ht.1 a ha))
  rw [length_toList] at le
  exact Nat.le_findGreatest le ⟨t,ht,rfl⟩

def best (P : Pool) : List I := (existsBest P).choose

theorem pack (P : Pool) : Pack P (best P) := (existsBest P).choose_spec.1

theorem best_le {t : List I} (h : Pack P t) : t.length ≤ (best P).length :=
  (existsBest P).choose_spec.2 t h

def prefixPool (C : Cuts) (P : Pool) (i : ℕ) := P.filter fun a => r C a.hi < i

def F (C : Cuts) (P : Pool) (i : ℕ) := (best (prefixPool C P i)).length

theorem lastF (C : Cuts) (P : Pool) : F C P (C.length + 1) = (best P).length := by
  have h : prefixPool C P (C.length+1) = P :=
    filter_true_of_mem fun x _ => Nat.lt_succ_of_le (bound C x.hi)
  rw [F,h]

theorem extendF (t : List I) (p : Pack P t) (seg : ∀ x ∈ t, i ≤ r C x.lo ∧ r C x.hi < j)
    (ij : i ≤ j) : F C P i + t.length ≤ F C P j := by
  let l := best (prefixPool C P i)
  have hl : Pack (prefixPool C P i) l := pack _
  have h : Pack (prefixPool C P j) (l ++ t) := by
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨pa, ea⟩ := mem_filter.mp (hl.1 a ha)
        exact mem_filter.mpr ⟨pa, ea.trans_le ij⟩
      · exact mem_filter.mpr ⟨p.1 _ ha,(seg _ ha).2⟩
    · refine List.pairwise_append.mpr ⟨hl.2, p.2, ?_⟩
      intro a ha b hb
      exact earlier C (((mem_filter.mp (hl.1 _ ha)).2).trans_le (seg _ hb).1)
  simpa only [List.length_append, l, F] using best_le h

theorem fullStep (g : Good C P H) (ne : H ≠ []) (hi : i ≤ C.length) :
    F C P i + 1 ≤ F C P (i+1) := by
  obtain ⟨a, ha, ca⟩ := g.full ne i hi
  obtain ⟨b, hb, cb, _⟩ := (g.cover i a ha ca).1
  refine extendF [b] (by simp [Pack,hb]) ?_ (by omega)
  simpa using And.intro cb.1.ge (Nat.lt_succ_of_le cb.2.le)

theorem stepF (g : Good C P H) (ne : H ≠ []) (h : i ≤ j) (hj : j ≤ C.length + 1) :
    F C P i + j ≤ F C P j + i := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have := ih (by omega)
    have := fullStep (i:=j) g ne (by omega)
    omega

theorem threeF (t : Three C P i) : F C P i + 3 ≤ F C P (i+2) := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,u,v⟩ := t
  have h1 := mono C a.valid.le; have h2 := mono C b.valid.le; have h3 := mono C c.valid.le
  have h4 := mono C (show a.hi < b.lo from ab).le
  have h5 := mono C (show b.hi < c.lo from bc).le
  refine extendF [a,b,c] (by simp [Pack,ha,hb,hc,ab,bc,ab.trans bc]) ?_ (by omega)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

theorem enough (g : Good C P H) (ne : H ≠ []) : C.length+1 ≤ (best P).length := by
  have h := stepF (i:=0) (j:=C.length+1) g ne (by omega) le_rfl
  rw [lastF] at h; omega

def slot (C : Cuts) (x : I) := r C x.lo + r C x.hi

def score (C : Cuts) (P : Pool) (x : I) := F C P (r C x.lo) + r C x.hi

theorem slot_lt (g : Good C P H) (hx : x ∈ H) (hy : y ∈ H) (l : Left x y) :
    slot C x < slot C y := by
  have := mono C x.valid.le
  have := mono C y.valid.le
  have := mono C (show x.hi < y.lo from l).le
  unfold slot
  by_contra! bad
  exact g.meet (r C x.lo) _ _ hx hy ⟨rfl,by omega⟩ ⟨by omega,by omega⟩ l

theorem score_bounds (g : Good C P H) (hx : x ∈ H) (hy : y ∈ H) (l : Left x y) :
    score C P x < score C P y ∧ score C P x + slot C y ≤ score C P y + slot C x := by
  have ne := List.ne_nil_of_mem hx
  have le := mono C (lt_trans x.valid (show x.hi < y.lo from l)).le
  have := stepF g ne le ((bound C y.lo).trans (Nat.le_succ _))
  have h := slot_lt g hx hy l
  unfold score; unfold slot at *; omega

theorem score_hi (g : Good C P H) (ne : H ≠ []) (x : I) :
    score C P x + 2 ≤ 2 * (best P).length := by
  have h := stepF (j:=C.length+1) g ne ((bound C x.lo).trans (Nat.le_succ _)) le_rfl
  rw [lastF] at h
  have := bound C x.lo; have := bound C x.hi; have := enough g ne
  unfold score; omega

end IntervalGains

namespace IntervalGains

/-! ## Twelve consecutive members of a fixed packing

If the score takes twelve consecutive values, so does the slot. The first
and the sixth slot have opposite parity. Starting at the even one we see
four consecutive internal cells interleaved with three crossing intervals.
Either possible central crossing must therefore be tested.
-/

variable {C : Cuts} {H : List I} {k a i j : ℕ} {f : ℕ → I}

theorem tightLeft {x y : I} (h : Left x y) (e : slot C x = 2*i) (v : slot C y = 2*i+1) :
    Cell C i x := by
  have := mono C x.valid.le; have := mono C y.valid.le
  have := mono C (show x.hi < y.lo from h).le
  unfold Cell; unfold slot at *; omega

theorem tightRight {x y : I} (h : Left x y) (e : slot C y = 2*i) (v : slot C x + 1 = 2*i) :
    Cell C i y := by
  have := mono C x.valid.le; have := mono C y.valid.le
  have := mono C (show x.hi < y.lo from h).le
  unfold Cell; unfold slot at *; omega

def W (H : List I) (f : ℕ → I) (i : ℕ) := score (run H).C (run H).P (f i)
def V (H : List I) (f : ℕ → I) (i : ℕ) := slot (run H).C (f i)

structure Row (H : List I) (f : ℕ → I) (k : ℕ) : Prop where
  mem : ∀ i < k, f i ∈ H
  inc : ∀ i j, i < j → j < k → Left (f i) (f j)

theorem Row.wv (s : Row H f k) (ij : i < j) (jk : j < k) :
    W H f i < W H f j ∧ W H f i + V H f j ≤ W H f j + V H f i :=
  score_bounds (good _) (s.mem i (ij.trans jk)) (s.mem j jk) (s.inc i j ij jk)

theorem slope {z : ℕ → ℕ} (m : ∀ i j, i < j → j < k → z i < z j)
    (ij : i ≤ j) (jk : j < k) : z i + j ≤ z j + i := by
  induction j, ij using Nat.le_induction with
  | base => omega
  | succ j _ ih => have := ih (by omega); have := m j (j+1) (by omega) jk; omega

theorem Row.w (s : Row H f k) (ij : i ≤ j) (jk : j < k) : W H f i + j ≤ W H f j + i :=
  slope (fun _ _ h h' => (s.wv h h').1) ij jk

theorem Row.v (s : Row H f k) (ij : i ≤ j) (jk : j < k) : V H f i + j ≤ V H f j + i :=
  slope (fun u v h h' => slot_lt (good H) (s.mem u (h.trans h')) (s.mem v h')
    (s.inc u v h h')) ij jk

def LastOfFive (H : List I) (f : ℕ → I) (a : ℕ) :=
  Late H (f a) (f (a+2)) (f (a+3)) (f (a+4)) (f (a+6))

theorem seven (s : Row H f k) (h : a+6 < k) (late : LastOfFive H f a)
    (eq : ∀ j ≤ 6, V H f (a+j) = 2*i+j) : W H f a + 7 ≤ W H f (a+6) := by
  have t0 := eq 0 (by decide); have t1 := eq 1 (by decide)
  have t2 := eq 2 (by decide); have t3 := eq 3 (by decide)
  have t4 := eq 4 (by decide); have t5 := eq 5 (by decide); have t6 := eq 6 (by decide)
  unfold V at *
  have frame : Frame (run H).C i (f a) (f (a+2)) (f (a+4)) (f (a+6)) :=
    ⟨tightLeft (s.inc a (a+1) (by omega) (by omega)) t0 t1,
      tightLeft (s.inc (a+2) (a+3) (by omega) (by omega)) (by omega) (by omega),
      tightLeft (s.inc (a+4) (a+5) (by omega) (by omega)) (by omega) (by omega),
      tightRight (s.inc (a+5) (a+6) (by omega) h) (by omega) (by omega)⟩
  have t := gain late (s.inc _ _ (by omega) (by omega)) (s.inc _ _ (by omega) (by omega)) frame
  have ne := List.ne_nil_of_mem (s.mem _ h)
  have len : i+3 ≤ (run H).C.length := frame.last.1 ▸ bound (run H).C (f (a+6)).lo
  have left := fullStep (i:=i) (good H) ne (by omega)
  have right := threeF t
  rw [show i+1+2 = i+3 by rfl] at right
  unfold W score
  rw [frame.fst.1, frame.fst.2, frame.last.1, frame.last.2]
  omega

theorem twelve (s : Row H f k) (h : a+11 < k) (late₀ : LastOfFive H f a)
    (late₅ : LastOfFive H f (a+5)) : W H f a + 12 ≤ W H f (a+11) := by
  by_contra! bad
  have b := (s.wv (i:=a) (by omega) h).2
  have tight : ∀ j ≤ 11, V H f (a+j) = V H f a + j := by
    intro j hj
    have := s.v (i:=a) (j:=a+j) (by omega) (by omega)
    have := s.v (i:=a+j) (by omega) h
    omega
  by_cases e : V H f a % 2 = 0
  · have g := seven (i:=V H f a/2) s (a:=a) (by omega) late₀
      (by intro j hj; rw [tight j (by omega)]; omega)
    have := s.w (i:=a+6) (by omega) h
    omega
  · have g := seven (i:=(V H f a+5)/2) s (a:=a+5) (by omega) late₅
      (by intro j hj; rw [Nat.add_assoc, tight (5+j) (by omega)]; omega)
    rw [show a+5+6 = a+11 by rfl] at g
    have := s.w (i:=a) (j:=a+5) (by omega) (by omega)
    omega

-- Account for all full blocks and the possibly empty suffix, without losing an endpoint.
theorem charge (s : Row H f k) (pos : 0 < k) (b : ℕ → ℕ)
    (pay : ∀ t < k/12, W H f (12*t) + 11 + b t ≤ W H f (12*t+11)) :
    k + 1 + (∑ t ∈ range (k/12), b t) ≤ 2 * (best (run H).P).length := by
  have many : ∀ t ≤ k/12, ∀ j, 12*t ≤ j+1 → j < k →
      j + (∑ u ∈ range t, b u) ≤ W H f j := by
    intro t
    induction t with
    | zero =>
      intro _ j _ hj
      have := s.w (i:=0) (by omega) hj
      simp; omega
    | succ t ih =>
      intro ht j hj hk
      have prev := ih (by omega) (12*t) (by omega) (by omega)
      have last := s.w (i:=12*t+11) (by omega) hk
      have gainB := pay t (by omega)
      rw [sum_range_succ]
      omega
  have h := many _ le_rfl (k-1) (by omega) (by omega)
  have v := score_hi (good H) (List.ne_nil_of_mem (s.mem 0 pos)) (f (k-1))
  unfold W at h; omega

end IntervalGains

namespace IntervalGains

/-! ## Uniform order: ranking input labels by time -/

variable {n : ℕ}
abbrev Times (n : ℕ) := Equiv.Perm (Fin n)

theorem swap_mem {B : Finset (Fin n)} {a u x : Fin n} (ha : a ∈ B) (hu : u ∈ B) (hx : x ∈ B) :
    Equiv.swap a u x ∈ B := by
  by_cases h : x = a
  · rw [h, Equiv.swap_apply_left]; exact hu
  by_cases k : x = u
  · rw [k, Equiv.swap_apply_right]; exact ha
  rw [Equiv.swap_apply_of_ne_of_ne h k]; exact hx

theorem putLast {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B) (π : Times n) :
    ∃ u ∈ B, ∀ x ∈ B, x ≠ a → (π * Equiv.swap a u) x < (π * Equiv.swap a u) a := by
  obtain ⟨u,hu,h⟩ := B.exists_max_image π ⟨a,ha⟩
  refine ⟨u,hu,fun x hx e => lt_of_le_of_ne ?_ (fun eq => e ((π * Equiv.swap a u).injective eq))⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact h _ (swap_mem ha hu hx)

-- Fix an optimal ordered row of distinct input labels, not arrival positions.
structure Chosen (A : Fin n → I) (p : ℕ → Fin n) (k : ℕ) : Prop where
  inc : ∀ i j, i < j → j < k → Left (A (p i)) (A (p j))

theorem Chosen.ne {A : Fin n → I} {p : ℕ → Fin n} {k : ℕ} (s : Chosen A p k)
    {i j : ℕ} (ij : i < j) (jk : j < k) : p i ≠ p j := by
  intro he; have h := s.inc _ _ ij jk; rw [he] at h; exact noSelf _ h

theorem arr_mem (A : Fin n → I) (σ : Times n) (u : Fin n) : A u ∈ arrival A σ :=
  List.mem_map.mpr ⟨σ.symm u,List.mem_finRange _,by simp⟩

theorem time_get (A : Fin n → I) (π : Times n) (u : Fin n)
    (h : (π u).val < (arrival A π.symm).length) : (arrival A π.symm)[(π u).val] = A u := by
  unfold arrival at *
  rw [List.getElem_map, List.getElem_finRange]
  exact congrArg A (π.symm_apply_apply u)

theorem time_lt (A : Fin n → I) (π : Times n) (u : Fin n) :
    (π u).val < (arrival A π.symm).length := by simp [arrival]

theorem time_mem (A : Fin n → I) (π : Times n) (u v : Fin n) (h : π u < π v) :
    A u ∈ (arrival A π.symm).take (π v).val := by
  have a : (π u).val < ((arrival A π.symm).take (π v).val).length := by
    rw [List.length_take]; exact lt_min h (time_lt A π u)
  have hh := List.getElem_mem a
  rw [List.getElem_take, time_get] at hh; exact hh

theorem late (A : Fin n → I) (π : Times n) (a c d e g : Fin n) (ha : π a < π d)
    (hc : π c < π d) (he : π e < π d) (hg : π g < π d) :
    Late (arrival A π.symm) (A a) (A c) (A d) (A e) (A g) := by
  let H := arrival A π.symm
  refine ⟨H.take (π d).val, H.drop ((π d).val+1), ?_, time_mem A π _ _ ha,
    time_mem A π _ _ hc, time_mem A π _ _ he, time_mem A π _ _ hg⟩
  rw [List.append_assoc, List.singleton_append, ← time_get A π d (time_lt _ _ _)]
  exact (congrArg (H.take (π d).val ++ ·) (List.getElem_cons_drop (time_lt A π d)) |>.trans
    (List.take_append_drop _ H)).symm

end IntervalGains

namespace IntervalGains

/-! ## Two disjoint groups of five

Force position 3 to be the latest of {0,2,3,4,6}, and position 8 the latest
of {5,7,8,9,11}. The two swaps act on disjoint labels. Each fixed pair of
swaps preserves uniform measure, hence we gain with probability at least 1/25.
-/

variable {n : ℕ}

def Latest (B : Finset (Fin n)) (a : Fin n) (π : Times n) := ∀ x ∈ B, x ≠ a → π x < π a

def win (B D : Finset (Fin n)) (a b : Fin n) (π : Times n) : ℕ :=
  if Latest B a π ∧ Latest D b π then 1 else 0

theorem twoSwaps {B D : Finset (Fin n)} {a b : Fin n} (ha : a ∈ B) (hb : b ∈ D)
    (sep : Disjoint B D) (π : Times n) :
    ∃ u ∈ B, ∃ v ∈ D, win B D a b (π * Equiv.swap a u * Equiv.swap b v) = 1 := by
  obtain ⟨u,hu,first⟩ := putLast ha π
  obtain ⟨v,hv,second⟩ := putLast hb (π * Equiv.swap a u)
  have keep (x : Fin n) (hx : x ∈ B) : Equiv.swap b v x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => disjoint_left.mp sep hx (e.symm ▸ hb))
      (fun e => disjoint_left.mp sep hx (e.symm ▸ hv))
  refine ⟨u,hu,v,hv,?_⟩
  have t : Latest B a (π * Equiv.swap a u * Equiv.swap b v) := by
    intro x hx ne
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply (π * _),keep x hx,keep a ha]
    exact first x hx ne
  exact ite_eq_left (show Latest B a _ ∧ Latest D b _ from ⟨t,second⟩)

theorem winMass {B D : Finset (Fin n)} {a b : Fin n} (ha : a ∈ B) (hb : b ∈ D)
    (sep : Disjoint B D) (hB : B.card ≤ 5) (hD : D.card ≤ 5) :
    Fintype.card (Times n) ≤ 25 * ∑ π, win B D a b π := by
  let z := fun (π : Times n) (u v : Fin n) => win B D a b (π * Equiv.swap a u * Equiv.swap b v)
  have each (π : Times n) : 1 ≤ ∑ u ∈ B, ∑ v ∈ D, z π u v := by
    obtain ⟨u,hu,v,hv,h⟩ := twoSwaps ha hb sep π
    calc
      1 = z π u v := h.symm
      _ ≤ ∑ w ∈ D, z π u w := single_le_sum (f:=fun w => z π u w) (fun _ _ => Nat.zero_le _) hv
      _ ≤ _ := single_le_sum (f:=fun u => ∑ v ∈ D, z π u v) (fun _ _ => Nat.zero_le _) hu
  have shift (u v : Fin n) : (∑ π, z π u v) = ∑ π, win B D a b π :=
    Equiv.sum_comp ((Equiv.mulRight (Equiv.swap a u)).trans (Equiv.mulRight (Equiv.swap b v))) (win B D a b)
  calc
    _ = ∑ _π : Times n, (1 : ℕ) := by simp
    _ ≤ ∑ π : Times n, ∑ u ∈ B, ∑ v ∈ D, z π u v := sum_le_sum fun π _ => each π
    _ = ∑ u ∈ B, ∑ v ∈ D, ∑ π, z π u v := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ = B.card * D.card * ∑ π, win B D a b π := by simp only [shift, sum_const, smul_eq_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hB hD)

def roles : Finset ℕ := {0,2,3,4,6}

def group (p : ℕ → Fin n) (a : ℕ) := roles.image fun j => p (a+j)

theorem groupCard (p : ℕ → Fin n) (a : ℕ) : (group p a).card ≤ 5 :=
  card_image_le.trans (by decide : roles.card ≤ 5)

theorem inGroup (p : ℕ → Fin n) (a : ℕ) {j : ℕ} (h : j ∈ roles) : p (a+j) ∈ group p a :=
  mem_image.mpr ⟨j,h,rfl⟩

theorem separate {A : Fin n → I} {p : ℕ → Fin n} {k a : ℕ} (s : Chosen A p k)
    (h : a+11 < k) : Disjoint (group p a) (group p (a+5)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  have r : ∀ i ∈ roles, i ≤ 6 ∧ i ≠ 5 ∧ i ≠ 1 := by
    intro u hu; simp [roles] at hu; omega
  have := r i hi; have := r j hj
  rcases lt_or_gt_of_ne (show a+5+j ≠ a+i by omega) with t|t
  · exact s.ne t (by omega) e
  · exact s.ne t (by omega) e.symm

def prize (p : ℕ → Fin n) (t : ℕ) :=
  win (group p (12*t)) (group p (12*t+5)) (p (12*t+3)) (p (12*t+5+3))

theorem prize_mass {A : Fin n → I} {p : ℕ → Fin n} {k : ℕ} (s : Chosen A p k)
    (t : ℕ) (ht : t < k/12) : Fintype.card (Times n) ≤ 25 * ∑ π, prize p t π := by
  exact winMass (inGroup p _ (by decide : 3 ∈ roles)) (inGroup p _ (by decide : 3 ∈ roles))
    (separate s (by omega)) (groupCard ..) (groupCard ..)

theorem useGroup {A : Fin n → I} {p : ℕ → Fin n} {k a : ℕ} (s : Chosen A p k)
    (endpt : a+6 < k) (π : Times n) (h : Latest (group p a) (p (a+3)) π) :
    LastOfFive (arrival A π.symm) (A ∘ p) a := by
  apply late
  · exact h _ (inGroup p a (by decide : 0 ∈ roles)) (s.ne (by omega) (by omega))
  · exact h _ (inGroup p a (by decide : 2 ∈ roles)) (s.ne (by omega) (by omega))
  · exact h _ (inGroup p a (by decide : 4 ∈ roles)) (Ne.symm (s.ne (by omega) (by omega)))
  · exact h _ (inGroup p a (by decide : 6 ∈ roles)) (Ne.symm (s.ne (by omega) (by omega)))

theorem credit {A : Fin n → I} {p : ℕ → Fin n} {k : ℕ} (s : Chosen A p k) (π : Times n)
    (t : ℕ) (ht : t < k/12) :
    W (arrival A π.symm) (A ∘ p) (12*t) + 11 + prize p t π ≤
      W (arrival A π.symm) (A ∘ p) (12*t+11) := by
  have row : Row (arrival A π.symm) (A ∘ p) k := ⟨fun _ _ => arr_mem _ _ _, s.inc⟩
  unfold prize win
  split
  next h => exact twelve row (by omega) (useGroup s (by omega) π h.1) (useGroup s (by omega) π h.2)
  next =>
    have := row.w (i:=12*t) (j:=12*t+11) (by omega) (by omega)
    omega

end IntervalGains

namespace IntervalGains

/-! ## Interfacing with the exact catalog optimum -/

variable {n : ℕ}

def Ind (A : Fin n → I) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint' (A i) (A j)

theorem opt_eq (A : Fin n → I) : opt A = (univ.filter (Ind A)).sup card := by
  unfold opt Ind
  congr

theorem opt_sub (A : Fin n → I) (S : Finset (Fin n)) (h : Ind A S) : S.card ≤ opt A := by
  rw [opt_eq]; exact le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem opt_pos (A : Fin n → I) (hn : 1 ≤ n) : 0 < opt A := by
  have h := opt_sub A {⟨0,hn⟩} (by simp [Ind])
  rw [card_singleton] at h; exact h

theorem chooseOpt (A : Fin n → I) (hn : 1 ≤ n) : ∃ p, Chosen A p (opt A) := by
  have ne : (univ.filter (Ind A)).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Ind]⟩⟩
  obtain ⟨S,hS,hk⟩ := exists_mem_eq_sup _ ne card
  rw [← opt_eq] at hk
  have sep := (mem_filter.mp hS).2
  let cmp := fun i j => decide ((A i).lo ≤ (A j).lo)
  let L := S.toList.mergeSort cmp
  have le : L.Pairwise (fun i j => (A i).lo ≤ (A j).lo) := by
    have h := List.pairwise_mergeSort (le:=cmp)
      (by simp only [cmp,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) S.toList
    simpa only [cmp,decide_eq_true_eq] using h
  have pm : L.Perm S.toList := List.mergeSort_perm _ _
  have len : L.length = opt A := by rw [pm.length_eq, length_toList, hk]
  have nd := List.nodup_iff_pairwise_ne.mp (pm.nodup_iff.mpr S.nodup_toList)
  refine ⟨fun i => if h : i < L.length then L[i] else ⟨0,hn⟩, ?_⟩
  constructor
  intro i j hij hj
  have hi' : i < L.length := by omega
  have hj' : j < L.length := by omega
  simp only [hi',hj',↓reduceDIte]
  have h₁ := List.pairwise_iff_getElem.mp le i j hi' hj' hij
  have h₂ := List.pairwise_iff_getElem.mp nd i j hi' hj' hij
  rcases sep _ (mem_toList.mp (pm.mem_iff.mp (List.getElem_mem hi'))) _
    (mem_toList.mp (pm.mem_iff.mp (List.getElem_mem hj'))) h₂ with h|h
  · exact h
  · exact (not_lt_of_ge (h₁.trans (A L[j]).valid.le) h).elim

theorem pack_le_opt {P : Pool} (A : Fin n → I) (hn : 1 ≤ n)
    (hp : ∀ x ∈ P, ∃ u, A u = x) : (best P).length ≤ opt A := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let l := best P
  let p := Function.invFun A
  have eq : ∀ x ∈ l, A (p x) = x := fun x hx => Function.invFun_eq (hp x ((pack P).1 x hx))
  have nd := (distinct (pack P).2).map_on (f:=p) (fun x hx y hy e =>
    (eq x hx).symm.trans ((congrArg A e).trans (eq y hy)))
  have sp : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Disjoint' x y := by
    have go : ∀ L : List I, L.Pairwise Left → ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint' x y := by
      intro L h
      induction L with
      | nil => simp
      | cons z t ih =>
        obtain ⟨u,v⟩ := List.pairwise_cons.mp h
        intro x hx y hy ne
        rcases List.mem_cons.mp hx with rfl|h₁ <;> rcases List.mem_cons.mp hy with rfl|h₂
        · exact (ne rfl).elim
        · exact Or.inl (u _ h₂)
        · exact Or.inr (u _ h₁)
        · exact ih v x h₁ y h₂ ne
    exact go l (pack P).2
  have pr : Ind A (l.map p).toFinset := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    rw [eq x hx,eq y hy]; exact sp x hx y hy (fun t => ne (congrArg p t))
  have h := opt_sub _ _ pr
  rwa [List.toFinset_card_of_nodup nd,List.length_map] at h

/-! ## A legal finite memory encoding. Every cut costs an interval and a bit. -/

def store (s : Desk) : State :=
  (s.C.map Prod.fst ++ s.P.toList, s.C.map fun m => m.2.toNat)

def read (s : State) : Desk :=
  ⟨(s.1.zip s.2).map (fun p => (p.1,decide (p.2 = 1))), (s.1.drop s.2.length).toFinset⟩

theorem decode (s : Desk) : read (store s) = s := by
  rcases s with ⟨C,P⟩
  have z : (((C.map Prod.fst ++ P.toList).zip (C.map fun m => m.2.toNat)).map
      fun p => (p.1,decide (p.2 = 1))) = C := by
    induction C with
    | nil => simp
    | cons m C ih => rcases m with ⟨w,_|_⟩ <;> simp [ih]
  have d : (C.map Prod.fst ++ P.toList).drop (C.map fun m => m.2.toNat).length = P.toList := by
    rw [List.length_map, ← List.length_map (f:=Prod.fst) (as:=C), List.drop_left]
  simp only [read,store,z,d,toList_toFinset]

theorem read_mem {x : I} {s : State} (h : x ∈ (read s).P) : x ∈ s.1 :=
  List.mem_of_mem_drop (List.mem_toFinset.mp h)

theorem mark_mem {m : Mark} {s : State} (h : m ∈ (read s).C) : m.1 ∈ s.1 := by
  obtain ⟨⟨x,b⟩,hx,rfl⟩ := List.mem_map.mp h; exact (List.of_mem_zip hx).1

def update (s : State) (x : I) : State := store (push (read s) x)

theorem legal (s : State) (x y : I) (h : y ∈ (update s x).1) : y ∈ s.1 ∨ y = x := by
  rcases List.mem_append.mp h with a|a
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp a
    left
    rcases (next (read s) x).step with e|⟨w, hw, e⟩
    · rw [e] at hm; exact mark_mem hm
    · rw [e] at hm
      rcases List.mem_cons.mp hm with rfl|h'
      · exact read_mem hw
      · exact mark_mem h'
  · rcases mem_insert.mp ((trim (read s) x).sub (mem_toList.mp a)) with rfl|hy
    · exact Or.inr rfl
    · exact Or.inl (read_mem hy)

def alg : Streamer where
  step s x := [(1,update s x)]
  out s := best (read s).P
  step_nonneg := by simp
  step_sum := by simp
  step_stored := by
    intro s x z hz; obtain rfl := List.mem_singleton.mp hz; exact legal s x
  out_stored := fun s y hy => read_mem ((pack (read s).P).1 y hy)
  out_nodup := fun s => distinct (pack (read s).P).2
  out_disjoint := fun s => (pack (read s).P).2.imp (R:=Left) (S:=Disjoint') (fun h => Or.inl h)

theorem updating (H : List I) (x : I) : update (store (run H)) x = store (run (H ++ [x])) := by
  rw [snoc,update,decode]

theorem expected (H T : List I) : expectedOut alg (store (run H)) T =
    ((best (run (H ++ T)).P).length : ℝ) := by
  induction T generalizing H with
  | nil => simp [expectedOut,alg,decode]
  | cons x T ih =>
    rw [expectedOut]
    change 1 * expectedOut alg (update (store (run H)) x) T + 0 = _
    rw [one_mul,add_zero,updating,ih,List.append_assoc,List.singleton_append]

theorem empty : store (run []) = ([],[]) := by simp [store,run]

theorem space (A : Fin n → I) (hn : 1 ≤ n) (H T : List I)
    (allIn : ∀ x ∈ H ++ T, ∃ u, A u = x) :
    SpaceBounded alg (7 * opt A) ((n+1)^1) (store (run H)) T := by
  induction T generalizing H with
  | _ =>
    have total : (store (run H)).1.length + (store (run H)).2.length ≤ 7 * opt A := by
      by_cases z : H = []
      · subst H; simp [empty]
      have sz := size H
      have en := enough (good H) z
      have pk := pack_le_opt (P:=(run H).P) A hn
        (fun x hx => allIn x (List.mem_append_left _ ((good H).sub x hx)))
      simp only [store,List.length_append,List.length_map,length_toList]; omega
    have words : ∀ w ∈ (store (run H)).2, w < (n+1)^1 := by
      intro w hw
      obtain ⟨⟨a,_|_⟩,_,rfl⟩ := List.mem_map.mp hw <;> simp; omega
    rw [SpaceBounded]
    first
    | exact ⟨total,words⟩
    | rename_i x T ih
      refine ⟨total, words, ?_⟩
      intro z hz _
      obtain rfl := List.mem_singleton.mp hz
      change SpaceBounded alg _ _ (update (store (run H)) x) T
      rw [updating]
      apply ih
      rwa [List.append_assoc,List.singleton_append]

end IntervalGains

namespace IntervalGains

/-! ## Sum the per-run inequalities before dividing -/

variable {n : ℕ}

def count (A : Fin n → I) (π : Times n) := (best (run (arrival A π.symm)).P).length

theorem total (A : Fin n → I) (hn : 1 ≤ n) :
    301 * opt A * Fintype.card (Times n) ≤ 600 * ∑ π, count A π := by
  obtain ⟨p,h⟩ := chooseOpt A hn
  let k := opt A
  let N := Fintype.card (Times n)
  have one (π : Times n) : k+1 + (∑ t ∈ range (k/12), prize p t π) ≤ 2 * count A π := by
    exact charge (f:=A ∘ p) (H:=arrival A π.symm) ⟨fun _ _ => arr_mem _ _ _,h.inc⟩
      (opt_pos A hn) (fun t => prize p t π) (credit h π)
  have ub : N * (k+1) + (∑ π, ∑ t ∈ range (k/12), prize p t π) ≤ 2 * ∑ π, count A π := by
    have := sum_le_sum (s:=univ) (fun π _ => one π)
    rwa [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at this
  have lb : k/12 * N ≤ 25 * (∑ π, ∑ t ∈ range (k/12), prize p t π) := by
    rw [sum_comm,mul_sum]
    calc
      _ = ∑ _t ∈ range (k/12), N := by simp
      _ ≤ _ := sum_le_sum (fun t ht => prize_mass h t (mem_range.mp ht))
  have rem : k * N ≤ 12 * (k/12 * N) + 11 * N := by
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change 301 * k * N ≤ _
  rw [mul_assoc]
  rw [Nat.mul_comm N, Nat.add_mul,one_mul] at ub
  omega

theorem estimate (A : Fin n → I) (hn : 1 ≤ n) :
    (1/2 + 1/600) * (opt A : ℝ) ≤
      (∑ π : Times n, expectedOut alg ([],[]) (arrival A π)) / (Fintype.card (Times n) : ℝ) := by
  have expect (π : Times n) : expectedOut alg ([],[]) (arrival A π.symm) = (count A π : ℝ) := by
    rw [← empty,expected,List.nil_append]; rfl
  have eq : (∑ π : Times n, expectedOut alg ([],[]) (arrival A π)) =
      ((∑ π, count A π : ℕ) : ℝ) := by
    rw [← Equiv.sum_comp (Equiv.inv (Times n)) (fun π => expectedOut alg ([],[]) (arrival A π)),
      Nat.cast_sum]
    exact sum_congr rfl fun π _ => expect π
  rw [eq, le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (Times n))]
  have h : (301:ℝ) * opt A * Fintype.card (Times n) ≤ 600 * ((∑ π, count A π : ℕ) : ℝ) := by
    exact_mod_cast total A hn
  linarith only [h]

end IntervalGains

open IntervalGains

theorem BR.solution : Boundless.Problems.Curated.RandomOrderIntervalSelectionBeatHalf.Goal := by
  refine ⟨1/600, 7, 1, alg, by positivity, ?_⟩
  intro n hn A
  refine ⟨?_, estimate A hn⟩
  intro π
  rw [← empty]
  apply space A hn
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨π i,rfl⟩
