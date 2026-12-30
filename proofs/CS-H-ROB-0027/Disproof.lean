import Boundless.Problems.Curated.StringGraphCopNumber
import Mathlib.Analysis.Convex.PathConnected

namespace SGC

open Boundless.Problems.Curated.StringGraphCopNumber
open unitInterval

def toR (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

noncomputable def chain (x : ℕ × ℕ) : List (ℕ × ℕ) → (y : ℝ × ℝ) × Path (toR x) y
  | [] => ⟨toR x, Path.refl _⟩
  | z :: l => ⟨(chain z l).1, (Path.segment (toR x) (toR z)).trans (chain z l).2⟩

def pairs : List (ℕ × ℕ) → List ((ℕ × ℕ) × (ℕ × ℕ))
  | a :: b :: l => (a, b) :: pairs (b :: l)
  | _ => []

theorem chain_cons_range (x z : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    Set.range (chain x (z :: l)).2 = segment ℝ (toR x) (toR z) ∪ Set.range (chain z l).2 := by
  change Set.range ((Path.segment (toR x) (toR z)).trans (chain z l).2) = _
  rw [Path.trans_range, Path.range_segment]

theorem range_sub : ∀ (l : List (ℕ × ℕ)) (x z : ℕ × ℕ) (q : ℝ × ℝ),
    q ∈ Set.range (chain x (z :: l)).2 →
      ∃ p ∈ pairs (x :: z :: l), q ∈ segment ℝ (toR p.1) (toR p.2)
  | [], x, z, q, hq => by
      rw [chain_cons_range] at hq
      refine ⟨(x, z), by simp [pairs], ?_⟩
      rcases hq with hq | hq
      · exact hq
      · obtain ⟨s, rfl⟩ := hq
        change (Path.refl (toR z) : Path (toR z) (toR z)) s ∈ segment ℝ (toR x) (toR z)
        rw [Path.refl_apply]
        exact right_mem_segment ℝ _ _
  | w :: l, x, z, q, hq => by
      rw [chain_cons_range] at hq
      rcases hq with hq | hq
      · exact ⟨(x, z), by simp [pairs], hq⟩
      · obtain ⟨p, hp, hq⟩ := range_sub l z w q hq
        refine ⟨p, ?_, hq⟩
        show p ∈ (x, z) :: pairs (z :: w :: l)
        exact List.mem_cons_of_mem _ hp

theorem mem_range : ∀ (l : List (ℕ × ℕ)) (x p : ℕ × ℕ), p ∈ x :: l →
    toR p ∈ Set.range (chain x l).2
  | [], x, p, hp => by
      rw [List.mem_singleton.mp hp]
      exact ⟨0, (chain x []).2.source⟩
  | z :: l, x, p, hp => by
      rw [chain_cons_range]
      rcases List.mem_cons.mp hp with h | h
      · subst h
        left; exact left_mem_segment ℝ _ _
      · right; exact mem_range l z p h

theorem seg_fst {a b q : ℝ × ℝ} (h : q ∈ segment ℝ a b) :
    (q.1 ≤ a.1 ∨ q.1 ≤ b.1) ∧ (a.1 ≤ q.1 ∨ b.1 ≤ q.1) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  rcases le_total a.1 b.1 with h | h
  · have := mul_nonneg hs (sub_nonneg.2 h)
    have := mul_nonneg ht (sub_nonneg.2 h)
    constructor
    · right; nlinarith
    · left; nlinarith
  · have := mul_nonneg hs (sub_nonneg.2 h)
    have := mul_nonneg ht (sub_nonneg.2 h)
    constructor
    · left; nlinarith
    · right; nlinarith

theorem seg_snd {a b q : ℝ × ℝ} (h : q ∈ segment ℝ a b) :
    (q.2 ≤ a.2 ∨ q.2 ≤ b.2) ∧ (a.2 ≤ q.2 ∨ b.2 ≤ q.2) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  rcases le_total a.2 b.2 with h | h
  · have := mul_nonneg hs (sub_nonneg.2 h)
    have := mul_nonneg ht (sub_nonneg.2 h)
    constructor
    · right; nlinarith
    · left; nlinarith
  · have := mul_nonneg hs (sub_nonneg.2 h)
    have := mul_nonneg ht (sub_nonneg.2 h)
    constructor
    · left; nlinarith
    · right; nlinarith

/-- `[a,b]` lies strictly on one side of an axis-parallel line, `[c,d]` on the other. -/
def sepB (a b c d : ℕ × ℕ) : Bool :=
  (decide (a.1 < c.1) && decide (a.1 < d.1) && decide (b.1 < c.1) && decide (b.1 < d.1)) ||
  (decide (c.1 < a.1) && decide (d.1 < a.1) && decide (c.1 < b.1) && decide (d.1 < b.1)) ||
  (decide (a.2 < c.2) && decide (a.2 < d.2) && decide (b.2 < c.2) && decide (b.2 < d.2)) ||
  (decide (c.2 < a.2) && decide (d.2 < a.2) && decide (c.2 < b.2) && decide (d.2 < b.2))

theorem sep_x {a b c d : ℕ × ℕ} {q : ℝ × ℝ}
    (h : a.1 < c.1 ∧ a.1 < d.1 ∧ b.1 < c.1 ∧ b.1 < d.1)
    (h1 : q ∈ segment ℝ (toR a) (toR b)) (h2 : q ∈ segment ℝ (toR c) (toR d)) : False := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  have f1 : ((a.1 : ℕ) : ℝ) < c.1 := by exact_mod_cast e1
  have f2 : ((a.1 : ℕ) : ℝ) < d.1 := by exact_mod_cast e2
  have f3 : ((b.1 : ℕ) : ℝ) < c.1 := by exact_mod_cast e3
  have f4 : ((b.1 : ℕ) : ℝ) < d.1 := by exact_mod_cast e4
  have x1 := (seg_fst h1).1
  have x2 := (seg_fst h2).2
  simp only [toR] at x1 x2
  rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> linarith

theorem sep_y {a b c d : ℕ × ℕ} {q : ℝ × ℝ}
    (h : a.2 < c.2 ∧ a.2 < d.2 ∧ b.2 < c.2 ∧ b.2 < d.2)
    (h1 : q ∈ segment ℝ (toR a) (toR b)) (h2 : q ∈ segment ℝ (toR c) (toR d)) : False := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  have f1 : ((a.2 : ℕ) : ℝ) < c.2 := by exact_mod_cast e1
  have f2 : ((a.2 : ℕ) : ℝ) < d.2 := by exact_mod_cast e2
  have f3 : ((b.2 : ℕ) : ℝ) < c.2 := by exact_mod_cast e3
  have f4 : ((b.2 : ℕ) : ℝ) < d.2 := by exact_mod_cast e4
  have x1 := (seg_snd h1).1
  have x2 := (seg_snd h2).2
  simp only [toR] at x1 x2
  rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;> linarith

theorem sep_sound {a b c d : ℕ × ℕ} {q : ℝ × ℝ} (hs : sepB a b c d = true)
    (h1 : q ∈ segment ℝ (toR a) (toR b)) (h2 : q ∈ segment ℝ (toR c) (toR d)) : False := by
  unfold sepB at hs
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact sep_x ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩ h1 h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact sep_x ⟨hs.1.1.1, hs.1.2, hs.1.1.2, hs.2⟩ h2 h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact sep_y ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩ h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact sep_y ⟨hs.1.1.1, hs.1.2, hs.1.1.2, hs.2⟩ h2 h1

def disjB (l1 l2 : List (ℕ × ℕ)) : Bool :=
  (pairs l1).all fun p => (pairs l2).all fun p' => sepB p.1 p.2 p'.1 p'.2

def commonB (l1 l2 : List (ℕ × ℕ)) : Bool :=
  l1.any fun p => l2.any fun p' => decide (p = p')

noncomputable def curveOf : List (ℕ × ℕ) → C(I, ℝ × ℝ)
  | [] => ContinuousMap.const _ 0
  | x :: l => (chain x l).2.toContinuousMap

theorem curveOf_mem (l : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ l) :
    ∃ s, curveOf l s = toR p := by
  cases l with
  | nil => simp at hp
  | cons x l =>
      obtain ⟨s, hs⟩ := mem_range l x p hp
      exact ⟨s, hs⟩

theorem curveOf_sub (l : List (ℕ × ℕ)) (hl : 2 ≤ l.length) (s : I) :
    ∃ p ∈ pairs l, curveOf l s ∈ segment ℝ (toR p.1) (toR p.2) := by
  match l, hl with
  | x :: z :: r, _ => exact range_sub r x z _ ⟨s, rfl⟩

theorem common_sound (l1 l2 : List (ℕ × ℕ)) (h : commonB l1 l2 = true) :
    ∃ s t, curveOf l1 s = curveOf l2 t := by
  simp only [commonB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, p', hp', rfl⟩ := h
  obtain ⟨s, hs⟩ := curveOf_mem l1 p hp
  obtain ⟨t, ht⟩ := curveOf_mem l2 p hp'
  exact ⟨s, t, hs.trans ht.symm⟩

theorem disj_sound (l1 l2 : List (ℕ × ℕ)) (h1 : 2 ≤ l1.length) (h2 : 2 ≤ l2.length)
    (h : disjB l1 l2 = true) (s t : I) : curveOf l1 s ≠ curveOf l2 t := by
  intro heq
  obtain ⟨p, hp, hs⟩ := curveOf_sub l1 h1 s
  obtain ⟨p', hp', ht⟩ := curveOf_sub l2 h2 t
  simp only [disjB, List.all_eq_true] at h
  rw [heq] at hs
  exact sep_sound (h p hp p' hp') hs ht

def nbrsData : List (List ℕ) :=
  [[1, 2, 3, 4],
   [0, 5, 6, 7],
   [0, 8, 9, 10],
   [0, 11, 12, 13],
   [0, 14, 15, 16],
   [1, 17, 18, 19],
   [1, 9, 20, 21],
   [1, 22, 23, 24],
   [2, 17, 25, 26],
   [2, 6, 27, 28],
   [2, 29, 30, 31],
   [3, 17, 20, 22],
   [3, 18, 32, 33],
   [3, 16, 19, 34],
   [4, 17, 27, 29],
   [4, 25, 35, 36],
   [4, 13, 26, 37],
   [5, 8, 11, 14],
   [5, 12, 25, 37],
   [5, 13, 24, 38],
   [6, 11, 32, 39],
   [6, 29, 40, 41],
   [7, 11, 28, 29],
   [7, 32, 42, 43],
   [7, 19, 33, 39],
   [8, 15, 18, 34],
   [8, 16, 31, 44],
   [9, 14, 35, 45],
   [9, 22, 42, 46],
   [10, 14, 21, 22],
   [10, 35, 40, 47],
   [10, 26, 36, 45],
   [12, 20, 23, 38],
   [12, 24, 48, 49],
   [13, 25, 50, 51],
   [15, 27, 30, 44],
   [15, 31, 51, 52],
   [16, 18, 49, 53],
   [19, 32, 50, 54],
   [20, 24, 41, 55],
   [21, 30, 42, 56],
   [21, 39, 43, 46],
   [23, 28, 40, 55],
   [23, 41, 54, 57],
   [26, 35, 53, 58],
   [27, 31, 46, 56],
   [28, 41, 45, 47],
   [30, 46, 57, 58],
   [33, 50, 55, 57],
   [33, 37, 51, 54],
   [34, 38, 48, 53],
   [34, 36, 49, 58],
   [36, 53, 56, 57],
   [37, 44, 50, 52],
   [38, 43, 49, 59],
   [39, 42, 48, 59],
   [40, 45, 52, 59],
   [43, 47, 48, 52],
   [44, 47, 51, 59],
   [54, 55, 56, 58]]

def curveData : List (List (ℕ × ℕ)) :=
  [[(30, 44), (30, 42), (29, 42), (29, 37), (27, 37), (27, 34), (26, 34)],
   [(27, 44), (27, 42), (29, 42), (29, 41), (33, 41), (33, 42), (35, 42)],
   [(24, 39), (24, 37), (27, 37), (27, 35), (32, 35), (32, 33), (34, 33)],
   [(30, 44), (30, 46), (31, 46), (31, 51), (32, 51), (32, 54)],
   [(26, 34), (26, 32), (24, 32), (24, 25), (17, 25), (17, 27), (9, 27)],
   [(27, 44), (27, 46), (26, 46), (26, 53), (26, 55), (29, 55)],
   [(34, 43), (34, 41), (33, 41), (33, 38), (34, 38), (34, 37), (36, 37)],
   [(35, 42), (37, 42), (37, 44), (39, 44), (39, 45), (40, 45)],
   [(24, 39), (24, 40), (21, 40), (21, 41), (12, 41), (12, 35), (7, 35)],
   [(31, 32), (31, 35), (32, 35), (32, 38), (34, 38), (36, 38)],
   [(34, 33), (34, 32), (35, 32), (35, 29), (39, 29), (39, 26), (41, 26)],
   [(28, 46), (31, 46), (31, 45), (34, 45), (36, 45), (36, 43)],
   [(29, 52), (29, 51), (32, 51), (37, 51), (39, 51)],
   [(32, 54), (32, 58), (32, 67), (31, 67), (31, 70), (23, 70)],
   [(23, 36), (23, 32), (24, 32), (24, 30), (31, 30), (31, 31), (33, 31)],
   [(14, 33), (14, 25), (17, 25), (17, 15), (31, 15), (39, 15)],
   [(9, 27), (9, 29), (2, 29), (2, 73), (16, 73), (16, 70), (23, 70)],
   [(28, 46), (26, 46), (26, 40), (21, 40), (21, 36), (23, 36)],
   [(29, 52), (29, 53), (26, 53), (26, 57), (17, 57), (17, 65)],
   [(29, 55), (29, 58), (32, 58), (32, 55), (39, 55), (39, 53), (40, 53)],
   [(34, 43), (34, 45), (34, 47), (37, 47), (39, 47)],
   [(36, 37), (36, 36), (37, 36), (41, 36), (43, 36), (43, 37)],
   [(36, 43), (36, 42), (37, 42), (37, 39), (38, 39), (38, 37)],
   [(38, 45), (38, 44), (39, 44), (39, 42), (42, 42), (43, 42)],
   [(40, 45), (40, 47), (41, 47), (41, 51), (42, 51), (42, 53), (40, 53)],
   [(14, 33), (14, 41), (12, 41), (12, 57), (17, 57), (17, 62), (24, 62)],
   [(7, 35), (7, 29), (2, 29), (2, 2), (39, 2), (39, 8), (43, 8)],
   [(31, 32), (31, 30), (31, 24), (35, 24), (39, 24)],
   [(36, 38), (36, 39), (38, 39), (41, 39), (41, 38), (42, 38)],
   [(33, 31), (33, 32), (35, 32), (35, 36), (37, 36), (37, 37), (38, 37)],
   [(37, 26), (37, 29), (39, 29), (39, 32), (43, 32), (43, 33), (45, 33)],
   [(41, 26), (41, 24), (43, 24), (43, 15), (48, 15), (48, 8), (43, 8)],
   [(38, 45), (38, 47), (37, 47), (37, 51), (37, 53), (38, 53)],
   [(39, 51), (42, 51), (47, 51), (47, 52), (50, 52)],
   [(24, 62), (24, 67), (31, 67), (48, 67), (48, 62), (55, 62)],
   [(37, 26), (37, 24), (35, 24), (35, 15), (31, 15), (31, 8), (35, 8)],
   [(39, 15), (48, 15), (48, 25), (62, 25), (62, 33), (64, 33)],
   [(17, 65), (17, 73), (16, 73), (62, 73), (62, 65)],
   [(38, 53), (38, 55), (39, 55), (39, 58), (46, 58), (46, 55), (49, 55)],
   [(39, 47), (41, 47), (41, 45), (44, 45), (44, 43), (45, 43)],
   [(41, 37), (41, 36), (41, 32), (43, 32), (43, 31), (45, 31)],
   [(43, 37), (43, 38), (44, 38), (44, 41), (45, 41), (45, 43)],
   [(41, 37), (41, 39), (41, 42), (42, 42), (42, 43), (43, 43)],
   [(43, 42), (43, 41), (45, 41), (45, 42), (49, 42), (49, 44), (51, 44)],
   [(35, 8), (35, 2), (39, 2), (76, 2), (76, 29), (76, 35), (72, 35)],
   [(39, 24), (43, 24), (43, 30), (48, 30), (48, 32), (47, 32)],
   [(42, 38), (44, 38), (44, 35), (47, 35), (47, 32)],
   [(45, 33), (45, 35), (47, 35), (47, 37), (51, 37), (51, 39), (54, 39)],
   [(46, 54), (46, 51), (47, 51), (47, 46), (48, 46), (48, 44)],
   [(62, 65), (62, 57), (62, 53), (53, 53), (53, 52), (50, 52)],
   [(55, 70), (55, 67), (48, 67), (48, 58), (46, 58), (46, 54)],
   [(55, 62), (55, 57), (62, 57), (62, 41), (67, 41), (67, 33), (64, 33)],
   [(69, 27), (69, 25), (62, 25), (62, 32), (54, 32), (54, 34), (53, 34)],
   [(55, 70), (55, 73), (62, 73), (76, 73), (76, 29), (76, 27), (69, 27)],
   [(49, 55), (49, 53), (53, 53), (53, 46), (53, 44), (51, 44)],
   [(43, 43), (43, 45), (44, 45), (44, 46), (48, 46), (50, 46)],
   [(45, 31), (45, 30), (48, 30), (48, 32), (54, 32), (54, 36), (56, 36)],
   [(48, 44), (48, 42), (49, 42), (49, 37), (51, 37), (51, 34), (53, 34)],
   [(72, 35), (72, 41), (67, 41), (67, 40), (57, 40), (57, 39), (54, 39)],
   [(50, 46), (53, 46), (53, 40), (57, 40), (57, 36), (56, 36)]]

def nbrsN (i : ℕ) : List ℕ := nbrsData.getD i []

def cv (i : ℕ) : List (ℕ × ℕ) := curveData.getD i []

def memB (j : ℕ) (l : List ℕ) : Bool := l.any fun k => decide (k = j)

def domB (c a : ℕ) : Bool := decide (c = a) || memB a (nbrsN c)

def geomOK : Bool :=
  (List.range 60).all fun i => decide (2 ≤ (cv i).length) && (List.range 60).all fun j =>
    decide (i = j) || ((!memB j (nbrsN i) || commonB (cv i) (cv j)) &&
      (memB j (nbrsN i) || disjB (cv i) (cv j)))

def combOK : Bool :=
  (List.range 60).all fun v =>
    decide ((nbrsN v).length = 4) && decide (nbrsN v).Nodup &&
    (nbrsN v).all (fun a => decide (a < 60) && decide (a ≠ v) && memB v (nbrsN a)) &&
    (decide (v = 0) || (nbrsN v).any (fun u => decide (u < v))) &&
    (List.range 60).all (fun c => decide (c = v) ||
      (nbrsN v).all (fun a => (nbrsN v).all (fun b => !(domB c a && domB c b) || decide (a = b))))

theorem geomOK_eq : geomOK = true := by decide +kernel

theorem combOK_eq : combOK = true := by decide +kernel

theorem memB_iff (j : ℕ) (l : List ℕ) : memB j l = true ↔ j ∈ l := by
  simp [memB]

theorem domB_iff (c a : ℕ) : domB c a = true ↔ (c = a ∨ a ∈ nbrsN c) := by
  simp [domB, memB_iff]

theorem comb_v (v : ℕ) (hv : v < 60) :
    (nbrsN v).length = 4 ∧ (nbrsN v).Nodup ∧
    (∀ a ∈ nbrsN v, a < 60 ∧ a ≠ v ∧ v ∈ nbrsN a) ∧
    (v = 0 ∨ ∃ u ∈ nbrsN v, u < v) ∧
    (∀ c < 60, c ≠ v → ∀ a ∈ nbrsN v, ∀ b ∈ nbrsN v,
      (c = a ∨ a ∈ nbrsN c) → (c = b ∨ b ∈ nbrsN c) → a = b) := by
  have h := combOK_eq
  simp only [combOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.any_eq_true, memB_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h v hv
  refine ⟨h1, h2, fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨⟨x, y⟩, z⟩ := h3 a ha
    exact ⟨x, y, z⟩
  · rcases h4 with h4 | ⟨u, hu, hu'⟩
    · exact Or.inl h4
    · exact Or.inr ⟨u, hu, hu'⟩
  · intro c hc hcv a ha b hb hca hcb
    rcases h5 c hc with h5 | h5
    · exact absurd h5 hcv
    · have h6 := h5 a ha b hb
      rw [(domB_iff c a).mpr hca, (domB_iff c b).mpr hcb] at h6
      simpa using h6


section
variable {n : ℕ} (G : SimpleGraph (Fin n))

def Safe (C : Fin 3 → Fin n) (w : Fin n) : Prop := ∀ i, ¬ (C i = w ∨ G.Adj (C i) w)

open Classical in
noncomputable def nextPos (r : Fin n) (C : Fin 3 → Fin n) : Fin n :=
  if h : ∃ w, G.Adj r w ∧ Safe G C w then h.choose else r

open Classical in
noncomputable def startPos (v0 : Fin n) (C : Fin 3 → Fin n) : Fin n :=
  if h : ∃ w, Safe G C w then h.choose else v0

noncomputable def robber (v0 : Fin n) : List (Fin 3 → Fin n) → Fin n
  | [] => v0
  | [C] => startPos G v0 C
  | C :: D :: l => nextPos G (robber v0 (D :: l)) C

theorem hist_fst_cons (sC : CopStrategy (Fin n) 3) (sR : RobberStrategy (Fin n) 3) (t : ℕ) :
    ∃ C l, (hist sC sR t).1 = C :: l := by
  cases t with
  | zero => exact ⟨_, _, rfl⟩
  | succ t => exact ⟨_, _, rfl⟩

theorem robberAt_succ (v0 : Fin n) (sC : CopStrategy (Fin n) 3) (t : ℕ) :
    robberAt sC (robber G v0) (t + 1) =
      nextPos G (robberAt sC (robber G v0) t) (copsAt sC (robber G v0) (t + 1)) := by
  obtain ⟨C, l, h⟩ := hist_fst_cons sC (robber G v0) t
  have e1 : (hist sC (robber G v0) (t + 1)).1 =
      copsAt sC (robber G v0) (t + 1) :: (hist sC (robber G v0) t).1 := rfl
  unfold robberAt
  rw [e1, h]
  rfl

theorem robberAt_zero (v0 : Fin n) (sC : CopStrategy (Fin n) 3) :
    robberAt sC (robber G v0) 0 = startPos G v0 (copsAt sC (robber G v0) 0) := rfl

theorem not_copsWin (v0 : Fin n)
    (hstep : ∀ (C : Fin 3 → Fin n) (v : Fin n), (∀ i, C i ≠ v) → ∃ w, G.Adj v w ∧ Safe G C w)
    (hstart : ∀ C : Fin 3 → Fin n, ∃ w, Safe G C w) : ¬ CopsWin G 3 := by
  rintro ⟨sC, h⟩
  obtain ⟨T, hcop, hwin⟩ := h (robber G v0)
  have inv : ∀ T, (∀ t < T, ∀ i, Legal G (copsAt sC (robber G v0) t i)
        (copsAt sC (robber G v0) (t + 1) i)) →
      Safe G (copsAt sC (robber G v0) T) (robberAt sC (robber G v0) T) ∧
        ∀ t < T, Legal G (robberAt sC (robber G v0) t) (robberAt sC (robber G v0) (t + 1)) := by
    intro T
    induction T with
    | zero =>
        intro _
        refine ⟨?_, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
        rw [robberAt_zero]
        have hs := hstart (copsAt sC (robber G v0) 0)
        unfold startPos
        split
        · next h' => exact h'.choose_spec
        · next h' => exact absurd hs h'
    | succ T ih =>
        intro hleg
        obtain ⟨hsafe, hrob⟩ := ih (fun t ht => hleg t (Nat.lt_succ_of_lt ht))
        have hne : ∀ i, copsAt sC (robber G v0) (T + 1) i ≠ robberAt sC (robber G v0) T := by
          intro i he
          rcases hleg T (Nat.lt_succ_self T) i with h1 | h1
          · exact hsafe i (Or.inl (h1.trans he))
          · rw [he] at h1
            exact hsafe i (Or.inr h1)
        have hex := hstep _ _ hne
        have hr : robberAt sC (robber G v0) (T + 1) = hex.choose := by
          rw [robberAt_succ]
          unfold nextPos
          split
          · rfl
          · next h' => exact absurd hex h'
        refine ⟨?_, ?_⟩
        · rw [hr]; exact hex.choose_spec.2
        · intro t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
          · exact hrob t ht
          · subst ht
            rw [hr]
            exact Or.inr hex.choose_spec.1
  obtain ⟨hsafe, hrob⟩ := inv T (fun t ht => hcop t ht.le)
  rcases hwin with ⟨i, hi | hi⟩ | ⟨t, ht, hill⟩
  · exact hsafe i (Or.inl hi)
  · rcases hcop T le_rfl i with h1 | h1
    · exact hsafe i (Or.inl (h1.trans hi))
    · rw [hi] at h1
      exact hsafe i (Or.inr h1)
  · exact hill (hrob t ht)

end


theorem ph (l : List ℕ) (hl : l.length = 4) (hnd : l.Nodup) (D : Fin 3 → ℕ → Prop)
    (hD : ∀ i x y, x ∈ l → y ∈ l → D i x → D i y → x = y) : ∃ w ∈ l, ∀ i, ¬ D i w := by
  match l, hl with
  | [a, b, c, d], _ =>
    by_contra hcon
    have hcon' : ∀ w ∈ [a, b, c, d], ∃ i, D i w := by
      intro w hw
      by_contra hn
      exact hcon ⟨w, hw, fun i hi => hn ⟨i, hi⟩⟩
    obtain ⟨ia, ha⟩ := hcon' a (by simp)
    obtain ⟨ib, hb⟩ := hcon' b (by simp)
    obtain ⟨ic, hc⟩ := hcon' c (by simp)
    obtain ⟨id, hd⟩ := hcon' d (by simp)
    have hab : a ≠ b := by intro e; subst e; simp at hnd
    have hac : a ≠ c := by intro e; subst e; simp at hnd
    have had : a ≠ d := by intro e; subst e; simp at hnd
    have hbc : b ≠ c := by intro e; subst e; simp at hnd
    have hbd : b ≠ d := by intro e; subst e; simp at hnd
    have hcd : c ≠ d := by intro e; subst e; simp at hnd
    have key : ∀ x y z w : Fin 3, x = y ∨ x = z ∨ x = w ∨ y = z ∨ y = w ∨ z = w := by decide
    rcases key ia ib ic id with h | h | h | h | h | h <;> subst h
    · exact hab (hD _ a b (by simp) (by simp) ha hb)
    · exact hac (hD _ a c (by simp) (by simp) ha hc)
    · exact had (hD _ a d (by simp) (by simp) ha hd)
    · exact hbc (hD _ b c (by simp) (by simp) hb hc)
    · exact hbd (hD _ b d (by simp) (by simp) hb hd)
    · exact hcd (hD _ c d (by simp) (by simp) hc hd)

def G60 : SimpleGraph (Fin 60) := SimpleGraph.fromRel fun i j => j.val ∈ nbrsN i.val

theorem adj_iff (i j : Fin 60) : G60.Adj i j ↔ j.val ∈ nbrsN i.val := by
  unfold G60
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ((comb_v j.val j.isLt).2.2.1 i.val h).2.2
  · intro h
    refine ⟨fun e => ?_, Or.inl h⟩
    subst e
    exact ((comb_v i.val i.isLt).2.2.1 i.val h).2.1 rfl

theorem geom_ij (i j : ℕ) (hi : i < 60) (hj : j < 60) (hij : i ≠ j) :
    2 ≤ (cv i).length ∧ (memB j (nbrsN i) = false ∨ commonB (cv i) (cv j) = true) ∧
      (memB j (nbrsN i) = true ∨ disjB (cv i) (cv j) = true) := by
  have h := geomOK_eq
  simp only [geomOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h i hi
  rcases h2 j hj with h2 | h2
  · exact absurd h2 hij
  · exact ⟨h1, h2⟩

theorem stringG : IsStringGraph G60 := by
  refine ⟨fun i => curveOf (cv i.val), fun i j hij => ?_⟩
  have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  obtain ⟨hl1, hA, hB⟩ := geom_ij i.val j.val i.isLt j.isLt hij'
  have hl2 := (geom_ij j.val i.val j.isLt i.isLt hij'.symm).1
  rw [adj_iff, ← memB_iff]
  constructor
  · intro hm
    rcases hA with hA | hA
    · rw [hm] at hA; cases hA
    · exact common_sound _ _ hA
  · intro ⟨s, t, hst⟩
    rcases hB with hB | hB
    · exact hB
    · exact absurd hst (disj_sound _ _ hl1 hl2 hB s t)

theorem conn : G60.Connected := by
  have reach : ∀ m, ∀ v : Fin 60, v.val = m → G60.Reachable 0 v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      rcases (comb_v v.val v.isLt).2.2.2.1 with h0 | ⟨u, hu, hlt⟩
      · have : v = 0 := Fin.ext h0
        rw [this]
      · have hu60 : u < 60 := ((comb_v v.val v.isLt).2.2.1 u hu).1
        have r := ih u (hv ▸ hlt) ⟨u, hu60⟩ rfl
        have hadj : G60.Adj ⟨u, hu60⟩ v := ((adj_iff _ _).mpr hu).symm
        exact r.trans hadj.reachable
  exact SimpleGraph.Connected.mk (fun a b => (reach _ a rfl).symm.trans (reach _ b rfl))

theorem hstep60 (C : Fin 3 → Fin 60) (v : Fin 60) (hC : ∀ i, C i ≠ v) :
    ∃ w, G60.Adj v w ∧ Safe G60 C w := by
  have hv := comb_v v.val v.isLt
  obtain ⟨w, hw, hD⟩ := ph (nbrsN v.val) hv.1 hv.2.1
    (fun i x => (C i).val = x ∨ x ∈ nbrsN (C i).val)
    (fun i x y hx hy h1 h2 => hv.2.2.2.2 (C i).val (C i).isLt
      (fun e => hC i (Fin.ext e)) x hx y hy h1 h2)
  have hw60 : w < 60 := (hv.2.2.1 w hw).1
  refine ⟨⟨w, hw60⟩, (adj_iff _ _).mpr hw, fun i h => hD i ?_⟩
  rcases h with h | h
  · exact Or.inl (congrArg Fin.val h)
  · exact Or.inr ((adj_iff _ _).mp h)

theorem hstart60 (C : Fin 3 → Fin 60) : ∃ w, Safe G60 C w := by
  obtain ⟨x, hx, hD⟩ := ph [0, 1, 2, 3] rfl (by decide) (fun i x => (C i).val = x)
    (fun i x y _ _ h1 h2 => h1.symm.trans h2)
  have hx4 : x < 60 := by simp at hx; omega
  obtain ⟨w, _, hw⟩ := hstep60 C ⟨x, hx4⟩ (fun i h => hD i (congrArg Fin.val h))
  exact ⟨w, hw⟩

end SGC

theorem BR.solution : ¬ Boundless.Problems.Curated.StringGraphCopNumber.Goal := by
  intro h
  exact SGC.not_copsWin SGC.G60 0 SGC.hstep60 SGC.hstart60 (h 60 SGC.G60 SGC.conn SGC.stringG)
