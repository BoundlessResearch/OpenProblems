import Boundless.Problems.Curated.CsEDb0113CanTheCiPolymatroidBoundOnTheOutputSize
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
CS-E-DB-0113, affirmative. Variables are the bits 0,...,6. Atoms are masks
31 and 103, with common mask 7. Each (x,y,b) gives h(y)-h(x) ≤ b.
The integer polymatroid has h(V)=25. For the CI bound, the 22 submodularity
rows e0,...,e21 and 19 degree rows e22,...,e40 in combine, weighted by
  1, 1, 1, 2, 2, 1, 1, 1, 1, 4, 1, 1, 1, 1, 2, 3, 1, 1, 1, 1, 1, 1;
  2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 4, 1, 1, 1, 4, 1, 1
respectively, plus the CI equality (left minus right), sum to
6 f 127 - 6 f 0 ≤ 149. Thus h(V) ≤ 149/6 < 25 under CI.

The entries of the primal rank table, indexed by mask, are
  0, 9, 10, 15, 2, 11, 12, 16, 11, 15, 16, 20, 12, 16, 17, 21
  10, 15, 15, 20, 12, 17, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21
  11, 15, 16, 20, 12, 16, 17, 21, 18, 21, 22, 25, 18, 21, 22, 25
  18, 21, 21, 24, 19, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 25
  10, 15, 15, 20, 12, 17, 17, 21, 18, 21, 21, 24, 19, 22, 22, 25
  17, 21, 20, 24, 18, 22, 21, 25, 25, 25, 25, 25, 25, 25, 25, 25
  21, 21, 21, 21, 21, 21, 21, 21, 25, 25, 25, 25, 25, 25, 25, 25
  25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25
They are packed as five-bit digits, least significant first. The kernel
checks the two rank inequalities on all 128 × 128 ordered mask pairs.
-/
open Finset Boundless.Problems.Curated.CiPolymatroidBoundStrictGap
namespace APSGap

private abbrev Bag := Finset (Fin 7)
private def bag (m : ℕ) : Bag := univ.filter (fun i => m.testBit i.val)

private lemma mem {m : ℕ} {i : Fin 7} : i ∈ bag m ↔ m.testBit i.val = true := by
  simp [bag]

private lemma join (x y : ℕ) : bag x ∪ bag y = bag (x ||| y) := by
  ext i
  simp [mem, Nat.testBit_or]

private lemma meet (x y : ℕ) : bag x ∩ bag y = bag (x &&& y) := by
  ext i
  simp [mem, Nat.testBit_and]

private lemma inject : Function.Injective (fun m : Fin 128 => bag m.val) := by
  intro x y eq
  change bag x.val = bag y.val at eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have h : (⟨i,hi⟩ : Fin 7) ∈ bag x.val ↔ (⟨i,hi⟩ : Fin 7) ∈ bag y.val := by rw [eq]
    rw [mem, mem] at h
    exact Bool.eq_iff_iff.mpr h
  · have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt u),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt u)]

private noncomputable def bags : Fin 128 ≃ Bag :=
  Equiv.ofBijective (fun m : Fin 128 => bag m.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inject, by simp⟩)

private def rank (x : ℕ) : ℕ :=
  (3679387594856609047291267423951847842212939269708556962216686289218867556594619218724455372153483435356265131465331222975399910525225209776651016688271539809199107085877865062031676255624472864 >>> (5*x)) &&& 31

private def check (x y : ℕ) : Bool :=
  decide (rank x ≤ rank (x ||| y)) &&
    decide (rank (x ||| y) + rank (x &&& y) ≤ rank x + rank y)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

private lemma every_ok {f : ℕ → Bool} {m : ℕ} (h : every f m = true) {i : ℕ} (hi : i < m) :
    f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    exact ih h.2 lt

private def row (x : ℕ) : Bool := every (check x) 128

private lemma pass : every row 128 = true := by decide +kernel

private noncomputable def witness (X : Bag) : ℝ := rank (bags.symm X).val

private lemma eval (i : ℕ) (hi : i < 128) : witness (bag i) = (rank i : ℝ) := by
  change (rank (bags.symm (bags ⟨i,hi⟩)).val : ℝ) = _
  rw [Equiv.symm_apply_apply]

private lemma enum (X : Bag) : ∃ i : ℕ, i < 128 ∧ X = bag i :=
  ⟨(bags.symm X).val, (bags.symm X).isLt, (bags.apply_symm_apply X).symm⟩

private lemma poly : IsPolymatroid 7 witness := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (∅ : Bag) = bag 0 by decide, eval 0 (by decide), show rank 0 = 0 by decide, Nat.cast_zero]
  · intro A B sub
    obtain ⟨x,hx,rfl⟩ := enum A
    obtain ⟨y,hy,rfl⟩ := enum B
    have t := every_ok (f := check x) (every_ok pass hx) hy
    rw [check, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at t
    have hw : witness (bag x ∪ bag y) = witness (bag y) := by rw [union_eq_right.mpr sub]
    rw [← hw, join, eval x hx, eval _ (Nat.or_lt_two_pow (n := 7) hx hy)]
    exact Nat.cast_le.mpr t.1
  · intro A B
    obtain ⟨x,hx,rfl⟩ := enum A
    obtain ⟨y,hy,rfl⟩ := enum B
    have t := every_ok (f := check x) (every_ok pass hx) hy
    rw [check, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at t
    rw [join, meet, eval x hx, eval y hy, eval _ (Nat.or_lt_two_pow (n := 7) hx hy),
        eval _ (Nat.and_lt_two_pow (n := 7) x hy), ← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr t.2

private def query : FullCQ 7 where
  atoms := [bag 31, bag 103]
  cover := by decide

-- Mask 7 is the common separator; 24 and 96 are the two exclusive sides.
private lemma side_step (x y : Fin 7) (e : PrimalAdj query x y) (hx : x ∈ bag 24)
    (hy : y ∉ bag 7) : y ∈ bag 24 := by
  have all : ∀ a b : Fin 7, (∃ E ∈ query.atoms, a ∈ E ∧ b ∈ E) →
      a ∈ bag 24 → b ∉ bag 7 → b ∈ bag 24 := by decide
  exact all x y e.2 hx hy

private lemma stays (x : Fin 7) (p : List (Fin 7)) (hx : x ∈ bag 24)
    (path : WalkAvoiding query (bag 7) (x :: p)) (y : Fin 7)
    (last : (x :: p).getLast? = some y) : y ∈ bag 24 := by
  induction p generalizing x with
  | nil =>
    have : x = y := Option.some.inj last
    exact this ▸ hx
  | cons z p ih =>
    rw [WalkAvoiding] at path
    have ho : z ∉ bag 7 := by
      have h := path.2.2
      cases p with
      | nil => exact h
      | cons v rest => exact h.1
    exact ih z (side_step x z path.2.1 hx ho) path.2.2 last

private theorem split_query : Separates query (bag 24) (bag 96) (bag 7) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p x y first last hx hy path
  cases p with
  | nil => cases first
  | cons z p =>
    have eq : z = x := Option.some.inj first
    subst z
    have dis : Disjoint (bag 24) (bag 96) := by decide
    exact disjoint_left.mp dis (stays x p hx path y last) hy

private def dataRows : List (ℕ × ℕ × ℕ) :=
  [(0, 31, 21), (0, 103, 21), (0, 14, 17), (0, 17, 15),
   (0, 18, 15), (0, 65, 15), (0, 66, 15), (1, 37, 7),
   (2, 10, 6), (2, 34, 6), (3, 7, 1), (5, 13, 5),
   (6, 38, 5), (8, 9, 4), (15, 31, 0), (23, 31, 0),
   (24, 31, 0), (32, 33, 4), (39, 103, 0), (71, 103, 0),
   (96, 99, 0)]

private noncomputable def stat (p : ℕ × ℕ × ℕ) : DegreeConstraint 7 where
  X := bag p.1
  Y := bag (p.1 ||| p.2.1)
  sub := by rw [← join]; exact subset_union_left
  bound := p.2.2
  nonneg := Nat.cast_nonneg _

private noncomputable def stats := dataRows.map stat

private lemma valid : ValidStats query stats := by
  constructor
  · have rows : ∀ p ∈ dataRows, ∃ e ∈ query.atoms, bag (p.1 ||| p.2.1) ⊆ e := by decide +kernel
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact rows p hp
  · intro e he
    change e ∈ [bag 31, bag 103] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨stat (0,31,21), List.mem_map.mpr ⟨(0,31,21), by decide, rfl⟩,
        show bag 0 = ∅ by decide, rfl⟩
    · exact ⟨stat (0,103,21), List.mem_map.mpr ⟨(0,103,21), by decide, rfl⟩,
        show bag 0 = ∅ by decide, rfl⟩

private lemma attained : SatisfiesStats stats witness := by
  have all : ∀ p ∈ dataRows, p.1 < 128 ∧ (p.1 ||| p.2.1) < 128 ∧
      rank (p.1 ||| p.2.1) ≤ p.2.2 + rank p.1 := by decide
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  obtain ⟨a,b,c⟩ := all p hp
  change witness (bag (p.1 ||| p.2.1)) - witness (bag p.1) ≤ (p.2.2 : ℝ)
  rw [eval _ b, eval _ a, sub_le_iff_le_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr c

private lemma degree {h : Bag → ℝ} (s : SatisfiesStats stats h) (x y b : ℕ)
    (listed : (x,y,b) ∈ dataRows) (sub : x ||| y = y) :
    h (bag y) - h (bag x) ≤ (b : ℝ) := by
  have t := s (stat (x,y,b)) (List.mem_map.mpr ⟨(x,y,b), listed, rfl⟩)
  change h (bag (x ||| y)) - h (bag x) ≤ (b : ℝ) at t
  rwa [sub] at t

private lemma shannon {h : Bag → ℝ} (hp : IsPolymatroid 7 h) (x y : ℕ) :
    h (bag (x ||| y)) + h (bag (x &&& y)) ≤ h (bag x) + h (bag y) := by
  rw [← join, ← meet]
  exact hp.2.2 _ _

private theorem combine (f : ℕ → ℝ) (zero : f 0 = 0)
    (ci : f 31 + f 103 = f 127 + f 7)
    (e0 : f 73 + f 1 ≤ f 9 + f 65)
    (e1 : f 74 + f 2 ≤ f 10 + f 66)
    (e2 : f 43 + f 3 ≤ f 11 + f 35)
    (e3 : f 45 + f 5 ≤ f 13 + f 37)
    (e4 : f 46 + f 6 ≤ f 14 + f 38)
    (e5 : f 49 + f 1 ≤ f 17 + f 33)
    (e6 : f 50 + f 2 ≤ f 18 + f 34)
    (e7 : f 63 + f 24 ≤ f 31 + f 56)
    (e8 : f 95 + f 11 ≤ f 31 + f 75)
    (e9 : f 127 + f 15 ≤ f 31 + f 111)
    (e10 : f 127 + f 23 ≤ f 31 + f 119)
    (e11 : f 56 + f 32 ≤ f 40 + f 48)
    (e12 : f 47 + f 40 ≤ f 43 + f 44)
    (e13 : f 108 + f 8 ≤ f 44 + f 72)
    (e14 : f 47 + f 44 ≤ f 45 + f 46)
    (e15 : f 111 + f 39 ≤ f 47 + f 103)
    (e16 : f 51 + f 48 ≤ f 49 + f 50)
    (e17 : f 119 + f 35 ≤ f 51 + f 103)
    (e18 : f 127 + f 39 ≤ f 63 + f 103)
    (e19 : f 75 + f 72 ≤ f 73 + f 74)
    (e20 : f 127 + f 71 ≤ f 95 + f 103)
    (e21 : f 111 + f 96 ≤ f 99 + f 108)
    (e22 : f 14 - f 0 ≤ ((17 : ℕ) : ℝ))
    (e23 : f 17 - f 0 ≤ ((15 : ℕ) : ℝ))
    (e24 : f 18 - f 0 ≤ ((15 : ℕ) : ℝ))
    (e25 : f 65 - f 0 ≤ ((15 : ℕ) : ℝ))
    (e26 : f 66 - f 0 ≤ ((15 : ℕ) : ℝ))
    (e27 : f 37 - f 1 ≤ ((7 : ℕ) : ℝ))
    (e28 : f 10 - f 2 ≤ ((6 : ℕ) : ℝ))
    (e29 : f 34 - f 2 ≤ ((6 : ℕ) : ℝ))
    (e30 : f 7 - f 3 ≤ ((1 : ℕ) : ℝ))
    (e31 : f 13 - f 5 ≤ ((5 : ℕ) : ℝ))
    (e32 : f 38 - f 6 ≤ ((5 : ℕ) : ℝ))
    (e33 : f 9 - f 8 ≤ ((4 : ℕ) : ℝ))
    (e34 : f 31 - f 15 ≤ ((0 : ℕ) : ℝ))
    (e35 : f 31 - f 23 ≤ ((0 : ℕ) : ℝ))
    (e36 : f 31 - f 24 ≤ ((0 : ℕ) : ℝ))
    (e37 : f 33 - f 32 ≤ ((4 : ℕ) : ℝ))
    (e38 : f 103 - f 39 ≤ ((0 : ℕ) : ℝ))
    (e39 : f 103 - f 71 ≤ ((0 : ℕ) : ℝ))
    (e40 : f 99 - f 96 ≤ ((0 : ℕ) : ℝ))
    : f 127 ≤ 149 / 6 := by
  norm_num at e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40
  linarith only [zero, ci,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23, e24, e25, e26, e27, e28, e29,
    e30, e31, e32, e33, e34, e35, e36, e37, e38, e39,
    e40]

private theorem upper (h : Bag → ℝ) (hp : IsPolymatroid 7 h) (s : SatisfiesStats stats h)
    (hc : SatisfiesQueryCI query h) : h univ ≤ 149 / 6 := by
  have zero : h (bag 0) = 0 := by rw [show bag 0 = ∅ by decide, hp.1]
  have ci := hc _ _ _ split_query
  rw [join, join, join, join] at ci
  rw [show (univ : Bag) = bag 127 by decide]
  exact combine (fun i => h (bag i)) zero ci
    (shannon hp 9 65)
    (shannon hp 10 66)
    (shannon hp 11 35)
    (shannon hp 13 37)
    (shannon hp 14 38)
    (shannon hp 17 33)
    (shannon hp 18 34)
    (shannon hp 31 56)
    (shannon hp 31 75)
    (shannon hp 31 111)
    (shannon hp 31 119)
    (shannon hp 40 48)
    (shannon hp 43 44)
    (shannon hp 44 72)
    (shannon hp 45 46)
    (shannon hp 47 103)
    (shannon hp 49 50)
    (shannon hp 51 103)
    (shannon hp 63 103)
    (shannon hp 73 74)
    (shannon hp 95 103)
    (shannon hp 99 108)
    (degree s 0 14 17 (by decide) (by decide))
    (degree s 0 17 15 (by decide) (by decide))
    (degree s 0 18 15 (by decide) (by decide))
    (degree s 0 65 15 (by decide) (by decide))
    (degree s 0 66 15 (by decide) (by decide))
    (degree s 1 37 7 (by decide) (by decide))
    (degree s 2 10 6 (by decide) (by decide))
    (degree s 2 34 6 (by decide) (by decide))
    (degree s 3 7 1 (by decide) (by decide))
    (degree s 5 13 5 (by decide) (by decide))
    (degree s 6 38 5 (by decide) (by decide))
    (degree s 8 9 4 (by decide) (by decide))
    (degree s 15 31 0 (by decide) (by decide))
    (degree s 23 31 0 (by decide) (by decide))
    (degree s 24 31 0 (by decide) (by decide))
    (degree s 32 33 4 (by decide) (by decide))
    (degree s 39 103 0 (by decide) (by decide))
    (degree s 71 103 0 (by decide) (by decide))
    (degree s 96 99 0 (by decide) (by decide))

end APSGap
open APSGap

theorem BR.solution : Boundless.Problems.Curated.CiPolymatroidBoundStrictGap.Goal := by
  refine ⟨7, query, stats, valid, 149 / 6, upper, witness, poly, attained, ?_⟩
  rw [show (univ : Finset (Fin 7)) = bag 127 by decide, eval 127 (by decide),
    show rank 127 = 25 by decide]
  norm_num
