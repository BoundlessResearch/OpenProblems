import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Ranks21
import ComparatorSolution.Layers
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {z s t m n i x : ℕ}

def Family (s m : ℕ) := ∀ C f, IsArmstrong C → C.card = 12 → Model C f →
  Hit C f a → Hit C f b → (∀ w ∈ Route.reps, Rep C w → weight s ≤ weight w) →
  ∀ i, m.testBit i = true → ¬ hits f (Bank.column i)

def packB (s : ℕ) : List (ℕ × Pass) → ℕ
  | [] => 0
  | (i,u)::l => if check weight s (Bank.column i) (.side false u)
    then 2^i ||| packB s l else 0

theorem carry (l : List (ℕ × Pass)) (e : packB s l = m) : Family s m := by
  subst m
  intro C f arm card md u v low i
  induction l with
  | nil => simp [packB]
  | cons x l ih =>
    obtain ⟨j,r⟩ := x
    rw [packB]
    split
    next q =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|h)
      · intro g
        simp only [check,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at q
        have w := pushHit arm card md v g q.1.1.1
        exact Nat.not_lt_of_ge (low _ q.1.2 (shifted md u v w q.1.1.2)) q.2
      · exact ih h
    next => simp

theorem accumulate (h : Family s m) (g : Family t n) (e : weight s ≤ weight t) :
    Family t (m ||| n) := by
  intro C f a' b' d u v low i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h C f a' b' d u v (fun w j k => le_trans e (low w j k)) i)
    (g C f a' b' d u v low i)

def back (p : Index → Index) (m : ℕ) : List (ℕ × ℕ × E) → ℕ
  | [] => 0
  | (i,j,e)::l => if m.testBit j && code id e == Bank.column j && code p e == Bank.column i
    then 2^i ||| back p m l else 0

theorem shuttle (h : Family s m) (le : weight s ≤ weight z) (p q : ℕ)
    (hp : ((List.finRange 12).all (fun i => readAt q (readAt p i) == i) &&
      code (readAt p) Route.L == a && code (readAt p) Route.R == z) = true)
    (l : List (ℕ × ℕ × E)) (e : back (readAt p) m l = n) : Absent z weight n := by
  subst n
  intro C f c i
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hp
  have inv : Function.LeftInverse (readAt q) (readAt p) := fun j => hp.1.1 j (List.mem_finRange j)
  let r := Equiv.ofBijective (readAt p) (Finite.injective_iff_bijective.mp inv.injective)
  have md : Model C (rename r f) := by
    refine ⟨renGood r (fun _ => Equiv.refl _) _ c.s.table,?_⟩
    intro i j
    rw [rename,rename,renMeet,c.s.agree]
  have u : Hit C (rename r f) a := by
    have u := move r Route.L (show Hit C f (code (readAt p) Route.L) from hp.1.2.symm ▸ c.u)
    rwa [show code id Route.L = a by decide] at u
  have v : Hit C (rename r f) b := by
    have v := move r Route.R (show Hit C f (code (readAt p) Route.R) from hp.2.symm ▸ c.w)
    rwa [show code id Route.R = b by decide] at v
  have ban := h C _ c.arm c.card md u v (fun w j k => le_trans le (c.low w j k))
  induction l with
  | nil => simp [back]
  | cons d l ih =>
    obtain ⟨x,j,t⟩ := d
    rw [back]
    split
    next ok =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|g)
      · simp only [Bool.and_eq_true,beq_iff_eq] at ok
        intro hit
        apply ban j ok.1.1
        rw [← ok.1.2]
        apply Transfer.take r
        exact ok.2.symm ▸ hit
      · exact ih g
    next => simp

def twice18 (x : ℕ) := let d := Plane.layers 66 0 x; d.two ^^^ (d.two &&& d.three)
theorem count18 (hi : i < 1776) (hx : x < 2^66) (h : (twice18 x).testBit i = true) :
    tally 4 (x &&& Bank.column i) = 2 := by
  have d := Plane.full i hi hx
  simp only [twice18,Nat.testBit_xor,Nat.testBit_and] at h
  obtain ⟨_,u,v,_⟩ := d
  generalize (Plane.layers 66 0 x).two.testBit i = l at *
  generalize (Plane.layers 66 0 x).three.testBit i = r at *
  cases l <;> cases r <;> simp_all; omega

theorem adj18 (hi : i < 1776) (hx : x < 2^66) (hh : tally 4 x = 4)
    (h : (twice18 x).testBit i = true) : adj x (Bank.column i) = true := by
  have t := count18 hi hx h
  have ne : x ≠ Bank.column i := by
    intro e
    rw [← e,Nat.and_self,hh] at t
    contradiction
  simp only [adj,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨ne,by rw [Plane.clip 3,t];decide⟩

theorem bound18 {w : ℕ} (k : m < 2^w) (hi : m.testBit i = true) : i < w := by
  by_contra! u
  have t := Nat.testBit_lt_two_pow (lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide) u))
  simp [hi] at t

theorem block18 (k : m < 2^1776) (h : z < 2^66 ∧ tally 4 z = 4 ∧ adj a z = true ∧ b ≠ z)
    (e : m &&& twice18 b &&& twice18 z = m)
    (d : m &&& (Plane.layers 66 0 a).two = 0) : Absent z weight m := by
  intro C f c i hi hy
  have l := bound18 k hi
  have g := congrArg (fun x : ℕ => x.testBit i) e
  simp only [Nat.testBit_and,hi,Bool.true_and,Bool.and_eq_true] at g
  have ya : Bank.column i ≠ a := by
    intro u
    have y := (Plane.full i l (show a < 2^66 by decide)).2.1.mpr
      (by rw [u,Nat.and_self];decide)
    have j := congrArg (fun x : ℕ => x.testBit i) d
    simp [hi,y] at j
  exact square c.s c.u c.v c.w hy h.2.2.1 h.2.2.2 ya
    (adj18 l (by decide) (by decide) g.1) (adj18 l h.1 h.2.1 g.2)

theorem useFamily {k : ℕ} (a : Family s m) (b : Absent z weight n)
    (h : weight s ≤ weight z) (e : k &&& (m ||| n) = k) : Absent z weight k := by
  intro C f c i hi
  have u : Absent z weight m := fun C f c =>
    a C f c.arm c.card c.s c.u c.v (fun w j t => le_trans h (c.low w j t))
  apply join u b C f c i
  have l := congrArg (fun x : ℕ => x.testBit i) e
  simpa [Nat.testBit_and,hi] using l
end Mark21
