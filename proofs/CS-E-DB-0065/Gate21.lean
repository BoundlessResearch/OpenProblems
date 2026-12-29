import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Step21
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Transfer Slice
namespace Mark21
variable {C : Finset Word} {f : Col → Label} {z y : ℕ} {rank : ℕ → ℕ}

structure Chosen (C : Finset Word) (rank : ℕ → ℕ) (f : Col → Label) (z : ℕ) : Prop where
  arm : IsArmstrong C
  card : C.card = 12
  s : Model C f
  u : Hit C f a
  v : Hit C f b
  w : Hit C f z
  mem : z ∈ Route.reps
  low : ∀ w ∈ Route.reps, Rep C w → rank z ≤ rank w

theorem choose (g : Goal) (rank : ℕ → ℕ) :
    ∃ C f z, Chosen C rank f z := by
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨z,r,⟨f,s,u,v,w⟩,l⟩ := least h m rank
  exact ⟨C,f,z,h,m,s,u,v,w,r,l⟩

inductive Cause where
  | both
  | side (right : Bool) (t : Pass)

def check (rank : ℕ → ℕ) (z y : ℕ) : Cause → Bool
  | .both => adj a z && b != z && y != a && adj b y && adj z y
  | .side r t =>
    let d := if r then z else b
    let w := code id t.target
    adj d y && via d y t && Route.reps.contains w && decide (rank w < rank z)

theorem reject (c : Chosen C rank f z) (reason : Cause)
    (e : check rank z y reason = true) : ¬ hits f y := by
  intro h
  cases reason with
  | both =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at e
    exact square c.s c.u c.v c.w h e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2 e.2
  | side r t =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at e
    have u : Hit C f (if r then z else b) := by split;exact c.w;exact c.v
    have v := pushHit c.arm c.card c.s u h e.1.1.1
    exact (Nat.not_lt_of_ge (c.low _ e.1.2 (shifted c.s c.u u v e.1.1.2))) e.2

def blocked (rank : ℕ → ℕ) (z : ℕ) : List (ℕ × Cause) → ℕ
  | [] => 0
  | (i,r)::l => if check rank z (Bank.column i) r then 2^i ||| blocked rank z l else 0

def Absent (z : ℕ) (rank : ℕ → ℕ) (mask : ℕ) :=
  ∀ C f, Chosen C rank f z → ∀ i, mask.testBit i = true → ¬ hits f (Bank.column i)

theorem sound (l : List (ℕ × Cause)) {n : ℕ} (e : blocked rank z l = n) :
    Absent z rank n := by
  subst n
  intro C f c i
  induction l with
  | nil => simp [blocked]
  | cons t l ih =>
    obtain ⟨j,r⟩ := t
    rw [blocked]
    split
    next q =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (rfl|h)
      · exact reject c r q
      · exact ih h
    next => simp

theorem join {m n : ℕ} (s : Absent z rank m) (t : Absent z rank n) : Absent z rank (m ||| n) := by
  intro C f c i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (s C f c i) (t C f c i)
end Mark21
