import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Layers
open Bank Packed Plane
namespace SIMD
structure Load where
  lo : ℕ
  mid : ℕ
  hi : ℕ

def cover (s : Load) := s.lo ||| s.mid ||| s.hi
def tags (x : ℕ) :=
  let m := layers 66 0 x
  Load.mk (m.one ^^^ m.two) (m.two ^^^ m.three) (m.three ^^^ m.four)
def allow (s : Load) (n : ℕ) := Load.mk (s.lo &&& n) (s.mid &&& n) (s.hi &&& n)
def clear (s : Load) (n : ℕ) := allow s (cover s ^^^ n)
def sum (s t : Load) : Load :=
  ⟨s.lo &&& t.lo,(s.mid &&& t.lo) ||| (s.lo &&& t.mid),
   (s.hi &&& t.lo) ||| (s.mid &&& t.mid) ||| (s.lo &&& t.hi)⟩
def slot (s : Load) (i k : ℕ) :=
  (s.lo.testBit i = true ∧ k = 0) ∨
  (s.mid.testBit i = true ∧ k = 1) ∨ (s.hi.testBit i = true ∧ k = 2)

variable {s t : Load} {i k l x : ℕ}

theorem value (h : slot s i k) : (cover s).testBit i = true := by
  simp only [cover,Nat.testBit_or,Bool.or_eq_true]
  rcases h with g|g|g
  · exact .inl (.inl g.1)
  · exact .inl (.inr g.1)
  · exact .inr g.1
theorem keep (h : slot s i k) (v : x.testBit i = true) : slot (allow s x) i k := by
  simpa only [slot,allow,Nat.testBit_and,v,Bool.and_true] using h
theorem delete (h : slot s i k) (v : x.testBit i = false) : slot (clear s x) i k := by
  exact keep h (by rw [Nat.testBit_xor,v,value h];rfl)
theorem plus (h : slot s i k) (g : slot t i l) (w : k+l ≤ 2) : slot (sum s t) i (k+l) := by
  simp only [sum,slot,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  rcases h with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
    rcases g with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;> first | omega | simp [e,j]

theorem tag (m : i < 1776) (a : x < 2^66) (h : 1 ≤ tally 4 (x &&& column i))
    (u : tally 4 (x &&& column i) ≤ 3) :
    slot (tags x) i (tally 4 (x &&& column i)-1) := by
  obtain ⟨r,b,c,d⟩ := Plane.full i m a
  have f := r.mpr h
  have g := Bool.eq_false_iff.mpr (mt d.mp (by omega))
  simp only [tags,slot,Nat.testBit_xor,f,g]
  generalize tally 4 (x &&& column i) = n at *
  obtain rfl|rfl|rfl : n=1 ∨ n=2 ∨ n=3 := by omega
  · simp [Bool.eq_false_iff.mpr (mt b.mp (by omega))]
  · simp [b.mpr (by omega),Bool.eq_false_iff.mpr (mt c.mp (by omega))]
  · simp [c.mpr (by omega)]
end SIMD
