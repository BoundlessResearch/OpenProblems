import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.MemoData0
import ComparatorSolution.MemoData1
import ComparatorSolution.MemoData2
import ComparatorSolution.MemoData3
import ComparatorSolution.MemoData4
import ComparatorSolution.MemoData5
import ComparatorSolution.MemoData6
import ComparatorSolution.MemoData7
import ComparatorSolution.Pool

section
-- MemoTable
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Swift
def page (i : ℕ) : ℕ := (bif Nat.ble i 887 then (bif Nat.ble i 443 then (bif Nat.ble i 221 then page0 i else page1 i) else (bif Nat.ble i 665 then page2 i else page3 i)) else (bif Nat.ble i 1331 then (bif Nat.ble i 1109 then page4 i else page5 i) else (bif Nat.ble i 1553 then page6 i else page7 i)))
def raw (i : ℕ) :=
  let t := page i >>> ((i%2)*5328)
  let mask := (1 <<< 1776)-1
  Load.mk (t &&& mask) ((t >>> 1776) &&& mask) ((t >>> 3552) &&& mask)

def keep (i : ℕ) := Nat.beq (Nat.land 1 (Nat.shiftRight 0xfecfffefd0eba8fc01ff77fffffffffffffffdffffffff2b2ca08c000b02fff2feffdffffffffffffffffffffa7af7c2aa8b3ac36f8ff7837affdfffffbfffffef7ffff3dffcec17fbdf5d1f1fdf9b70cefbfffffffffffffffffcffffa733f7bfffbbaffa8eb682fffffffffffffff7efffffe00b7ecb6d4fff20a1082fffffffefffffffffcffe76223ffff8c300fdf900020ffffffffffffffffffbffc0bfff7ff0c436764001f7fffffffffffffffffffff040fbfbe307fb0381c64afffffffffffffffffffffc183fe7f0d3ffc040c035ffffffffffffffffffffff i)) 1
def cached (i : ℕ) := bif keep i then raw i else Sparse.classify (column i)
def agrees (i : ℕ) :=
  bif keep i then
    let v := Sparse.classify (column i)
    let u := raw i
    (u.lo == v.lo) && (u.mid == v.mid) && (u.hi == v.hi)
  else true
def portion (k : ℕ) := (List.range 111).all fun j => agrees (k*111+j)
theorem block0 : portion 0 = true := by decide +kernel
theorem block1 : portion 1 = true := by decide +kernel
theorem block2 : portion 2 = true := by decide +kernel
theorem block3 : portion 3 = true := by decide +kernel
theorem block4 : portion 4 = true := by decide +kernel
theorem block5 : portion 5 = true := by decide +kernel
theorem block6 : portion 6 = true := by decide +kernel
theorem block7 : portion 7 = true := by decide +kernel
theorem block8 : portion 8 = true := by decide +kernel
theorem block9 : portion 9 = true := by decide +kernel
theorem block10 : portion 10 = true := by decide +kernel
theorem block11 : portion 11 = true := by decide +kernel
theorem block12 : portion 12 = true := by decide +kernel
theorem block13 : portion 13 = true := by decide +kernel
theorem block14 : portion 14 = true := by decide +kernel
theorem block15 : portion 15 = true := by decide +kernel

theorem full (i : ℕ) (h : i < 1776) : cached i = Sparse.classify (column i) := by
  have q : i/111 ≤ 15 := by omega
  have p : portion (i/111) = true := by
    generalize i/111 = k at *
    have alt : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases alt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15

  have u := List.all_eq_true.mp p (i%111) (List.mem_range.mpr (by omega))
  rw [show i/111 * 111 + i%111 = i by omega] at u
  unfold cached
  cases g : keep i
  · rfl
  simp only [agrees,g,Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at u
  generalize raw i = x at *
  generalize Sparse.classify (column i) = y at *
  cases x; cases y
  rw [Load.mk.injEq]
  exact ⟨u.1.1,u.1.2,u.2⟩
end Swift

end
