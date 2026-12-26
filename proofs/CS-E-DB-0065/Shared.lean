import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Marks
open Bank Packed Plane Rows SIMD
namespace Missing
variable {x y i j z : ℕ} {K : List ℕ} {F : Family} {s : Load}

theorem noneShared (g : good F) (w : within F K)
    (h : x ∈ F.image num) (p : x ∉ K)
    (d : y ∈ F.image num) (q : y ∉ K) (n : x ≠ y) :
    used K &&& x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff]
  intro e
  rw [Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨k,l,t⟩ := usage.mp e.1.1
  have u : k ≠ x := fun eq => p (eq ▸ l)
  have v : k ≠ y := fun eq => q (eq ▸ l)
  have a1 := of_decide_eq_true (three g (w _ l) h d)
  have a2 := ((a1.resolve_left u).resolve_left v).resolve_left n
  have a3 := congrArg (fun b : ℕ => b.testBit r) a2
  simp [Nat.testBit_and,t,e.1.2,e.2] at a3

def move (z U : ℕ) (s : Load) (i : ℕ) :=
  clear (step z s i) (layers 66 0 ((U ||| a) &&& column i)).one

theorem advanceAll (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (move z (used K) s i) := by
  intro j u r
  have n : column i ≠ column j := fun e => r (by simp [e])
  have q : column j ∉ K := fun e => r (List.mem_cons_of_mem _ e)
  have b1 : column i ∉ a::K := by simp [SIMD.different h,p]
  have b2 : column j ∉ a::K := by simp [SIMD.different u,q]
  have t := noneShared g (extend (w a (by simp)) v) h.2.1 b1 u.2.1 b2 n
  exact delete (advance g w h p v l j u r)
    (unusable u.1 (Nat.and_lt_two_pow _ (narrow i)) t)
end Missing
