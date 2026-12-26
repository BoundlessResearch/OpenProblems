import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SparseRows
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Sparse
variable {F : Family} {i j z k x y : ℕ} {K : List ℕ} {s t : Load}
def classify (x : ℕ) :=
  let m := pack 12 x
  Load.mk (m.one ^^^ m.two) (m.two ^^^ m.three) (m.three ^^^ m.four)

theorem slotOf (m : i < 1776) (a : x < 2^66) (h : 1 ≤ tally 4 (x &&& column i))
    (u : tally 4 (x &&& column i) ≤ 3) :
    SIMD.slot (classify x) i (tally 4 (x &&& column i)-1) := by
  obtain ⟨r,b,c,d⟩ := describe (n:=12) m a
  have f := r.mpr h
  have g := Bool.eq_false_iff.mpr (mt d.mp (by omega))
  simp only [classify,SIMD.slot,Nat.testBit_xor,f,g]
  generalize tally 4 (x &&& column i) = n at *
  obtain rfl|rfl|rfl : n=1 ∨ n=2 ∨ n=3 := by omega
  · simp [Bool.eq_false_iff.mpr (mt b.mp (by omega))]
  · simp [b.mpr (by omega),Bool.eq_false_iff.mpr (mt c.mp (by omega))]
  · simp [c.mpr (by omega)]

def update (U : ℕ) (s : Load) (i : ℕ) :=
  clear (SIMD.sum s (cap s i (classify (column i)))) (pack 12 ((U ||| a) &&& column i)).one

theorem clean (m : i < 1776) (e : x < 2^66) (n : x &&& column i = 0) :
    (pack 12 x).one.testBit i = false := by
  have h := (describe (n:=12) m e).1
  apply Bool.eq_false_iff.mpr
  intro y
  have p := h.mp y
  simp [n,tally] at p

theorem retain (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (update (used K) s i) := by
  intro j y r
  have n : column i ≠ column j := fun e => r (by simp [e])
  have q : column j ∉ K := fun e => r (List.mem_cons_of_mem _ e)
  have e := capacity g v h.2.1 y.2.1 p q n (column i) (by simp)
  have f := capacity g v h.2.1 y.2.1 p q n (column j) (by simp)
  have sym : fee (column j) (column i) = fee (column i) (column j) := by
    simp [fee,n,n.symm,Nat.and_comm]
  rw [sym] at f
  have nz : column i &&& column j ≠ 0 := by
    intro eq
    simp [fee,n,eq] at e
  have feeEq : fee (column i) (column j) = tally 4 (column i &&& column j) - 1 := by
    simp [fee,n,nz]
  have min1 : 1 ≤ tally 4 (column i &&& column j) := by rw [tally,ite_eq_right nz];omega
  have d := slotOf y.1 (narrow i) min1 (by omega)
  rw [← feeEq] at d
  have addcost : cost (column i::K) (column j) = cost K (column j) + fee (column i) (column j) := by
    rw [cost,List.dedup_cons_of_notMem p,List.map_cons,List.sum_cons,sym,Nat.add_comm]
    rfl
  have u1 : column i ∉ a::K := by simp [SIMD.different h,p]
  have u2 : column j ∉ a::K := by simp [SIMD.different y,q]
  have t0 := noneShared g (extend (w a (by simp)) v) h.2.1 u1 y.2.1 u2 n
  rw [update,addcost]
  exact delete (plus (l j y q) (capOK (l i h p) d (by omega)) (by omega))
    (clean y.1 (Nat.and_lt_two_pow _ (narrow i)) t0)
end Sparse
