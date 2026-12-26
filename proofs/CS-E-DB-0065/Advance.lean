import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.StartPool
open Bank Packed Plane Rows
namespace SIMD
variable {F : Family} {i j z k x y : ℕ} {K : List ℕ} {s t : Load}
def cap (s : Load) (i : ℕ) (t : Load) :=
  if s.lo.testBit i then t else if s.mid.testBit i then Load.mk t.lo t.mid 0 else Load.mk t.lo 0 0
def step (z : ℕ) (s : Load) (i : ℕ) :=
  let x := column i
  let t := cap s i (tags x)
  clear (sum s t) (layers 66 0 ((a ||| b ||| z) &&& x)).one

theorem capOK {l : ℕ} (h : slot s i k) (g : slot t j l) (u : k+l ≤ 2) :
    slot (cap s i t) j l := by
  unfold cap
  split
  · exact g
  split <;> rcases h with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;>
    rcases g with ⟨m,rfl⟩|⟨m,rfl⟩|⟨m,rfl⟩ <;> first | contradiction | omega | simp [slot,m]

theorem different (h : actual F z i) : column i ≠ a ∧ column i ≠ b ∧ column i ≠ z := by
  obtain ⟨_,_,k,p,g,f⟩ := h
  have nz := (Bank.rowKeys k p).choose_spec.2.2
  have ka : k ≠ a := (show ∀ r ∈ keys, r ≠ a by decide) k p
  have e := (of_decide_eq_true f).1
  constructor
  · intro q
    rw [q,Nat.and_self] at e
    exact ka e.symm
  constructor
  · intro q
    rw [q] at e
    have r : k &&& b = k := by rw [← e,Nat.and_assoc,Nat.and_self]
    rw [Nat.and_or_distrib_left,r] at g
    exact nz (by have : k ≤ k ||| (k &&& z) := Nat.left_le_or;omega)
  · intro q
    rw [q] at e
    have r : k &&& z = k := by rw [← e,Nat.and_assoc,Nat.and_self]
    rw [Nat.and_or_distrib_left,r] at g
    exact nz (by have : k ≤ (k &&& b) ||| k := Nat.right_le_or;omega)

theorem clash (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (l : actual F z j) (n : column i ≠ column j) :
    (a ||| b ||| z) &&& column i &&& column j = 0 := by
  obtain ⟨u,v,t⟩ := different h
  obtain ⟨u1,v1,t1⟩ := different l
  have m (r : ℕ) (k : r ∈ [a,b,z]) (x : column i ≠ r) (y : column j ≠ r) :
      r &&& column i &&& column j = 0 := by
    have p := of_decide_eq_true (three g (w _ k) h.2.1 l.2.1)
    exact ((p.resolve_left x.symm).resolve_left y.symm).resolve_left n
  simp only [Nat.and_or_distrib_right,m a (by simp) u u1,m b (by simp) v v1,
    m z (by simp) t t1,Nat.or_zero]

theorem advance (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (step z s i) := by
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
  have d := tag y.1 (narrow i) min1 (by omega)
  rw [← feeEq] at d
  have addcost : cost (column i::K) (column j) = cost K (column j) + fee (column i) (column j) := by
    rw [cost,List.dedup_cons_of_notMem p,List.map_cons,List.sum_cons,sym,Nat.add_comm]
    rfl
  rw [step,addcost]
  exact delete (plus (l j y q) (capOK (l i h p) d (by omega)) (by omega))
    (unusable y.1 (Nat.and_lt_two_pow _ (narrow i)) (clash g w h y n))
end SIMD
