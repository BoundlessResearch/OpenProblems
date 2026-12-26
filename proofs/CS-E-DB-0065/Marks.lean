import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Reserves
open Bank Packed Plane Rows SIMD
namespace Missing
def used : List ℕ → ℕ
  | [] => 0
  | x::K => used K ||| x
def both : List ℕ → ℕ
  | [] => 0
  | x::K => both K ||| (used K &&& x)

variable {x y r z i j : ℕ} {K : List ℕ} {F : Family} {s : Load}
theorem usage : (used K).testBit r = true ↔ ∃ x ∈ K, x.testBit r = true := by
  induction K with
  | nil => simp [used]
  | cons x K ih =>
    simp [used,Nat.testBit_or,ih,or_comm]

theorem twiceUsed (u : x ∈ K) (v : y ∈ K) (n : x ≠ y)
    (p : x.testBit r = true) (q : y.testBit r = true) : (both K).testBit r = true := by
  induction K with
  | nil => simp at u
  | cons a K ih =>
    rw [both,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    rcases List.mem_cons.mp u with e|hu
    · subst a
      exact Or.inr ⟨usage.mpr ⟨_,(List.mem_cons.mp v).resolve_left n.symm,q⟩,p⟩
    rcases List.mem_cons.mp v with e|v
    · subst a
      exact Or.inr ⟨usage.mpr ⟨_,hu,p⟩,q⟩
    exact Or.inl (ih hu v)

def avail (s : Load) (r : ℕ) := row r &&& cover s

theorem showBit (m : r < 66) (c : complete z F) (l : state F z K s)
    (b0 : b ∈ K) (z0 : z ∈ K) (h : x ∈ F.image num) (p : x.testBit r = true)
    (n : x ∉ a::K) : ∃ i, actual F z i ∧ column i = x ∧ (avail s r).testBit i = true := by
  have v : x ∉ [a,b,z] := by
    intro t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl <;> apply n <;> simp_all
  obtain ⟨i,u,rfl⟩ := c x h v
  have q : column i ∉ K := fun e => n (List.mem_cons_of_mem _ e)
  exact ⟨i,u,rfl,by rw [avail,Nat.testBit_and,correct m u.1,p,value (l i u q)];rfl⟩

theorem oneMore (m : r < 66) (c : complete z F) (l : state F z K s)
    (b0 : b ∈ K) (z0 : z ∈ K) (h : twice F) (n : (both (a::K)).testBit r = false) :
    ∃ i, actual F z i ∧ column i ∉ K ∧ (avail s r).testBit i = true := by
  obtain ⟨x,u,y,v,d,p,q⟩ := h r m
  have step (t : ℕ) (s1 : t ∈ F.image num) (s2 : t.testBit r = true) (s3 : t ∉ a::K) :
      ∃ i, actual F z i ∧ column i ∉ K ∧ (avail s r).testBit i = true := by
    obtain ⟨i,f,rfl,w⟩ := showBit m c l b0 z0 s1 s2 s3
    exact ⟨i,f,fun e => s3 (List.mem_cons_of_mem _ e),w⟩
  by_cases t : x ∈ a::K
  · exact step y v q (fun e => Bool.false_ne_true (n.symm.trans (twiceUsed t e d p q)))
  exact step x u p t

theorem twoMore (m : r < 66) (c : complete z F) (l : state F z K s)
    (b0 : b ∈ K) (z0 : z ∈ K) (h : twice F) (n : (used (a::K)).testBit r = false) :
    avail s r ≠ 2^(avail s r).log2 := by
  obtain ⟨x,u,y,v,d,p,q⟩ := h r m
  have no (x : ℕ) (t : x.testBit r = true) : x ∉ a::K :=
    fun e => Bool.false_ne_true (n.symm.trans (usage.mpr ⟨_,e,t⟩))
  obtain ⟨i,_,rfl,t⟩ := showBit m c l b0 z0 u p (no x p)
  obtain ⟨j,_,rfl,w⟩ := showBit m c l b0 z0 v q (no y q)
  intro e
  rw [e,Nat.testBit_two_pow,decide_eq_true_eq] at t w
  exact d (congrArg column (t.symm.trans w))
end Missing
