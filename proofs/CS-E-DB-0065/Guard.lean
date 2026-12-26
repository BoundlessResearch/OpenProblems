import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Tour
open Bank Packed Plane Rows
namespace SIMD
variable {F : Family} {i r n z U q : ℕ} {K : List ℕ} {s : Load}
def closed (K : List ℕ) (U : ℕ) := ∀ r, U.testBit r = false → ∀ x ∈ K, x.testBit r = false
theorem absent (e : U.testBit r = false) : 2^r &&& U = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : r = j
  · subst j
    simp [Nat.testBit_and,e]
  simp [Nat.testBit_and,h]

theorem hit (g : Bank.full z F) (p : closed K U) (b0 : b ∈ K) (z0 : z ∈ K)
    (l : state F z K s) (m : r < 66) (v : 2^r ∈ keys) (e : U.testBit r = false) :
    ∃ i, actual F z i ∧ column i ∉ K ∧ (row r &&& cover s).testBit i = true := by
  have t := p r e
  have d := absent (show (b ||| z).testBit r = false by rw [Nat.testBit_or,t b b0,t z z0];rfl)
  obtain ⟨i,u,h,y⟩ := g _ v d
  have act : actual F z i := ⟨u,y,_,v,d,h⟩
  have eq := (of_decide_eq_true h).1
  have a1 : (a &&& column i).testBit r = true := by rw [eq,Nat.testBit_two_pow_self]
  rw [Nat.testBit_and,Bool.and_eq_true] at a1
  have no : column i ∉ K := fun j => Bool.false_ne_true ((t _ j).symm.trans a1.2)
  exact ⟨i,act,no,by rw [Nat.testBit_and,correct m u,a1.2,value (l _ act no)];rfl⟩

theorem invalid (n U : ℕ) (s : Load) : tour z n U s 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [tour]
    have t : 2^(0%128) ∉ keys := by decide
    simp only [t,false_and,and_false,ite_false]

theorem stable (g : good F) (w : within F [a,b,z]) (h : Bank.full z F)
    (p : closed K U) (b0 : b ∈ K) (z0 : z ∈ K)
    (v : within F K) (l : state F z K s) : tour z n U s q = 0 := by
  induction n generalizing K U s q with
  | zero => rfl
  | succ n ih =>
    by_contra t
    rw [tour] at t
    split at t
    next k =>
      obtain ⟨i,y,u,j⟩ := hit h p b0 z0 l k.1 k.2.1 k.2.2
      obtain ⟨a1,nt⟩ := selected (fun _ => invalid _ _ _) t j
      apply nt
      apply ih _ (List.mem_cons_of_mem _ b0) (List.mem_cons_of_mem _ z0)
        (extend y.2.1 v) (advance g w y u v l)
      intro r e x hx
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at e
      rcases List.mem_cons.mp hx with rfl|a2
      · exact e.2
      exact p _ e.1 x a2
    next => exact t rfl

theorem exclude (c : z ∈ Route.reps) (v : checkTree z q ≠ 0) : ¬ possible z := by
  rintro ⟨F,g,w,h⟩
  apply v
  apply stable g w h (K:=[b,z]) _ (by simp) (by simp) _ (init c)
  · intro r e x m
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact e.1
    · exact e.2
  exact fun x hx => w x (List.mem_cons_of_mem _ hx)
end SIMD
