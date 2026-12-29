import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Transfer21
import ComparatorSolution.Fixed21
import ComparatorSolution.Tree21_0
import ComparatorSolution.Tree21_1
import ComparatorSolution.Tree21_2
import ComparatorSolution.Tree21_3
import ComparatorSolution.Tree21_4
import ComparatorSolution.Tree21_5
import ComparatorSolution.Tree21_6
import ComparatorSolution.Tree21_7
namespace Mark21
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def Trees : List (Nat × Nat) → Prop
  | [] => True
  | (z,m)::l => (∃ q, Walk38.root m z q = 1) ∧ Trees l

theorem forest : Trees catalog :=
  ⟨finish0,finish1,finish2,finish3,finish4,finish5,finish6,finish7,finish8,finish9,finish10,finish11,finish12,finish13,finish14,finish15,finish16,finish17,finish18,finish19,finish20,finish21,finish22,finish23,finish24,finish25,finish26,finish27,finish28,finish29,finish30,finish31,finish32,finish33,finish34,finish35,finish36,finish37,finish38,finish39,finish40,finish41,finish42,finish43,finish44,finish45,finish46,finish47,finish48,finish49,finish50,finish51,finish52,finish53,finish54,finish55,finish56,finish57,finish58,finish59,finish60,finish61,finish62,finish63,finish64,finish65,finish66,finish67,finish68,finish69,finish70,finish71,finish72,finish73,finish74,finish75,finish76,finish77,finish78,finish79,True.intro⟩
theorem resolve (l : List (Nat × Nat)) (h : Trees l) (p : Nat × Nat)
    (e : p ∈ l) : ∃ q, Walk38.root p.2 p.1 q = 1 := by
  induction l with
  | nil => simp at e
  | cons x l ih =>
    obtain ⟨z,m⟩ := x
    rw [Trees] at h
    rcases List.mem_cons.mp e with rfl|u
    · exact h.1
    · exact ih h.2 u
end Mark21
theorem BR.solution : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  intro g
  obtain ⟨C,f,z,n,mem,H,ex⟩ := Mark21.select g
  obtain ⟨q,e⟩ := Mark21.resolve _ Mark21.forest _ mem
  obtain ⟨i,_,r⟩ := H.u
  obtain ⟨j,_,s⟩ := H.v
  obtain ⟨k,_,w⟩ := H.w
  exact Deferred.fixedFail f H.s.table ⟨i,r⟩ ⟨j,s⟩ ⟨k,w⟩ ex H.mem e
