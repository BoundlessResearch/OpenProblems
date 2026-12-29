import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Batch21_0
import ComparatorSolution.Batch21_1
import ComparatorSolution.Batch21_2
import ComparatorSolution.Batch21_3
import ComparatorSolution.Batch21_4
import ComparatorSolution.Batch21_5
import ComparatorSolution.Batch21_6
import ComparatorSolution.Batch21_7
namespace Mark21
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def Checks : List (Nat × Nat) → Prop
 | [] => True
 | (z,x)::l => Absent z weight x ∧ Checks l

theorem works : Checks catalog :=
  ⟨ban0,ban1,ban2,ban3,ban4,ban5,ban6,ban7,ban8,ban9,ban10,ban11,ban12,ban13,ban14,ban15,ban16,ban17,ban18,ban19,ban20,ban21,ban22,ban23,ban24,ban25,ban26,ban27,ban28,ban29,ban30,ban31,ban32,ban33,ban34,ban35,ban36,ban37,ban38,ban39,ban40,ban41,ban42,ban43,ban44,ban45,ban46,ban47,ban48,ban49,ban50,ban51,ban52,ban53,ban54,ban55,ban56,ban57,ban58,ban59,ban60,ban61,ban62,ban63,ban64,ban65,ban66,ban67,ban68,ban69,ban70,ban71,ban72,ban73,ban74,ban75,ban76,ban77,ban78,ban79,True.intro⟩

theorem eachOne (l : List (Nat × Nat)) (h : Checks l) (p : Nat × Nat)
    (e : p ∈ l) : Absent p.1 weight p.2 := by
  induction l with
  | nil => simp at e
  | cons q l ih =>
    obtain ⟨z,x⟩ := q
    rw [Checks] at h
    rcases List.mem_cons.mp e with rfl|u
    · exact h.1
    · exact ih h.2 u

theorem represents : ∀ z ∈ Route.reps, z ∈ catalog.map Prod.fst := by decide +kernel

open Boundless.Problems.Curated.ArmstrongCodeFourThree
theorem select (g : Goal) :
    ∃ C f z n, (z,n) ∈ catalog ∧ Chosen C weight f z ∧
      ∀ i, n.testBit i = true → ¬ Transfer.hits f (Bank.column i) := by
  obtain ⟨C,f,z,t⟩ := choose g weight
  obtain ⟨⟨v,n⟩,u,e⟩ := List.mem_map.mp (represents z t.mem)
  change v=z at e
  subst v
  exact ⟨C,f,z,n,u,t,eachOne _ works _ u C f t⟩
end Mark21
