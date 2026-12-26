import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.HardCase0
import ComparatorSolution.RoomCase1
import ComparatorSolution.RoomCase2
import ComparatorSolution.Packet3
import ComparatorSolution.RoomCase4
open Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer
namespace Room
def gone : List ℕ := [2450278190074183688,4650251390384619524,434052075400282144,
  325965753335562248,343401675584831624]
def rest := Band.hard.filter fun z => z ∉ gone

theorem removed {z : ℕ} (h : z ∈ gone) : ¬ present z := by
  simp only [gone,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Six.HardCase0
  · exact RoomCase1
  · exact RoomCase2
  · exact Sparse.Packet3
  · exact RoomCase4

theorem count : rest.length = 53 ∧ rest.Nodup ∧ gone.Nodup ∧ ∀ z ∈ gone, z ∈ Band.hard := by
  decide +kernel
theorem frontier (g : Goal) : ∃ z ∈ rest, present z := by
  obtain ⟨z,h,t⟩ := Band.original g
  exact ⟨z,List.mem_filter.mpr ⟨h,decide_eq_true fun e => removed e t⟩,t⟩
theorem negative {qs : List ℕ} (v : audit rest qs = true) : ¬ Goal := by
  intro g
  obtain ⟨z,k,t⟩ := frontier g
  have h := (List.mem_filter.mp k).1
  have m := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_filter.mp h).1)
  exact ban v k m t
end Room
