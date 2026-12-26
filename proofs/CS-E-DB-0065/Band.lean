import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Deficit
open Bank Packed SIMD Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Band
def triangles : List ℕ := [180501369391153170, 180505750224764946, 182484297842769922, 182678539852841090, 184736097561493506, 185774193366269970, 190277780209401874, 324488975598223372, 324490079370739724, 325952593958354952, 331034372545184140, 333340040384102408, 342414609855021192, 441391246796210208, 1193757383659095428, 1207035225687983360, 1441767883360247872, 4657006790362480644, 9516141611473977348, 13835380246549370892]
def hard := openCases.filter fun x => tally 4 (b &&& x) == 1
theorem sizes : triangles.length = 20 ∧ triangles.Nodup ∧ hard.length = 58 ∧ hard.Nodup := by
  decide +kernel
theorem grouped : ∀ z ∈ openCases, z ∈ triangles ∨ z ∈ hard := by decide +kernel
theorem weights : (∀ z ∈ triangles, tally 4 (b &&& z) = 2) ∧
    ∀ z ∈ hard, tally 4 (b &&& z) = 1 := by decide +kernel

def impossible (L : List ℕ) := ∀ z ∈ L, ¬ Missing.rich z
theorem first {z : ℕ} {L : List ℕ} (u : ¬ Missing.rich z) (v : impossible L) : impossible (z::L) := by
  intro x m
  rcases List.mem_cons.mp m with rfl|l
  · exact u
  exact v x l
theorem noneLeft : impossible [] := by simp [impossible]
theorem reduce (v : impossible triangles) (g : Goal) : ∃ z ∈ hard, Missing.rich z := by
  obtain ⟨z,h,t⟩ := Missing.focus g
  exact ⟨z,(grouped z h).resolve_left (fun e => v z e t),t⟩
theorem proof (v : impossible triangles) {qs : List ℕ} (e : Missing.verifyAll hard qs = true) : ¬ Goal := by
  intro g
  obtain ⟨z,h,t⟩ := reduce v g
  obtain ⟨q,l⟩ := Missing.extract e h
  have k := (List.mem_filter.mp h).1
  have r := List.mem_of_mem_erase (List.mem_of_mem_erase k)
  exact Missing.rule r (q:=q) (by rw [l];decide) t
end Band
