import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Tiny
import ComparatorSolution.Sharp
open Bank Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace SIMD
def openCases := remaining.erase 326655043908550664
theorem numbers : openCases.length = 78 ∧ openCases.Nodup := by decide +kernel
theorem needed (g : Goal) : ∃ z ∈ openCases, possible z := by
  obtain ⟨z,v,w⟩ := need g
  have n : z ≠ 326655043908550664 := by
    intro h
    exact forbidden (h ▸ w)
  exact ⟨_,(List.mem_erase_of_ne n).mpr v,w⟩
def verify : List ℕ → List ℕ → Bool
  | [],[] => true
  | z::zs,q::qs => (run z q == 1) && verify zs qs
  | _,_ => false

theorem find {zs qs : List ℕ} {x : ℕ} (v : verify zs qs = true) (k : x ∈ zs) :
    ∃ q, run x q = 1 := by
  induction zs generalizing qs with
  | nil => simp at k
  | cons z zs ih =>
    cases qs with
    | nil => simp [verify] at v
    | cons q qs =>
      rw [verify,Bool.and_eq_true,beq_iff_eq] at v
      rcases List.mem_cons.mp k with rfl|m
      · exact ⟨q,v.1⟩
      exact ih v.2 m

theorem close {plans : List ℕ} (v : verify openCases plans = true) : ¬ Goal := by
  intro g
  obtain ⟨z,h,t⟩ := needed g
  obtain ⟨q,l⟩ := find v h
  have r := List.mem_of_mem_erase (List.mem_of_mem_erase h)
  exact safe r (q:=q) (by rw [l];decide) t
end SIMD
