import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Thin
open Bank Packed Grid Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Transfer SIMD Missing
namespace Six

def choose (z q : ℕ) := if z ∈ shallow then search z q else tryPlan z q

def audit : List ℕ → List ℕ → Bool
  | [],[] => true
  | z::zs,q::qs => (choose z q == 1) && audit zs qs
  | _,_ => false

theorem lookup {zs qs : List ℕ} {x : ℕ} (v : audit zs qs = true) (k : x ∈ zs) :
    ∃ q, choose x q = 1 := by
  induction zs generalizing qs with
  | nil => simp at k
  | cons z zs ih =>
    cases qs with
    | nil => simp [audit] at v
    | cons q qs =>
      rw [audit,Bool.and_eq_true,beq_iff_eq] at v
      rcases List.mem_cons.mp k with rfl|m
      · exact ⟨q,v.1⟩
      exact ih v.2 m

theorem reduce (f : Band.impossible Band.triangles) (g : Goal) :
    ∃ z ∈ Band.hard, present z := by
  obtain ⟨z,k,n,t⟩ := Route.narrowed g
  have u : z ∈ remaining := (List.mem_erase_of_ne n).mpr k
  have e : z ≠ 326655043908550664 := by
    intro h
    exact SIMD.forbidden (h ▸ numeric k t)
  have h : z ∈ openCases := (List.mem_erase_of_ne e).mpr u
  exact ⟨z,(Band.grouped z h).resolve_left (fun a1 => f z a1 (richOf k t)),t⟩

theorem conclusion (f : Band.impossible Band.triangles) {qs : List ℕ}
    (v : audit Band.hard qs = true) : ¬ Goal := by
  intro g
  obtain ⟨z,h,t⟩ := reduce f g
  obtain ⟨q,e⟩ := lookup v h
  have k := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_filter.mp h).1)
  rw [choose] at e
  split at e
  next m => exact reject m (q:=q) (by rw [e];decide) t
  next => exact rule k (q:=q) (by rw [e];decide) (richOf k t)
end Six
