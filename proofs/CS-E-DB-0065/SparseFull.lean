import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SparseScan
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Sparse
def entire (z q : ℕ) := scan z 8 (used [b,z]) (both [b,z]) (Six.seed z) q

theorem reject {z q : ℕ} (k : z ∈ Route.reps) (u : entire z q = 1) : ¬ present z := by
  intro e
  obtain ⟨F,g,w,h,c,l⟩ := Six.beginAt k e
  have v : within F [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have p : entire z q = 0 := fails g w h c (by simp) (by simp) v l
  rw [u] at p
  contradiction

def audit : List ℕ → List ℕ → Bool
  | [],[] => true
  | z::zs,q::qs => (entire z q == 1) && audit zs qs
  | _,_ => false

theorem ban {zs qs : List ℕ} {x : ℕ} (v : audit zs qs = true) (k : x ∈ zs)
    (h : x ∈ Route.reps) : ¬ present x := by
  induction zs generalizing qs with
  | nil => simp at k
  | cons z zs ih =>
    cases qs with
    | nil => simp [audit] at v
    | cons q qs =>
      rw [audit,Bool.and_eq_true,beq_iff_eq] at v
      rcases List.mem_cons.mp k with rfl|m
      · exact reject h v.1
      exact ih v.2 m
end Sparse
