import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Pruned
import ComparatorSolution.BookFast
open Bank Packed Plane Rows SIMD Missing Transfer Finset
namespace Quota
def root (z q : ℕ) := walk book z 8 (used [b,z]) (both [b,z]) (Six.seed z) q
theorem done {z q : ℕ} (k : z ∈ Route.reps) (e : root z q = 1) : ¬ present z := by
  intro u
  obtain ⟨P,ph,g,w,y,c,l⟩ := initialData k u
  have v : within (univ.image P) [b,z] := fun x hx => w x (List.mem_cons_of_mem _ hx)
  have ab : a ≠ b := by decide
  obtain ⟨_,za,zb⟩ := vetted z k
  have nd : [a,b,z].Nodup := by simp [ab,za.symm,zb.symm]
  have f : root z q = 0 := fails book k ph g w y c (n:=8) (K:=[b,z])
    (by simp) (by simp) v l nd rfl q
  exact Nat.zero_ne_one (f.symm.trans e)
end Quota
