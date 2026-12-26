import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Guard
open Bank Packed Plane Rows
namespace SIMD
def tight (z : ℕ) := allow (start z) ((tags z).lo ||| (tags z).mid)
def run (z q : ℕ) := tour z 8 (b ||| z) (tight z) q

theorem tighter {F : Family} {z : ℕ} (w : z ∈ Route.reps) : state F z [b,z] (tight z) := by
  intro i h u
  apply keep (init w i h u)
  obtain ⟨m,_,k,_,_,f⟩ := h
  obtain ⟨_,_,_,r,_,v⟩ := of_decide_eq_true f
  obtain ⟨t,e⟩ := width z w
  have l := tag m t r (by omega)
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases l with g|g|g
  · exact Or.inl g.1
  · exact Or.inr g.1
  · omega

theorem safe {z q : ℕ} (c : z ∈ Route.reps) (v : run z q ≠ 0) : ¬ possible z := by
  rintro ⟨F,g,w,h⟩
  apply v
  apply stable g w h (K:=[b,z]) _ (by simp) (by simp) _ (tighter c)
  · intro r e x m
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact e.1
    · exact e.2
  exact fun x hx => w x (List.mem_cons_of_mem _ hx)
end SIMD
