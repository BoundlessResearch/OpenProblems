import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SparseFull
open Bank Packed Plane Rows SIMD Missing Transfer
namespace Room
variable {F : Family} {i j z c : ℕ} {K : List ℕ} {s : Load}
def limit (c i : ℕ) (s : Load) :=
  if (tags c).lo.testBit i then s else allow s (tags c).lo

theorem anchorCost : ∀ z ∈ Route.reps,
    1 ≤ cost [a,b,z] b ∧ 1 ≤ cost [a,b,z] z := by decide +kernel

theorem first (h : actual F z i) (e : c = b ∨ c = z) (d : c < 2^66) (k : fee c (column i) = 0) :
    (tags c).lo.testBit i = true := by
  have p : 1 ≤ tally 4 (c &&& column i) := by
    obtain ⟨_,_,_,_,_,t⟩ := h
    obtain ⟨_,_,u,v,_⟩ := of_decide_eq_true t
    rcases e with rfl|rfl
    · exact u
    · exact v
  have n : c ≠ column i := by
    rcases e with rfl|rfl
    · exact (SIMD.different h).2.1.symm
    · exact (SIMD.different h).2.2.symm
  simp only [fee,n,zero p,ite_false] at k
  have l := SIMD.tag h.1 d p (by omega)
  rw [k] at l
  exact slotZero l

theorem separate (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z])
    (h : actual F z i) (t : actual F z j) (n : column i ≠ column j)
    (e : c = b ∨ c = z) :
    (tags c).lo.testBit i = true ∨ (tags c).lo.testBit j = true := by
  have out (v : ℕ) (r : actual F z v) : column v ∉ [a,b,z] := by
    obtain ⟨j1,j2,j3⟩ := SIMD.different r
    simp [j1,j2,j3]
  have m := capacity g w h.2.1 t.2.1 (out i h) (out j t) n c
    (by rcases e with rfl|rfl <;> simp)
  have ad : 1 ≤ cost [a,b,z] c ∧ c < 2^66 := by
    rcases e with rfl|rfl
    · exact ⟨(anchorCost z k).1,by decide⟩
    · exact ⟨(anchorCost _ k).2,(width _ k).1⟩
  by_cases u : fee c (column i) = 0
  · exact Or.inl (first h e ad.2 u)
  · exact Or.inr (first t e ad.2 (by omega))

theorem closing {r : ℕ} (h : SIMD.slot s j r)
    (e : (tags c).lo.testBit i = true ∨ (tags c).lo.testBit j = true) :
    SIMD.slot (limit c i s) j r := by
  unfold limit
  split
  · exact h
  next l => exact keep h (e.resolve_left l)

def move (z U : ℕ) (s : Load) (i : ℕ) :=
  limit z i (limit b i (Sparse.update U s i))
theorem advance (k : z ∈ Route.reps) (g : good F) (w : within F [a,b,z]) (h : actual F z i)
    (p : column i ∉ K) (v : within F K) (l : state F z K s) :
    state F z (column i::K) (move z (used K) s i) := by
  intro j t r
  have n : column i ≠ column j := fun e => r (by simp [e])
  exact closing (closing (Sparse.retain g w h p v l j t r)
    (separate k g w h t n (.inl rfl))) (separate k g w h t n (.inr rfl))
end Room
