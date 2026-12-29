import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.FinalGate
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
def single (i j : Index) := 2^(j.val*(j.val-1)/2+i.val)
theorem encodeAt {L : List Piece} {x : Piece} {k : ℕ}
    (nd : L.Nodup) (h : L[k]? = some x) : enc {x} L = 2^k := by
  induction L generalizing k with
  | nil => simp at h
  | cons y L ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp nd
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst y
      have u : enc {x} L = 0 := by
        rw [Packed.zero]
        ext a
        simp only [mem_inter,mem_singleton,List.mem_toFinset,notMem_empty,iff_false]
        rintro ⟨rfl,m⟩
        exact hy m
      simp [enc,u]
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      have v : y ≠ x := by
        intro e
        subst y
        exact hy (List.mem_of_getElem? h)
      simp [enc,v,ih hl h,Nat.pow_succ,Nat.mul_comm]

theorem positions : ∀ i j : Index, i < j →
    codes.dedup[j.val*(j.val-1)/2+i.val]? = some ({i,j} : Piece) := by decide +kernel

theorem unit : ∀ i j : Index, i < j → num {{i,j}} = single i j := by
  intro i j lt
  exact encodeAt (List.nodup_dedup _) (positions i j lt)
theorem anchors : num fixedA = 55358246671311987207 ∧ num fixedB = 10380939536443212289 := by decide +kernel
end Grid
