import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Quota
open Packed Rows Plane Grid Finset
namespace Quota
def make (L : List Index) (w u v : ℕ) (h : L.Pairwise (· < ·) ∧ L.length = 6 ∧
    w = keyOf L ∧ w < 2^66 ∧ u = (layers 66 0 w).three ∧ v = (layers 66 0 w).four) : Cut :=
  ⟨w,u,v,L.toFinset,by
    rw [List.toFinset_card_of_nodup (h.1.imp (fun t => ne_of_lt t)),h.2.1],
    h.2.2.1.trans (key_correct L h.1),h.2.2.2⟩
end Quota
