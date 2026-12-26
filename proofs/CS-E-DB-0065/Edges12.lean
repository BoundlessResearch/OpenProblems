import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.FinalGate
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
def single (i j : Index) := 2^(j.val*(j.val-1)/2+i.val)
theorem unit : ∀ i j : Index, i < j → num {{i,j}} = single i j := by decide +kernel
theorem anchors : num fixedA = 55358246671311987207 ∧ num fixedB = 10380939536443212289 := by decide +kernel
end Grid
