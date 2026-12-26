import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Deficit
open Bank Packed SIMD Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Band
def hard := Route.reps.filter fun x => tally 4 (b &&& x) == 1
end Band
