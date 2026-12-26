import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.LastCut
import ComparatorSolution.Batch0
import ComparatorSolution.Batch1
import ComparatorSolution.Batch2
import ComparatorSolution.Batch3
open Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Band
theorem ruledOut : impossible triangles := by
  unfold triangles
  apply first Missing.no0
  apply first Missing.no1
  apply first Missing.no2
  apply first Missing.no3
  apply first Missing.no4
  apply first Missing.no5
  apply first Missing.no6
  apply first Missing.no7
  apply first Missing.no8
  apply first Missing.no9
  apply first Missing.no10
  apply first Missing.no11
  apply first Missing.no12
  apply first Missing.no13
  apply first Missing.no14
  apply first Missing.no15
  apply first Missing.no16
  apply first Missing.no17
  apply first Missing.no18
  apply first Missing.no19
  exact noneLeft

theorem residual (g : Goal) : ∃ z ∈ hard, Missing.rich z := reduce ruledOut g
theorem conclude {qs : List ℕ} (e : Missing.verifyAll hard qs = true) : ¬ Goal := proof ruledOut e
theorem original (g : Goal) : ∃ z ∈ hard, Transfer.present z := Six.reduce ruledOut g
theorem finalCut {qs : List ℕ} (v : Six.audit hard qs = true) : ¬ Goal := Six.conclusion ruledOut v
end Band
