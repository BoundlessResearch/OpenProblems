import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Proof

/- Refutation entry point for the whole track. Proof.lean supplies BR.solution. -/
theorem BR.disproof : ¬ Boundless.Problems.Curated.ArmstrongCodeFourThree.Goal := by
  exact BR.solution
