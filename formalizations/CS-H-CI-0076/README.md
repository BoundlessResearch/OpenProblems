# How support location changes tail-effect uncertainty

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted.

[Boundless Research F8](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0076.json) asks about sharp width under partial support information. Following the distinction in [Kallus](https://arxiv.org/abs/2201.05893), we separate the contrast of arm-specific lower CVaRs from lower CVaR of individual effects.

Take a finite population with known masses p and arbitrary nonempty per-atom outcome supports with attained endpoints. Allow all combinations of supported outcomes, without fixing either marginal outcome distribution. Write R(z) for the mean of the lowest t mass of z, splitting ties as needed. Equivalently minimize w·z/t over 0≤w≤p with total t in (0,1]. Write U(z)=-R(-z).

For treated and control lower endpoints x,y and nonnegative span vectors d,e, evaluate either functional at (x+d,y) and (x,y+e). Their difference is the shortest covering interval's width by monotonicity and simultaneous attainability. Gaps inside supports do not affect these extremes. Holding the spans fixed while allowing arbitrary translations separately for each atom and arm gives these exact width extrema.

| Functional | Minimum width | Maximum width |
|---|---|---|
| R(treated) − R(control) | R(d)+R(e) | U(d)+U(e) |
| R(treated − control) | R(d+e) | U(d+e) |

Indeed the minimum of linear functions R is superadditive, so R(d) ≤ R(x+d)−R(x) ≤ U(d). Both bounds hold with equality at x=0 and x=−d respectively. For the joint functional apply this to baseline x−y−e and span d+e. For example, if each of two equally weighted atoms has unit uncertainty in a different arm and t=1/2, the joint width is always 1 while the contrast width can range from 0 to 2.

If only a mass r has span D and the rest has zero span, the maximum one-arm width is min(D,rD/t). Lean verifies the two-atom construction, the general weighted upper bound, and both translation formulas. These results concern partial support data and do not impose observed marginal laws or restrictions on outcome coupling.
