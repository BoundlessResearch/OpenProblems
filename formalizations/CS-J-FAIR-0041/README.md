# Joint fairness on empirical score populations

[Fair OP-B3](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0041.json)
asks for necessary and sufficient conditions and the full Pareto frontier.
The entry names Xu and Strohmer. We follow their
[Wasserstein disparity and squared loss formulation](https://arxiv.org/abs/2401.07174)
(Definition 2.1 and Problem 2) for finite empirical laws. We allow arbitrary
weights and examine every deterministic bounded score assignment. No
regularity of densities or uniqueness of an optimal transport map is needed.

## Conventions

* A site is a distinguishable input to the score transformation. Use a
  single site for inputs forced to share a score, or impose a zero cap.
  Matched prompts may occupy different sites. Coordinates can encode
  several evaluation criteria. All raw and processed scores lie in the
  unit cube. Conditional site laws can have zeros, ties and unequal masses.
* In the cost vector, the false index is the mean square displacement,
  the true index is squared disparity, and each ordered edge has the
  squared Euclidean difference of processed scores. These are exactly
  the sums of squared residuals in the two row types of `rows`.
* More precisely, the true index evaluates a chosen family of couplings.
  Minimizing over it gives the prior-weighted average of squared W2
  distances. The plans for distinct group pairs are independent. Any
  site coupling pushes forward to a score coupling. Conversely, split
  each transported score-pair mass proportionally to the two conditional
  site masses inside the corresponding fibers. Only positive-mass fibers
  need splitting. Hence ties do not change this interpretation.
* For Lipschitz fairness set scale to squared input distances and the
  third cap to the squared Lipschitz constant. For a fixed neighborhood
  one may instead use the general budget vector with the squared tolerance
  on neighbors and dimension d on all other pairs. The latter cap always
  holds in a d-dimensional unit cube. Lower is better on all axes.
  Tracking distortion distinguishes a meaningful repair from a constant
  score. It also permits checking whether an optimum obtained without
  individual constraints remains attainable after adding those constraints.

## Result

A coupling family is rigid if its zero entries and the marginal equations
determine it uniquely among nonnegative plans. There are finitely many
such families. Test each family separately. For every nonnegative cost
multiplier z and real residual vector s, compare the weighted budgets
with `Data.lower`. This explicit expression uses the original scores and
the plan, plus a sum of negative parts of linear coefficients. It contains
no processed scores. Feasibility holds exactly when some family passes
all comparisons. Each failing family admits a strict witness.

The proof reduces support along a cost-nonincreasing direction, then
separates a closed convex upper image for each fixed family. A segment
identity at a weighted minimum makes the affine lower bound exact.
Finally a feasible triple is efficient exactly when every single-axis
decrease fails on every rigid family. No convexification across plans or
strict-feasibility assumption is used. This is an exact characterization,
with potentially exponential plan enumeration. It does not address
nonatomic populations.

Bin Huang (@benny108). OpenAI Codex assisted with derivation,
formalization, checking and writing.
