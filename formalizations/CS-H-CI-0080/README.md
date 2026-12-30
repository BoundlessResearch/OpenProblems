# Sharp conditional bounds for nominal and compound treatments

Bin Huang · [ORCID 0009-0003-6759-8393](https://orcid.org/0009-0003-6759-8393). OpenAI Codex assisted with derivation, writing, and verification.

[Boundless Research G5](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0080.json) asks for sharp sensitivity bounds with multiple treatments. [Generalized Rosenbaum bounds for treatment doses](https://arxiv.org/abs/2403.14152) incorporate dose information. This formulation permits unordered labels, including tuples of simultaneous exposures.

Let q be positive nominal scores and p positive assignment probabilities, independently across units before conditioning. For each unit i and every ordered pair of labels a,b impose

    p(i,a) q(i,b) ≤ Γ p(i,b) q(i,a),   Γ ≥ 1.

This controls the distortion of each within-unit odds ratio relative to its nominal value. Comparing two units can give a factor Γ² relative to their nominal odds contrast. This differs from imposing Γ directly across units. The model has no dose ordering or shared scalar latent score.

Condition on any nonempty finite allocation family A, e.g. all allocations with specified arm counts in each matched set. For any fixed statistic f, including a tail indicator under a sharp null, evaluate its conditional mean at each binary mask of unit-label cells. Multiply the selected nominal scores by Γ and normalize each row. The smallest and largest values over those masks are both attainable and bound every admissible conditional mean. Enumeration is exponential.

**Argument.** Divide each probability row by the smallest p/q in that row. The resulting weights are in [q,Γq], and every such weight row normalizes to a feasible law. Row normalizers cancel in conditional means. Each allocation uses a unit-label cell at most once. Centering f by the current mean gives a weighted sum that is zero and affine in each cell separately. Moving one cell at a time to a nondecreasing endpoint keeps the centered sum nonnegative. Positivity of the conditioning mass then shows that the resulting corner does at least as well. Apply the same reasoning to −f for the minimum.

Lean 4.36.0: Multi.row, Multi.cancellation, Multi.upper and Multi.sharp. The box argument generalizes the author's matched-study calculation for CS-H-CI-0106 to arbitrary allocation incidence maps.
