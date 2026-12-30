# Estimating sharp lower-tail effect widths from sampled strata

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted.

[Boundless Research B8](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0061.json) concerns statistical error in the width itself. We study lower CVaR of individual treatment effects as distinguished from contrasts of marginal tails in [Kallus](https://arxiv.org/abs/2201.05893). The support model follows our [F8 note](https://github.com/benny108/OpenProblems/tree/8db71ad64f1d402aa2b07ff16e3a9710abed1c1d/research/CS-H-CI-0076/). Here the atom probabilities are unknown. Observe n independent stratum labels with common law P. Within each stratum the effect has known attainable endpoints l and u, with all endpoint choices allowed simultaneously. No fixed outcome marginals are assumed.

Write R for the mean of the lowest t mass, splitting ties. Monotonicity and endpoint attainability give sharp width W = R(u) − R(l). Express l = c − Σ a_j B_j and u = d − Σ b_j B_j, where each B_j indicates a lower level set of every endpoint using that term. For any finite endpoint vector, use the maximum as intercept and each successive level gap as a coefficient on its lower cut. Pool both lists, combining identical cuts and padding missing terms with zero. Let V = Σ |a_j−b_j| for this representation. Common jumps cancel.

A minimizing tail allocation must exhaust each strict lower cut up to mass t. Otherwise shifting positive weight from above the cut to unused mass below lowers its cost. Thus

    W = d − c + Σ (a_j−b_j) min(1, P(B_j)/t).

Substitute empirical frequencies. Each clipped frequency has mean squared error at most min(1,1/(nt)) by contraction with factor 1/max(t,P(B_j)) and the Bernoulli variance. Bounding cross terms gives overall MSE at most V² min(1,1/(nt)), without independence across cuts.

For any budget D ≥ 0 take two strata with lower endpoints −D and 0 and both upper endpoints 0. Then V=D and W=D min(1,p/t), where p is the first mass. Against every estimator some p forces MSE at least D² min(1,1/(nt))/128. The proof compares p=t/2 and p=t/2−t sqrt(min(1,1/(nt)))/4 via product affinity. This matches the upper rate over the class V≤D. A fixed support geometry can have smaller risk.

Lean 4.36.0 checks Tail.layers, Tail.widthRate and Tail.widthLower in Width.lean.
