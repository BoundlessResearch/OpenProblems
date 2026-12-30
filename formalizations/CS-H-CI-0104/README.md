# Detecting imbalance in matched dose indicators

Bin Huang · ORCID 0009-0003-6759-8393 · OpenAI Codex assisted.

[Boundless Research TST-7](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0104.json) asks for power and minimax error against a stated alternative. Following [Imbens (2000)](https://doi.org/10.1093/biomet/87.3.706), fix one level of a multivalued treatment and use its indicator. Match on an externally specified candidate score for that level. Order subjects by a prespecified covariate, independently of realized treatment. Assume independent assignments conditional on the covariates and condition on discordance within each of n disjoint pairs.

For pair propensities a,b in (0,1), the first subject has conditional probability s=a(1-b)/(a(1-b)+b(1-a)) of receiving the level. Balance gives fair independent orientations. The two alternatives specify s across pairs or its simultaneous reversal 1−s. The pattern must be fixed before seeing the orientations. The result concerns the conditional experiment only.

Let P,Q,R be the null and two alternative product masses on orientation strings. Reject where M=(Q+R)/2 exceeds P. For randomized tests the minimum of type I error plus the larger type II error equals the sum of min(P,M) over strings. Averaging the two misses gives a lower bound and global reversal equalizes them for the stated test.

For any two distinct indices i,j the gap below one is at least |(2s_i−1)(2s_j−1)|/2 by the product moment of the signed orientations. The gap is strictly positive exactly when at least two pairs depart from fairness. With at most one such pair the mixture equals P.

## Prespecified size

For any 0 < α < 1 let f be the minimax sum-error test above, u its null rejection probability, and set

    g(x) = α + min(α,1−α) · (f(x)−u).

This randomized test takes values in [0,1] and has null rejection probability α. Its smaller power against the two alternatives is α plus min(α,1−α) times the gap below one. Conversely, any level-α rule with both powers above α has sum error below one. For interior pair propensities s=1/2 exactly when a=b, and exchanging a,b reverses s. Hence such a rule exists exactly when at least two distinct pairs have unequal within-pair propensities. This is an existence and detectability result, without a claim that g maximizes power among level-α tests. Independent unknown directions per pair lie outside the specified alternative.
