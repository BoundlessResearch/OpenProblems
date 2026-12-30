# Can randomized strategyproof facility location beat the square-root-of-two barrier on the augmented line?

## Question

For $n\ge2$ agents with true points $(x_i,0)$ on a line, reports are restricted to that line but a single facility $Y$ may be placed anywhere in the Euclidean plane. Each agent minimizes expected Euclidean distance from her true point and truthful reporting must minimize it for every fixed profile of other reports.

Does there exist a randomized rule family and a universal $\rho<\sqrt{2}$ such that $\mathbb E[\max_i d((x_i,0),Y)]\le \rho(\max_i x_i-\min_i x_i)/2$ on every profile? Impose neither scale nor translation invariance.

## Known

The deterministic optimum is $\sqrt{2}$, attained by placing the facility above the midpoint at a height equal to half the range. Section 4.1.2 gives the same obstruction for randomized rules under translation and scale invariance.

Only the input reports lie on the line. Projecting an off-line outcome back onto it changes incentives. The challenge is to decide whether removing the invariance assumptions creates a genuine improvement in expected maximum distance.

## Sources

- [Improved Lower Bounds and Output Augmentation for Facility Location Mechanisms](https://arxiv.org/abs/2607.20196), arXiv:2607.20196 (2026), Sections 4.1.1 and 4.1.2 and the conclusion.
