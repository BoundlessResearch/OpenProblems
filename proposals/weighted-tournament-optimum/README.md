# What is the optimal worst-case metric distortion of deterministic weighted-tournament rules?

## Question

Voters and candidates inhabit an unknown common metric space. Each voter reports a complete strict order consistent with increasing distance, breaking distance ties arbitrarily. For each pair of candidates a rule sees only the fraction of voters ranking the first above the second. It must deterministically select a single candidate. Candidate cost is the sum of distances to all voters.

Determine the infimum constant $D$ for which such a rule always returns a candidate of cost at most $D$ times minimum cost, uniformly over finite electorate and candidate sizes and all consistent metrics. The input matrix must come from actual rankings.

## Known

The paper gives the general lower bound 3.1828 using 17 candidates and the upper bound $1+2\sqrt{2}$ via the Path-Unblanketed Set. Its improved guarantee for five or six candidates does not control arbitrary sizes.

The issue is the information lost when individual rankings are compressed to pairwise frequencies. CS-J-MECH-0049 allows randomization and full ordinal information. Its guarantees cannot substitute for a single deterministic choice from the weighted tournament.

## Sources

- [Improved Metric Distortion Bounds for Deterministic Weighted-Tournament Voting Rules](https://arxiv.org/abs/2608.15247), arXiv:2608.15247 (2026), abstract and concluding discussion of deterministic C2 rules.
