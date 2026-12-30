# Does Weighted Recursive Copeland have metric distortion at most five for monotone position weights?

## Question

Each voter ranks the candidates by nondecreasing distance in a common unknown metric, with ties broken to give strict rankings. Voter $v$ has known nonnegative weights $w_{v1}\ge\cdots\ge w_{vm}$ for the positions of an output permutation. Its cost is $\sum_{v,j} w_{vj}d(v,\sigma_j)$.

At position $j$, form a tournament on remaining candidates by pairwise majority using voter weights $w_{vj}$, breaking ties arbitrarily. Append a maximum-outdegree candidate and remove it. A zero-total-weight suffix can be filled arbitrarily. Is the resulting cost always at most five times the minimum permutation cost, for all tie choices?

## Known

Theorem 11 proves seven. Weighting only the first position recovers the single-winner obstruction at five. Other recursive rules attaining smaller factors do not bound this particular rule.

Removing a winner changes the available set for every subsequent tournament. A one-round comparison may depend on a candidate already used at a more heavily weighted position. The challenge is to account for those dependencies across positions.

## Sources

- [Metric Distortion of Social Welfare Functions](https://arxiv.org/abs/2608.21790), arXiv:2608.21790 (2026), Section 3.3, Theorem 11 and future work.
