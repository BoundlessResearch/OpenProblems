# Can the inclusive proportional-average guarantee in temporal approval voting be computed in polynomial time?

## Question

All approval sets $A_{ir}$ for $n$ voters over a common finite nonempty candidate set in each of $T$ rounds are given in advance. Choose one candidate per round, allowing repetitions. Let $u_i$ count the rounds in which voter $i$ approves the chosen candidate. Put $h_r(S)=\max_c|\{i\in S:c\in A_{ir}\}|$.

Is there a polynomial-time algorithm producing an outcome for which every nonempty voter subset $S$ satisfies $\max_{i\in S}u_i\ge\lfloor\sum_{r=1}^T h_r(S)/n\rfloor$? In particular equality at a positive integer threshold must be honored.

## Known

Proposition 5.4 establishes existence. A violation at positive integer level $b$ can be checked using the whole set of voters with satisfaction below $b$, since enlarging a group weakly increases each $h_r$. This gives polynomial verification.

The efficient FJR+ guarantee in this paper already handles nonintegral thresholds. At integer boundaries the potential argument need not yield a polynomial improvement step. The question specifically concerns equation (2), not ordinary FJR.

## Sources

- [Full Justified Representation in Temporal Voting: Efficient Computation and Verification](https://arxiv.org/abs/2609.35826), arXiv:2609.35826 (2026), equation (2), Proposition 5.4 and discussion.
