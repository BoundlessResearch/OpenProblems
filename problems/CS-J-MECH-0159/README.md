# What is the deterministic distortion of threshold approval voting with best-representative utility for nearly full committees?

## Question

There are $m$ candidates and $n$ voters, each with nonnegative utilities summing to one over candidates. Before seeing reports a deterministic rule fixes $t\ge1$ common cutoffs strictly between zero and one, all distinct. Each voter reports only the bin of each candidate under those cutoffs, with equality assigned to the higher bin. The rule returns a committee of size $k$. Welfare sums each voter's highest utility among its members.

Determine up to constant factors the optimal worst-case ratio of maximum committee welfare to achieved welfare for $1\le m-k=o(m)$, as a function of $m,k,t$, uniformly over electorate sizes. Optimize over common cutoffs and deterministic rules. Positive optimum with zero achieved welfare means infinite distortion.

## Known

The source gives a deterministic upper bound $2(2m)^{1/t}$ and matching order for the best-representative objective when the excluded set has size proportional to $m$. It singles out the almost-full regime in the conclusion.

When few candidates are excluded, an adversary has little room to hide utility entirely outside the chosen committee. The small excluded set must simultaneously be reconciled with every voter's bin report and unit-sum constraint.

## Sources

- [The Distortion of Threshold Approval Multiwinner Voting](https://arxiv.org/abs/2610.13725), arXiv:2610.13725 (2026), definition of threshold rules and concluding question on best-representative utility.
