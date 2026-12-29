# Can polynomial-time justified representation attain risk-avoiding truthfulness degree at least n minus five?

## Question

Given $n$ approval ballots over $m$ candidates and $1\le k\le m$, select exactly $k$ candidates deterministically. Every group of at least $n/k$ voters with a common approval must have at least one voter who approves a winner. Utility counts elected candidates on the voter's true ballot.

Fix a voter, her true ballot and the reports of a subset $K$ of the other voters. A single alternative report must weakly increase her utility for every completion of the unknown ballots and strictly increase it for at least one completion to qualify as a safe profitable deviation. The degree is the smallest $|K|$ permitting such a witness, or $n$ if none exists. Can a rule meeting the representation condition guarantee degree at least $n-5$ for all parameters in time polynomial in both $n$ and $m$ with ballots listed explicitly?

## Known

The source gives a finite construction reaching $n-5$, a polynomial implementation for bounded candidate count and a general polynomial construction reaching $n-7$.

The distinction is computational. A construction that enumerates all ballot types has exponential dependence on candidate count. The information here consists of other ballots, without the separate hidden-identifier model of Section 6.

## Sources

- [Multi-Winner Elections: Justified Representation, Strategyproofness, and Risk-Avoiding Truthfulness](https://arxiv.org/abs/2608.15370), arXiv:2608.15370 (2026), Definitions 4.1–4.2, Theorems 5.18 and 5.25, Section 7.
