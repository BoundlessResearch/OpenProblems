# Is the $\frac{1}{2e}$-quantile share unconditionally universally feasible for monotone valuations?

## Question

There are $n$ agents and $m$ indivisible goods; each agent $i$ has a monotone valuation $v_i:2^{[m]}\to\mathbb R_{\ge0}$ with $v_i(\emptyset)=0$. For $q\in(0,1)$ the $q$-quantile share of agent $i$ is the largest threshold $t$ such that, when the $m$ goods are allocated independently and uniformly at random among the $n$ agents, the value $v_i$ of $i$'s bundle is at least $t$ with probability at least $q$. Is it true that for all $n\ge2$ and $m\ge1$ and every profile of monotone valuations there exists an allocation in which every agent $i$ receives a bundle of value at least her $\frac{1}{2e}$-quantile share?

## Known

Babichenko, Feldman, Holzman and Narayan (Fair Division via Quantile Shares, STOC 2024, arXiv:2312.01874) introduce quantile shares and prove that the $1/(2e)$-quantile share is universally feasible for all monotone valuations **conditional** on a rainbow version of the Erdős Matching Conjecture, which they describe as tight up to a factor of $2$; they also show the $1/e$-quantile share is infeasible. Unconditional feasibility is established only for restricted valuation classes (additive, unit-demand, matroid-rank and, for constant $q$, general monotone). Whether the $1/(2e)$-quantile share (or any constant in $[1/(2e),1/e)$) is unconditionally universally feasible over all monotone valuations is left open. Jain, Mizgerd and Ravichandran (arXiv:2605.04300, 2026) prove an unconditional guarantee for a modified "thinned" quantile share and improve the conditional unthinned bound to $1/e$, but the unconditional feasibility of the ordinary quantile share for monotone valuations remains open. This record states the open monotone-valuation question, not the in-source unconditional additive case. Related site entries on fair division of indivisible goods include CS-J-FAIR-0054 (existence of EFX allocations for pair-demand valuations). arXiv, OpenAI and Valency searches in December 2026 found no resolution.

In the primary source ([arXiv:2312.01874](https://arxiv.org/abs/2312.01874)), the authors state verbatim: "Our main result establishes a strong connection between the feasibility of quantile shares and the classical Erdős Matching Conjecture."

## Sources

- [Fair Division via Quantile Shares](https://arxiv.org/abs/2312.01874)
