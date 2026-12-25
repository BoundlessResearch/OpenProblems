# Pătraşcu–Roditty space lower bound conjecture for constant-time set-disjointness queries over a polylogarithmic universe

## Question

Let $A_1,\dots,A_N$ be subsets of a universe of size $U=\mathrm{polylog}(N)$, stored in a static data structure of $S$ words of $w=O(\log N)$ bits. A set-disjointness query $(i,j)$ asks whether $A_i\cap A_j=\varnothing$ and is answered by an adaptive cell-probe decision tree of depth $t$ fixed in advance. The conjecture of Pătraşcu and Roditty is: for every constant number of probes $t$, does answering set-disjointness queries over a polylogarithmic universe require space $N^{2-o(1)}$ (in Pătraşcu and Roditty's sharper form, $\tilde\Omega(N^2)=N^2/\mathrm{polylog}(N)$)?

## Known

The conjecture is Conjecture 1 of M. Pătraşcu and L. Roditty, "Distance Oracles beyond the Thorup–Zwick Bound" (2010); it underlies space lower bounds for approximate distance oracles. S. Garg, S. He, Y. Li, P. A. Papakonstantinou and X. Yang (arXiv:2609.18024v1, "Systematic Data Structure Lower Bounds via the Query-with-Sketch Model") state in their abstract that "our results provide new unconditional evidence toward a conjecture of Pătraşcu and Roditty (2010) on the space required for constant-time set-disjointness queries"; they prove only a systematic / linear-universe analogue and recall the original conjecture as open in their Section 1.1. A December 2026 search of arXiv (abs:Pătraşcu AND abs:Roditty; abs:"set disjointness" AND abs:"cell probe"; abs:"set disjointness" AND abs:"distance oracle") and the web found no resolution. Related site entries, both related but distinct: CS-F-CPLX-0257 (the Strong SetDisjointness word-RAM space–time trade-off, where the total input size is $N$) and CS-A-SYS-0028 (the multiphase problem).

## Sources

- [Systematic Data Structure Lower Bounds via the Query-with-Sketch Model](https://arxiv.org/abs/2609.18024)
