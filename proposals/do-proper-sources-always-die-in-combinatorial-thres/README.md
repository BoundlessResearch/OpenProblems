# Do proper sources always die in combinatorial threshold-linear networks?

## Question

Let $G$ be a loopless directed graph on $[n]$ and let $\delta>0$, $\theta>0$, $0<\varepsilon<\delta/(\delta+1)$. The combinatorial threshold-linear network (CTLN) is $\dot x_i=-x_i+\big[\sum_m W_{im}x_m+\theta\big]_+$ with $W_{ii}=0$, $W_{im}=-1+\varepsilon$ if $m\to i$ and $W_{im}=-1-\delta$ otherwise. A proper source is a vertex $j$ with no incoming edges and at least one outgoing edge. Does $x_j(t)\to0$ as $t\to\infty$ for every proper source $j$ and every solution?

## Known

Open question 13 in Curto and Morrison, Graph rules for recurrent neural network dynamics: extended version (arXiv:2301.12638; Notices AMS 2023): proper sources "always seem to die" in simulations, "but the general conjecture remains open". By the sources graph rule a proper source lies in the support of no fixed point. Lienkaemper's thesis (arXiv:2209.07583) proves that some source dies, not every proper source. Other conjectures from the same programme have recently failed, though they do not concern sources: Geneson (arXiv:2511.05517) refutes the conjecture of Curto et al. that every stable fixed point of a TLN is minimal, and Liu (arXiv:2612.00072) shows that no dimension-independent parameter threshold rescues the (already disproved) target-free clique conjecture for CTLNs. Nearest site entry: CS-J-CB-0025. arXiv and web searches (2025-2026) found nothing on proper sources.

## Sources

- [Graph rules for recurrent neural network dynamics: extended version](https://arxiv.org/abs/2301.12638)
- [Combinatorial geometry of neural codes, neural data analysis, and neural networks](https://arxiv.org/abs/2209.07583)
- [Stable non-minimal fixed points of threshold-linear networks](https://arxiv.org/abs/2511.05517)
- [Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks](https://arxiv.org/abs/2612.00072)
