# Does Generalized Min-Sum Set Cover admit a polynomial-time 4-approximation?

## Question

In Generalized Min-Sum Set Cover (GMSSC) we are given vertices $V=\{1,\dots,n\}$ and hyperedges $e\subseteq V$ with covering requirements $1\le k_e\le|e|$. An ordering of $V$ covers $e$ at the first time $t$ by which $k_e$ vertices of $e$ have appeared; the goal is an ordering minimising the total cover time of all hyperedges. Is there a polynomial-time algorithm that always outputs an ordering of total cover time at most $4$ times the optimum?

## Known

Bansal, Gupta and Krishnaswamy gave the first constant factor (485), improved to 28 (Skutella and Williamson) and 12.4 (Im, Sviridenko and van der Zwaan). Bansal, Batra, Farhadi and Tetali (Improved Approximations for Min Sum Vertex Cover and Generalized Min Sum Set Cover, arXiv:2007.09172v1, SODA 2021) obtained 4.642 by applying a kernel to an LP solution followed by randomized rounding, and wrote: "We do not pursue further optimizations as 4.509 seems a natural bottleneck for our approach, as even assuming the best possible function $P(\gamma)=\exp(-\gamma)$, Theorem 17 only gives a 4.509 approximation (and hence additional ideas will be needed to get a 4-approximation, assuming this is possible)." Bhangale and Zhang (A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover, arXiv:2605.10031, ICALP 2026) reach exactly this bottleneck, describing their analysis as narrowing "the gap toward the lower bound of 4-approximation assuming P$\neq$NP". The lower bound is Feige, Lovász and Tetali's $(4-\varepsilon)$-hardness for Min-Sum Set Cover (all $k_e=1$), for which their greedy algorithm is a 4-approximation. A December 2026 arXiv search (abstract query "generalized min sum set cover", title query "min sum set cover") and a web search found no 4-approximation for GMSSC.

## Sources

- [Improved Approximations for Min Sum Vertex Cover and Generalized Min Sum Set Cover](https://arxiv.org/abs/2007.09172)
- [A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover](https://arxiv.org/abs/2605.10031)
