# Does Balanced $k$-Median admit a PTAS in fixed-dimensional Euclidean space?

## Question

Given $n$ points $V\subset\mathbb R^d$ and an integer $k$ (part of the input), choose $k$ centers $c_1,\dots,c_k\in V$ and a partition of $V$ into clusters $C_1,\dots,C_k$ minimising $\sum_{i=1}^k |C_i|\sum_{v\in C_i}\lVert v-c_i\rVert_2$. For every fixed dimension $d\ge2$ and every $\varepsilon>0$, is there a polynomial-time algorithm computing a solution of cost at most $(1+\varepsilon)$ times the optimum?

## Known

Behsaz, Friggstad, Salavatipour and Sivakumar, "Approximation Algorithms for Min-Sum k-Clustering and Balanced k-Median" (Algorithmica, "2019"; ICALP 2015), give an $O(\log n)$-approximation for Balanced $k$-Median in general metrics, an exact algorithm on line metrics and a QPTAS in metrics of constant doubling dimension, which include fixed-dimensional Euclidean spaces. Section 5, quoted verbatim: "A PTAS for BkM in Euclidean metrics or, more generally, doubling dimension metrics seems quite plausible but even obtaining a constant-factor approximation in such cases is an interesting open problem." Karthik C. S., Lee, Rabani, Schwiegelshohn and Zhou (arXiv:2610.15148, "2026-10-10") still cite only the $O(\log n)$ bound and the low-dimensional QPTAS of Naderi, Rezapour and Salavatipour (ESA 2023) for the closely related min-sum problem, and prove sublinear-time lower bounds for balanced 2-median. An $\alpha$-approximation for Balanced $k$-Median gives a $2\alpha$-approximation for min-sum $k$-clustering in metrics. Related site entry: CS-E-DM-0010 (constant-factor approximation for metric min-sum $k$-clustering). arXiv queries ("balanced k-median"; ti: balanced, median and PTAS) and a web search in December 2026 found no PTAS or constant-factor approximation for the Euclidean case.

## Sources

- [Approximation Algorithms for Min-Sum k-Clustering and Balanced k-Median](https://sites.ualberta.ca/~mrs/research/bkm-journal3.pdf)
- [A Fixed Parameter Sublinear Time Approximation Scheme for Metric Min-Sum Clustering](https://arxiv.org/abs/2610.15148)
