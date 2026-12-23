# For $p<1$, does the $p$-mean densest subgraph problem admit a polynomial-time approximation ratio better than $1/2$?

## Question

For a graph $G=(V,E)$ and nonempty $S\subseteq V$ let $d_S(v)$ be the degree of $v$ in $G[S]$ and $M_p(S)=\big(\frac1{|S|}\sum_{v\in S}d_S(v)^p\big)^{1/p}$ (for $p=0$ the geometric mean of the degrees). The $p$-mean densest subgraph problem asks for $S$ maximizing $M_p(S)$. For every fixed $p<1$, is there a constant $\alpha_p>1/2$ and a polynomial-time algorithm that returns $S$ with $M_p(S)\ge\alpha_p\max_{S^*}M_p(S^*)$?

## Known

Chandrasekaran, Chekuri, Torres and Zhu, "On the Generalized Mean Densest Subgraph Problem: Complexity and Algorithms" (APPROX/RANDOM 2024, LIPIcs 317, 9:1-9:21; arXiv:2306.02172) prove NP-hardness for every $p\in(-\infty,1)$ (answering Veldt, Benson and Kleinberg), APX-hardness of the weighted version for $p\in(0,1)$, and show that both the maxcore peeling algorithm and an optimal densest subgraph are $1/2$-approximations for every $p<1$, with instances where both achieve only $1/2$. For $p\ge1$ the problem is polynomial-time solvable (supermodularity), $p=1$ is the densest subgraph problem and $p=-\infty$ the maxcore problem. Conclusion, quoted verbatim: "Secondly, can we improve the approximability of p-mean DSG for p ∈ (−∞, 1)? ... We leave it here as an interesting open problem." The arXiv version has the wording "It is important to obtain tight approximation bounds for p-mean DSG that closes that gap between 1/2 and (1-delta)". The source asks the question for the whole range; the precise statement here (a ratio above $1/2$ for every fixed $p<1$, possibly depending on $p$) is the full positive answer: beating $1/2$ only for some $p$ would be partial progress, and $(1/2+\varepsilon)$-hardness for some fixed $p$ would refute it. arXiv:2310.11377 gives a $2^{1/p}$-type peeling bound for $0<p<1$, worse than $1/2$. Related site entries: CS-E-DM-0013 (Greedy++ for $p=1$), CS-E-STRM-0049 and CS-E-STRM-0074 (directed densest subgraph). arXiv queries ("p-mean densest subgraph"; ti:"generalized mean densest subgraph") and a web search in December 2026 found no improvement.

## Sources

- [On the Generalized Mean Densest Subgraph Problem: Complexity and Algorithms](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2024.9)
- [On the Generalized Mean Densest Subgraph Problem: Complexity and Algorithms (arXiv version)](https://arxiv.org/abs/2306.02172)
