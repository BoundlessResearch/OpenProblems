# Does $(\tfrac12-\varepsilon)$-approximating Max-DiCut by single-pass sketching need $n^{1/2+\delta}$ space?

## Question

A single-pass sketching algorithm with $s$ bits of space for $n$-vertex Max-DiCut is given by $\mathtt{Compress}:\text{edges}\to\{0,1\}^s$ and $\mathtt{Compose}:\{0,1\}^s\times\{0,1\}^s\to\{0,1\}^s$, with state update $S\mapsto\mathtt{Compose}(S,\mathtt{Compress}(e))$ and $\mathtt{Compose}$ associative on compressed edges, followed by an output map. It $\alpha$-approximates Max-DiCut if, with probability at least $2/3$, it outputs a value in $[\alpha\cdot\mathrm{val},\mathrm{val}]$ on every directed edge stream. Here $\mathrm{val}$ is the largest fraction of edges $(u,v)$ with $x_u=0,x_v=1$ over assignments $x$. Do there exist $\varepsilon,\delta>0$ such that every single-pass sketching algorithm that $(\tfrac12-\varepsilon)$-approximates Max-DiCut uses $\Omega(n^{1/2+\delta})$ space?

## Known

Singer (Nine lower bound conjectures on streaming approximation algorithms for CSPs, arXiv:2510.10714, §7, Conjecture 9): "There exist constants ε, δ > 0 such that every single-pass sketching algorithm which (1/2 − ε)-approximates Max-DiCut uses Ω(n^{1/2+δ})." Known upper bounds: $0.485$ in $\widetilde O(\sqrt n)$ space (Saxena–Singer–Sudan–Velusamy, 2023). $(\tfrac12-\varepsilon)$ in $\widetilde O(n^{1-\delta})$ space on bounded-degree graphs (SSSV, Theorem 7.2 of the column), extended to general graphs by Azarmehr, Behnezhad, Ferrante and Saneian (Half-Approximating Maximum Dicut in the Streaming Setting, arXiv:2512.22729) and by Azarmehr, Behnezhad and Ferrante (Single-Pass Streaming CSPs via Two-Tier Sampling, arXiv:2604.01575). All of these are consistent with the conjecture. Searches of arXiv (Max-DiCut with streaming; Max-DiCut and dicut in titles) and a web search in December 2026 found no matching lower bound. Related site entries: CS-E-STRM-0094 (sublinear-space streaming for Max-CSP gap problems, which uses the two-tier sampling bound), CS-E-STRM-0013 (Conjecture 1 of the same column, random-order Max-Cut) and CS-F-OPT-0018 (oblivious Max-DiCut algorithms).

## Sources

- [Nine lower bound conjectures on streaming approximation algorithms for CSPs](https://arxiv.org/abs/2510.10714)
- [Half-Approximating Maximum Dicut in the Streaming Setting](https://arxiv.org/abs/2512.22729)
- [Single-Pass Streaming CSPs via Two-Tier Sampling](https://arxiv.org/abs/2604.01575)
