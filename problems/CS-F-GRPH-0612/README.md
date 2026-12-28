# Does every graph satisfy $f_{oe}(G)\ge f_o(G)/2$ for induced subgraphs with prescribed degree parity?

## Question

For a finite simple graph $G$ and a labelling $\ell:V(G)\to\{\mathrm{even},\mathrm{odd}\}$ let $h_\ell(G)$ be the maximum order of an induced subgraph $G[S]$ in which every vertex $v\in S$ has degree (inside $G[S]$) of parity $\ell(v)$. Let $f_o(G)=h_{\mathbf 1}(G)$ be the maximum order of an induced subgraph with all degrees odd, and let $f_{oe}(G)=\min_\ell h_\ell(G)$ be the worst-case value over all labellings. Does every finite simple graph $G$ satisfy $f_{oe}(G)\ge f_o(G)/2$ (equivalently $2\,f_{oe}(G)\ge f_o(G)$)?

## Known

Jiangdong Ai, Qiwen Guo, Gregory Gutin, Yiming Hao and Anders Yeo ("Large induced subgraphs with prescribed degree parity", arXiv:2509.01428, September 2025; v2 June 2026) generalise the Caro conjecture (proved by Ferber and Krivelevich) that every graph without isolated vertices has a linearly sized induced subgraph with all degrees odd. They give a pointwise lower bound on $h_\ell(G)$ yielding a linear lower bound on $f_{oe}(G)$, sharp bounds for $K_t$-minor-free graphs via proven cases of Hadwiger\'s conjecture, and state verbatim: "Finally, we conjecture that $f_{oe}(G)\ge f_o(G)/2$ for all graphs $G$", confirming it for all trees and complete multipartite graphs. Since $f_{oe}(G)\le f_o(G)$ always and graphs with $f_o(G)=2f_{oe}(G)$ exist, the factor $1/2$ cannot be improved in general. The general ratio remains open: 2026 follow-ups improve only absolute linear lower bounds on $f_{oe}$ -- $2n/21$ (arXiv:2607.16424), further odd / odd-even bounds (arXiv:2608.02339) and a tight $2/7$ bound for maximum degree $4$ (arXiv:2511.15489) -- not the $f_o/2$ ratio. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Large induced subgraphs with prescribed degree parity](https://arxiv.org/abs/2509.01428)
