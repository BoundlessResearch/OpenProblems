# Does every infinite Cayley graph of polynomial growth have additive spanner cost $C_{\mathrm{add}}(G)=1$?

## Question

Let $G=(\Gamma,S)$ be the Cayley graph of a finitely generated group with finite symmetric generating set $S$. A spanning subgraph $H$ is an additive $L$-spanner if $d_G(g,h)\le d_H(g,h)\le d_G(g,h)+L$ for all $g,h\in\Gamma$. Spanners are required to be invariant: the law of $H$ is invariant under all graph automorphisms (equivalently under left translations). The additive spanner cost is $C_{\mathrm{add}}(G)=\inf_{L}\inf_{H}\tfrac12\,\mathbb{E}[\deg_H(e)]$, the infimum over $L$ and invariant additive $L$-spanners $H$ of half the expected degree at the root $e$. Since any infinite connected graph has mean degree at least $2$, always $C_{\mathrm{add}}(G)\ge 1$. Question: does every infinite Cayley graph of polynomial growth satisfy $C_{\mathrm{add}}(G)=1$?

## Known

From the source abstract (arXiv:2611.32607):

> "How sparse can a Cayley graph become if we retain all its vertices and allow distances to increase by at most a fixed additive constant?"


Benjamini (arXiv:2611.32607v1, Section 10, Open Problem 1) introduces the additive spanner cost and its cost spectrum for group actions, measuring density by half the mean degree (counting the two ends of an edge). He shows that infinite Cayley graphs of polynomial growth admit sparse sublinear-error spanners via multiscale nets, while certain virtually class-two (and class-three) nilpotent Cayley graphs exhibit rigid obstructions for periodic spanners; one four-regular nilpotent example is shown to realise costs in $[1,2]$. Whether the infimum is exactly $1$ throughout the polynomial-growth (equivalently, by Gromov's theorem, virtually nilpotent) class is left open, together with a companion question on whether the fixed-error excess $s_G(L)$ is of order $L^{-D}$ for virtually class-two nilpotent groups of growth degree $D>1$. Classical additive-spanner questions for finite graphs concern sparsity versus additive error rather than invariant random subgraphs of group actions; see CS-B-ROUT-0010 ($+4$ additive spanners), CS-B-ROUT-0047 (additive error at $O(n)$ edges) and CS-B-ROUT-0034 ($(\alpha,\beta)$-spanners). No 2025-2026 resolution was found in arXiv or web searches in December 2026.

## Sources

- [Sparse Additive Spanners and the Cost Spectra of Group Actions](https://arxiv.org/abs/2611.32607)
