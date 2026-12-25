# Do the optimal asymptotic weighted edge-coloring coefficients coincide, $c_{\mathrm{gen}}=c_{\mathrm{bip}}$?

## Question

For a loopless multigraph $G$ with edge weights in $(0,1]$ let $\mathrm{bp}(G)$ be the local bin-packing bound (the maximum over vertices of the number of unit bins needed to pack the incident edge weights) and let $\chi'_w(G)$ be the least number of colors in a proper weighted edge coloring (each color class has total incident weight at most $1$ at every vertex). Let $c_{\mathrm{bip}}$ (resp. $c_{\mathrm{gen}}$) be the least constant $c$ such that every bipartite (resp. every loopless) such $G$ satisfies $\chi'_w(G)\le(c+o(1))\,\mathrm{bp}(G)$. Is $c_{\mathrm{gen}}=c_{\mathrm{bip}}$?

## Known

Gajjala and Khan ("Asymptotically Optimal Weighted Edge Colorings via Local Bin Packing", arXiv:2611.03190, 2 Nov 2026) prove every simple graph admits a coloring with $(1+o(1))\,\mathrm{bp}(G)$ colors and study the weighted multigraph setting via local bin packing. In Section 6.2 they pose, verbatim: "It remains an open question whether the optimal asymptotic coefficients for bipartite and general multigraphs coincide, i.e., whether $c_{\mathrm{gen}}=c_{\mathrm{bip}}$." They derive the bounds $1\le c_{\mathrm{gen}}/c_{\mathrm{bip}}\le3/2$. This problem is from the same paper as site entry CS-B-NET-0079, which states the Chung–Ross exact conjecture $\chi'_w(G)\le 2\,\mathrm{bp}(G)-1$ for bipartite weighted multigraphs; that is an exact (non-asymptotic) bound, whereas the present record is the equality of the asymptotic coefficients and is a distinct question. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Asymptotically Optimal Weighted Edge Colorings via Local Bin Packing](https://arxiv.org/abs/2611.03190)
