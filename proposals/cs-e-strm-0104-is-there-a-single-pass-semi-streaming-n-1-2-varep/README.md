# Is there a single-pass semi-streaming $n^{1/2-\varepsilon}$-coloring of 3-colorable graphs in adversarial streams?

## Question

In the single-pass insertion-only adversarial graph streaming model the edges of a 3-colorable simple $n$-vertex graph arrive one by one in adversarial order (each undirected edge appearing exactly once), and a randomized semi-streaming algorithm ($\widetilde O(n)=O(n\,\mathrm{polylog}\,n)$ bits of memory) must output a proper coloring with probability at least $2/3$. Is there a constant $\varepsilon>0$ and such an algorithm that outputs, with probability at least $2/3$, a proper $O(n^{1/2-\varepsilon})$-coloring?

## Known

Assadi, Sundaresan, and Yazdanyar ("Coloring Graphs with Few Colors in the Streaming Model", SODA 2026 / arXiv:2510.18177, Section 1.2) pose Open Problem 2: “Is it possible to obtain an $n^{1/2-\varepsilon}$-coloring of 3-colorable graphs, for some constant $\varepsilon>0$, via semi-streaming algorithms in adversarial streams?” They give a single-pass dynamic-stream semi-streaming algorithm using $\widetilde O(\sqrt n)$ colors on 3-colorable graphs and prove a matching lower bound (semi-streaming algorithms cannot distinguish 3-colorable from $n^{1/2-o(1)}$-colorable graphs), which is optimal in dynamic streams; the insertion-only upper-bound question is open.

Sergio Thoumi ("Improved Space Bounds for Promise Graph Coloring in Adversarial Streams", arXiv:2610.24644, v1 17 October 2026, v2 11 December 2026 — an unrefereed preprint, with Theorem 10 / Appendix A obtained with GPT Astra) addresses the decision variant in insertion-only adversarial streams (distinguishing $\chi(G)\le3$ from $\chi(G)>\lceil n^{1/3}
ceil$ in $O(n\log^5 n)$ space) and gives an $O(n^{3/2}\log(n/\varepsilon)\log n)$-bit 6-coloring algorithm (Theorem 4), leaving the semi-streaming search/coloring problem open. As of December 2026, no single-pass semi-streaming $O(n^{1/2-\varepsilon})$-coloring algorithm is known in insertion-only adversarial streams. This is distinct from the general non-streaming few-colors problem CS-F-ALG-0005, and from streaming coloring entries CS-E-STRM-0001 ($(\Delta+1)$ determinism/randomness separation) and CS-E-STRM-0095 (deterministic $O(\Delta)$-coloring passes). The Lean statement allows free public randomness (not counted in space) and an oblivious adversary (graph and stream fixed before the random seed), and requires each undirected edge to appear in the stream in at most one orientation.

## Sources

- [Coloring Graphs with Few Colors in the Streaming Model](https://arxiv.org/abs/2510.18177)
- [Improved Space Bounds for Promise Graph Coloring in Adversarial Streams](https://arxiv.org/abs/2610.24644)
