# Complexity classification of Matching Cut and Disconnected Perfect Matching for $\mathcal{H}$-subgraph-free graphs

## Question

For every finite set of graphs $\mathcal{H}$, classify the computational complexity (`P` versus `NP`-complete) of both `Matching Cut` (deciding whether a connected graph has a matching that is an edge cut) and `Disconnected Perfect Matching` (deciding whether a connected graph has a perfect matching containing a matching cut) restricted to connected $\mathcal{H}$-subgraph-free graphs.

## Known

From the source abstract (arXiv:2212.12317):

> "The (Perfect) Matching Cut problem is to decide if a connected graph has a (perfect) matching that is also an edge cut."


- Feghali, Lucke, Paulusma, and Ries (2023) established a complete complexity dichotomy for the stricter `Perfect Matching Cut` problem on $\mathcal{H}$-subgraph-free graphs for all finite $\mathcal{H}$, and proved `NP`-completeness of `Matching Cut` and `Disconnected Perfect Matching` for bipartite graphs of arbitrarily large fixed girth and bounded maximum degree.
- Unlike `Perfect Matching Cut`, complete complexity classifications for `Matching Cut` and `Disconnected Perfect Matching` remain open for $\mathcal{H}$-subgraph-free graphs—and even for $H$-subgraph-free graphs when forbidding a single subgraph $H$.
- Subsequent work by Eagling-Vose, Martin, Paulusma, and Smith (2025) narrowed cases for $H$-subgraph-free graphs while explicitly noting the general single-$H$ and finite-$\mathcal{H}$ subgraph-free classifications remain open.

## Sources

- Carl Feghali, Felicia Lucke, Daniël Paulusma, and Bernard Ries, "Matching Cuts in Graphs of High Girth and H-Free Graphs", [arXiv:2212.12317](https://arxiv.org/abs/2212.12317), Nov 2023, Section 4, Open Problem 1.
- George Eagling-Vose, Barnaby Martin, Daniël Paulusma, and Siani Smith, "Complexity Framework For Forbidden Subgraphs V: Beyond Simple Graphs", [arXiv:2502.07769](https://arxiv.org/abs/2502.07769), Feb 2025.
