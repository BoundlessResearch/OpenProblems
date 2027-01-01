# Complete Complexity Dichotomy for Pure Nash Equilibrium Existence in Network Public Goods Games Across All Binary Best-Response Patterns

## Question

In a public goods game on an undirected graph $G = (V, E)$ specified by a binary best-response pattern $T : \mathbb{N} \to \{0, 1\}$, each vertex $v \in V$ chooses an action $x_v \in \{0, 1\}$ and is in equilibrium if $x_v = T\!\left(\sum_{u \in N(v)} x_u\right)$, where $N(v)$ is the open neighborhood of $v$. Given $T$, the decision problem $\mathrm{PNE}(T)$ asks whether an input graph $G$ possesses a non-trivial pure Nash equilibrium. Gilboa and Nisan (arXiv:2207.04238v1, SAGT 2022) answer a question of Papadimitriou and Peng (2021) by proving NP-completeness for a broad family of patterns $T$ while discovering a polynomial-time algorithm for a specific simple pattern, and leave open a complete classification. Establish a complete computational complexity dichotomy characterizing exactly which binary patterns $T : \mathbb{N} \to \{0, 1\}$ (or finite-support / ultimately periodic patterns) yield polynomial-time solvable $\mathrm{PNE}(T)$ versus NP-complete $\mathrm{PNE}(T)$, and determine whether any pattern exhibits intermediate complexity assuming $\mathrm{P} \ne \mathrm{NP}$.

## Known

Public goods games on networks model decentralized provision of scientific infrastructure, distributed sensing, and multi-agent cooperation under local spillover utilities. Gilboa and Nisan (arXiv:2207.04238v1, SAGT 2022) establish both new NP-completeness reductions and a surprising polynomial-time algorithm for specific best-response patterns, leaving open a full complexity characterization across all patterns $T$.

As stated in the primary source: "We leave open the goal of characterizing the complexity for all patterns."

## Sources

- [Complexity of Public Goods Games on Graphs (arXiv:2207.04238)](https://arxiv.org/abs/2207.04238)
