# Is maximum restricted $t$-matching (excluding specified complete $t$-partite subgraphs) solvable in polynomial time for every fixed $t\ge2$?

## Question

Fix an integer $t\ge2$. Given a simple graph $G$, a list of forbidden complete $t$-partite subgraphs of $G$, and an integer $K$, the maximum restricted $t$-matching problem asks for a $t$-matching $M$ of $G$ (a subgraph in which every vertex has degree at most $t$) that contains none of the forbidden complete $t$-partite subgraphs and has at least $K$ edges. Is this problem solvable in deterministic polynomial time (in the size of $G$ and the forbidden family) for every fixed $t\ge2$?

## Known

Iwamasa, Kobayashi and Takazawa (arXiv:2310.20245; ESA 2024, LIPIcs vol. 308, art. 75; SIAM Journal on Discrete Mathematics 40, 2026) introduce the problem as a generalisation of finding a maximum $2$-matching without short cycles (relevant to the Hamilton cycle problem), and state: "The polynomial solvability of this generalized problem remains an open question." They give polynomial-time algorithms for two special cases — when the forbidden complete $t$-partite subgraphs are edge-disjoint, and when the input graph has maximum degree at most $2t-1$ — extending Nam (1994) and the bounded-degree ($\le t+1$) results of Bérczi–Végh (2010) and Kobayashi–Yin (2012). Without the complete-partiteness restriction the problem is NP-hard. The general case (arbitrary overlapping forbidden complete $t$-partite subgraphs, unbounded degree) is unresolved as of December 2026; arXiv, the OpenAI mathematics release and the Valency list contain no resolution. The problem is a combinatorial-optimisation / complexity question about graph matchings; no existing site entry addresses restricted $t$-matchings. (Precision note: while the abstract writes 'complete $t$-partite subgraphs', the main positive theorems are formally stated for $t$-regular complete partite subgraphs, such as $K_{t+1}$ and $K_{t,t}$, of size at most $2t$, allowing parallel edges without self-loops.)

## Sources

- [Finding a Maximum Restricted $t$-Matching via Boolean Edge-CSP](https://arxiv.org/abs/2310.20245)
