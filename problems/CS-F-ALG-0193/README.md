# PTAS for Steiner Tree Reoptimization under Single Vertex Addition

## Question

In the **Steiner tree problem** ($\mathrm{STP}$), given a connected undirected graph $G = (V, E)$ with nonnegative edge costs $c : E \to \mathbb{R}_{\ge 0}$ and a terminal subset $R \subseteq V$, the task is to find a minimum-cost tree spanning $R$. In **Steiner tree reoptimization**, we are given an initial instance $I = \langle G, c, R \rangle$, a $\rho$-approximate Steiner tree $S$ of $I$, and a locally modified instance $I' = \langle G', c', R' \rangle$, and seek a high-quality Steiner tree for $I'$ in polynomial time.

When $I'$ is obtained by adding a single new vertex $v$ (either as a terminal or as a Steiner vertex) along with its incident weighted edges, Goyal and Mömke showed that without assuming optimality of the initial tree ($\rho = 1$), any $\sigma$-approximation algorithm for reoptimization yields a $\sigma$-approximation algorithm for $\mathrm{STP}$ from scratch. Even under the assumption that $S$ is an **exact optimal** Steiner tree of $I$ ($\rho = 1$), Bilò (`LIPIcs.ICALP.2018.19`) achieved $(1 + \varepsilon)$-approximation schemes ($\mathrm{PTAS}$) for four of the six classical local modifications (terminal-to-Steiner, Steiner-to-terminal, edge cost increase, and edge cost decrease when $\rho = 1$), while vertex deletion is as hard as $\mathrm{STP}$.

**Open Problem (`LIPIcs.ICALP.2018.19`, Section 1.1 & Table 1):** Does there exist a polynomial-time approximation scheme ($\mathrm{PTAS}$)—computing a $(1 + \varepsilon)$-approximate Steiner tree for $I'$ in polynomial time for every fixed $\varepsilon > 0$—for Steiner tree reoptimization when a single vertex (terminal or Steiner) is added to the graph and an optimal Steiner tree $S$ of $I$ ($\rho = 1$) is given?

## Known

- Bilò (`LIPIcs.ICALP.2018.19`; `arXiv:1804.10791`; journal version *Algorithmica* 86, May 2024) designed polynomial-time approximation schemes ($\mathrm{PTAS}$, ratio $\rho + \varepsilon$ when $\rho \ge 1$ for edge-cost increase and Steiner-to-terminal, and $1 + \varepsilon$ when $\rho = 1$ for edge-cost decrease and terminal-to-Steiner), and noted that none of these strongly $\mathrm{NP}$-hard reoptimization variants admits an $\mathrm{FPTAS}$ unless $\mathrm{P} = \mathrm{NP}$.
- As summarized in Table 1 and Section 1.1 of `LIPIcs.ICALP.2018.19`, single vertex deletion is as hard to approximate as $\mathrm{STP}$ (Goyal and Mömke), leaving **single vertex addition** (with $\rho = 1$) as the sole unresolved local modification in Steiner tree reoptimization.

In the primary source ([arXiv:1804.10791](https://arxiv.org/abs/1804.10791)), the authors state verbatim: "{\em Reoptimization} is a setting in which we are given an (near) optimal solution of a problem instance and a local modification that slightly changes the instance."

## Sources

- Davide Bilò, "New algorithms for Steiner tree reoptimization", *ICALP 2018*, [LIPIcs.ICALP.2018.19](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2018.19) ([arXiv:1804.10791](https://arxiv.org/abs/1804.10791); *Algorithmica* 86, 2024), Section 1.1, Table 1, and Section 2.
