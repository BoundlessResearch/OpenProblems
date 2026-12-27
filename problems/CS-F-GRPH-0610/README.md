# Is Maximum Weight Independent Set solvable in polynomial time in $S_{t,t,t}$-free (subdivided-claw-free) graphs?

## Question

Fix an integer $t\ge1$ and let $S_{t,t,t}$ be the subdivided claw on $3t+1$ vertices (a center vertex joined to one endpoint of each of three vertex-disjoint paths on $t$ vertices). A graph is $S_{t,t,t}$-free (subdivided-claw-free) if it contains no induced subgraph isomorphic to $S_{t,t,t}$. In Maximum Weight Independent Set (MWIS) the input is a graph $G$ with non-negative integer vertex weights, and the task is to find an independent set of maximum total weight (equivalently, to decide, given a target $T$, whether $G$ has an independent set of weight at least $T$). Is there, for every fixed $t\ge1$, a deterministic polynomial-time algorithm that solves MWIS on all $S_{t,t,t}$-free graphs?

## Known

Maria Chudnovsky and Pawel Rzazewski ("Max Weight Independent Set in graphs with no long claws nor large induced bicliques", arXiv:2611.00411, October 2026) call the complexity of MWIS in graphs excluding a fixed subdivided claw "one of the central open problems in algorithmic graph theory". They prove that MWIS is polynomial-time solvable in graphs that exclude both a fixed subdivided claw and a fixed biclique as induced subgraphs, strengthening Abrishami, Chudnovsky, Dibek, Pilipczuk and Rzazewski (ACM TALG 2026), who required the biclique to be excluded as a subgraph. The general $S_{t,t,t}$-free case remains open. A quasi-polynomial-time algorithm for MWIS is known in $P_t$-free and, more generally, $S_{t,t,t}$-free graphs (Gartland and Lokshtanov, STOC 2024), and polynomial-time algorithms are known only for restricted subclasses (bounded-degree graphs; graphs excluding a fixed biclique as a subgraph). It is conjectured that MWIS is polynomial-time solvable for every fixed subdivided claw (indeed for every forest each of whose components has at most three leaves). Related site entries, both distinct: CS-F-GRPH-0177 (MWIS admits only a QPTAS / subexponential-time algorithm in subdivision-of-forest-free graphs) and CS-F-CPLX-0121 (even-hole-free graphs). arXiv and web searches in December 2026 found no polynomial-time algorithm for the general $S_{t,t,t}$-free case.

## Sources

- [Max Weight Independent Set in graphs with no long claws nor large induced bicliques](https://arxiv.org/abs/2611.00411)
