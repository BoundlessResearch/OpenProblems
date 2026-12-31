# Size-Independent Fault-Tolerant Reachability Subgraphs FTR(S, S) on P_alpha-Free Undirected Graphs

## Question

In the **Fault-Tolerance $(S, S)$-Reachability** problem $\mathrm{FTR}(S, S)$, we are given an undirected simple graph $G = (V, E)$ on $n$ vertices, a terminal subset $S \subseteq V$, and an integer fault budget $k \ge 1$. A subgraph $H \subseteq G$ is a solution to $\mathrm{FTR}(S, S)$ if, for every edge fault set $F \subseteq E$ with $|F| \le k$ and every pair of terminals $u, v \in S$, whenever $u$ and $v$ are connected in $G - F$, they remain connected in $H - F$.

A graph $G$ is **$P_\alpha$-free** if it contains no induced path on $\alpha$ vertices.

**Open Problem (Lochet, Lokshtanov, Misra, Saurabh, Sharma, and Zehavi, ITCS 2020, Section 5, Question 2, p. 47:20):** For every fixed positive integer $\alpha$, does $\mathrm{FTR}(S, S)$ admit a subgraph $H$ of size (number of edges/vertices) bounded by a function $f(k, |S|)$ completely independent of $n = |V(G)|$ whenever the input graph $G$ is undirected and $P_\alpha$-free?

## Known

From the source abstract (DOI:10.4230/LIPIcs.ITCS.2020.47):

> "In the past decade, the design of fault tolerant data structures for networks has become a central topic of research."


- **General graphs and lower bounds:** For general graphs (even paths or tournaments), $\Omega(n)$ edges are necessary for $\mathrm{FTR}(S, T)$ even when $|S| = |T| = k = 1$, and Baswana et al. (STOC 2016) gave $O(2^k n)$-edge single-source fault-tolerant reachability subgraphs with matching lower bounds.
- **Bounded independence number:** Lochet et al. (ITCS 2020, Lemmas 1.1–1.2) proved that for digraphs of bounded independence number $\alpha$ (and undirected graphs of bounded independence number), $\mathrm{FTR}(S, S)$ admits a subgraph of size independent of $n$ (polynomial in $|S|$ and $k$ for fixed $\alpha$ and bounded SCC size outside $S$), yielding polynomial kernels for problems such as Directed Feedback Arc Set on bounded-independence digraphs.
- **Extension to $P_\alpha$-free graphs:** Since forbidding an induced $P_\alpha$ is strictly weaker than bounding the independence number, Question 2 asks whether size-independent $\mathrm{FTR}(S, S)$ subgraphs persist on $P_\alpha$-free undirected graphs. This remains open through December 2026.
- **Lean 4 formalization:** Formalized constructively with faithful edge-fault semantics in `TC1383.lean` (`Boundless.Problems.Curated.TC1383.tc1383_ftr_size_independent_p_alpha_free`) and verified on AXLE (`lean-4.36.0`).

## Sources

- William Lochet, Daniel Lokshtanov, Pranabendu Misra, Saket Saurabh, Roohani Sharma, and Meirav Zehavi, *Fault Tolerant Subgraphs with Applications in Kernelization*, ITCS 2020, LIPIcs Vol. 151, Article 47, pp. 47:1–47:22, [`LIPIcs.ITCS.2020.47`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.47/LIPIcs.ITCS.2020.47.pdf) (Section 5, Question 2, p. 47:20).
