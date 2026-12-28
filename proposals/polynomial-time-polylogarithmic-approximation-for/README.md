# Polynomial-Time Polylogarithmic Approximation for Robust s-t Path on Directed Graphs

## Question

In the **Robust $s$-$t$ Path** problem, we are given a directed graph $G = (V, E)$ with $n = |V|$ vertices, source and sink vertices $s, t \in V$, and $k$ scenarios (agents), where each scenario $i \in [k]$ specifies a nonnegative edge cost function $c_i : E \to \mathbb{R}_{\ge 0}$. The objective is to find an $s$-$t$ path $P$ minimizing the worst-case scenario cost
$$\max_{i \in [k]} c_i(P), \qquad \text{where } c_i(P) = \sum_{e \in P} c_i(e).$$

Does there exist a polynomial-time (deterministic or randomized) algorithm achieving a polylogarithmic $\mathrm{polylog}(n, k)$ approximation ratio on general directed graphs (or can the gap between the known quasi-polynomial $O(\log n \log k)$ upper bound and the $\Omega(\log^{1-\varepsilon} k)$ hardness lower bound be closed)?

## Known

- **Classical hardness & FPTAS for fixed $k$:** Robust $s$-$t$ Path is strongly $\mathrm{NP}$-hard already for $k = 2$ scenarios (with an $\mathrm{FPTAS}$ for constant $k$), while summing the $k$ cost functions trivially yields a $k$-approximation. Kasperski and Zieliński established an $\Omega(\log^{1-\varepsilon} k)$ hardness of approximation (even for quasi-polynomial time algorithms under $\mathrm{NP} \not\subseteq \mathrm{DTIME}(n^{\mathrm{polylog}\, n})$), and gave an $\tilde{O}(\sqrt{n})$ flow-LP algorithm with a nearly matching $\Omega(\sqrt{n})$ integrality gap.
- **Polylogarithmic upper bounds (Li, Xu, Zhang, ICALP 2024):** Using decomposition-tree linear programs and dependent randomized rounding, Li, Xu, and Zhang obtained randomized polynomial-time $O(H \log k)$-approximation on directed series-parallel graphs of decomposition height $H$ (Theorem 1), $O(\log n \log k)$-approximation on bounded-treewidth graphs (Theorem 8), and $O(\log n \log k)$-approximation on general directed graphs in quasi-polynomial time $n^{O(\log n)}$ (Theorem 12).
- **Status through 2026:** Both Section 5 of ICALP 2024 (*"Closing the gap for robust $s$-$t$ path still remains open"*) and Section 7 of the full version (`arXiv:2305.16439v2`) highlight the open question of achieving a polynomial-time polylogarithmic approximation on general directed graphs; no 2024–2026 paper settles it.

## Sources

- Shi Li, Chenyang Xu, and Ruilong Zhang, *Polylogarithmic Approximations for Robust s-t Path*, 51st International Colloquium on Automata, Languages, and Programming (ICALP 2024), LIPIcs Vol. 297, Article 106, pp. 106:1–106:17, Sections 1 & 5: https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.106/LIPIcs.ICALP.2024.106.pdf
- Shi Li, Chenyang Xu, and Ruilong Zhang, *Polylogarithmic Approximations for Robust s-t Path (Full Version)*, `arXiv:2305.16439v2`, Section 7: https://arxiv.org/abs/2305.16439
