# Bonnet–Hickingbotham conjecture — does Maximum Independent Set admit a PTAS on $H$-induced-minor-free graphs for every fixed $H$?

## Question

A graph $H$ is an induced minor of $G$ if $H$ can be obtained from $G$ by vertex deletions and edge contractions, equivalently via pairwise-disjoint non-empty connected branch sets with exact adjacency; $G$ is $H$-induced-minor-free if $H$ is not an induced minor of $G$. For a fixed graph $H$, a PTAS for Maximum Independent Set on $H$-induced-minor-free graphs is a family of algorithms that for every $\varepsilon>0$ runs in polynomial time and returns an independent set of size at least $(1-\varepsilon)\,\alpha(G)$ on every $H$-induced-minor-free graph $G$. Is it true that for every fixed graph $H$ such a PTAS exists?

## Known

Conjecture of Édouard Bonnet and Robert Hickingbotham, "Induced Minors and Region Intersection Graphs" (arXiv:2504.21115, 2025; Innovations in Graph Theory, 2025), §1, stated verbatim: "For any graph H, the independence number admits a polynomial-time approximation scheme in H-induced-minor-free graphs." They prove $H$-induced-minor-free graphs are not in general region intersection graphs over minor-free classes, blocking the most direct route to a minor-free PTAS. Partial progress: Bonnet, Czyżewska, Masařík, Pilipczuk and Rzążewski, "QPTAS for MWIS and finding large sparse induced subgraphs in graphs with few independent long holes" (arXiv:2602.18317, 2026), give a QPTAS for MWIS on $sC_t$-induced-minor-free graphs; Bonnet and Chang, "Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)" (arXiv:2609.11285, 2026), prove MIS is NP-hard when the $5\times 5$ grid is excluded as an induced minor, with an ETH lower bound $2^{\Omega(n^{1/2-o(1)})}$, so exact polynomial-time MIS is impossible and only approximation can give a PTAS. The PTAS conjecture itself remains open as of November 2026. Related site entries: CS-F-CPLX-0112 (exact MIS in quasipolynomial time for planar-induced-minor-free graphs) and CS-F-GRPH-0571 (star-based separators for $H$-induced-minor-free graphs). The field also fits computational complexity (cf. CS-F-CPLX-0112). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Induced Minors and Region Intersection Graphs](https://arxiv.org/abs/2504.21115)
- [QPTAS for MWIS and finding large sparse induced subgraphs in graphs with few independent long holes](https://arxiv.org/abs/2602.18317)
- [Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)](https://arxiv.org/abs/2609.11285)
