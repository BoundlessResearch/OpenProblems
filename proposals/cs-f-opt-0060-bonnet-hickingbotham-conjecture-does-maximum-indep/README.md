# Bonnet–Hickingbotham conjecture — does Maximum Independent Set admit a PTAS on $H$-induced-minor-free graphs for every fixed $H$?

## Question

Let $G$ and $H$ be finite, simple, undirected graphs. We say $H$ is an *induced minor* of $G$ if $H$ can be obtained from $G$ by vertex deletions and edge contractions—equivalently, if there exists a family $\{X_u : u \in V(H)\}$ of pairwise-disjoint, non-empty, connected subsets of $V(G)$ (branch sets) such that for all distinct $u, v \in V(H)$, $uv \in E(H)$ if and only if there is at least one edge of $G$ between $X_u$ and $X_v$. A graph $G$ is *$H$-induced-minor-free* if $H$ is not an induced minor of $G$.

For a fixed graph $H$, a polynomial-time approximation scheme (PTAS) for Maximum Independent Set (MIS) on $H$-induced-minor-free graphs is a family of algorithms that, for every $\varepsilon \in (0, 1)$, runs in time $|V(G)|^{O_{H, \varepsilon}(1)}$ and returns an independent set of size at least $(1 - \varepsilon)\,\alpha(G)$ on every $H$-induced-minor-free graph $G$. Does MIS admit a PTAS on $H$-induced-minor-free graphs for every fixed graph $H$?

## Known

Conjectured by Édouard Bonnet and Robert Hickingbotham ("Induced Minors and Region Intersection Graphs", arXiv:2504.21115; *Innovations in Graph Theory*, 2025, §1), stated verbatim: *"For any graph H, the independence number admits a polynomial-time approximation scheme in H-induced-minor-free graphs."* They prove that $H$-induced-minor-free graphs are not in general region intersection graphs over minor-free classes, obstructing the direct minor-free PTAS approach.

Major 2026 progress narrows the gap between QPTAS and PTAS without resolving the PTAS conjecture:
- Bonnet, Czyżewska, Masařík, Pilipczuk, and Rzążewski (arXiv:2602.18317, 2026) give a QPTAS for MWIS on $sC_t$-induced-minor-free graphs.
- Bonnet and Chang ("Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)", arXiv:2609.11285v2, 2026) prove MIS is $\mathsf{NP}$-hard when excluding the $5 \times 5$ grid as an induced minor, with a $2^{\Omega(n^{1/2-o(1)})}$ lower bound assuming 3-SAT has no $2^{O(N^{1-\varepsilon})}$-time algorithm (as implied by ETH). Hence exact polynomial-time MIS is ruled out unless $\mathsf{P} = \mathsf{NP}$ (and exact quasipolynomial-time MIS unless $\mathsf{NP} \subseteq \mathsf{QP}$), focusing attention on approximation schemes.
- Bonnet and Chang (arXiv:2610.16025, v2 November 2, 2026, Corollary 3) obtain a **deterministic QPTAS** for Maximum Weight Independent Set on $H$-induced-minor-free graphs for *every* fixed graph $H$.
- Davies, Rzążewski, Spalding-Jamieson, and Walczak (SODA 2027, arXiv:2610.23792) provide a Lean 4-formalized repair of the underlying separator theorem (see also Czyżewska et al., arXiv:2611.09627).

Improving the deterministic QPTAS of arXiv:2610.16025 to a PTAS remains open as of December 2026. Cross-referenced with site entries CS-F-OPT-0029, CS-F-CPLX-0112, and CS-F-GRPH-0571.

## Sources

- [Induced Minors and Region Intersection Graphs (arXiv:2504.21115)](https://arxiv.org/abs/2504.21115)
- [QPTAS for MWIS on $sC_t$-induced-minor-free graphs (arXiv:2602.18317)](https://arxiv.org/abs/2602.18317)
- [Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (arXiv:2609.11285)](https://arxiv.org/abs/2609.11285)
- [Bonnet & Chang, Deterministic QPTAS for MWIS on $H$-induced-minor-free graphs (arXiv:2610.16025)](https://arxiv.org/abs/2610.16025)
- [Davies, Rzążewski, Spalding-Jamieson & Walczak (SODA 2027, arXiv:2610.23792)](https://arxiv.org/abs/2610.23792)
- [Czyżewska et al. (arXiv:2611.09627)](https://arxiv.org/abs/2611.09627)
