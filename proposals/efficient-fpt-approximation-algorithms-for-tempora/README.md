# Efficient FPT Approximation Algorithms for Temporal Cliquewidth

## Question

Let $\mathcal{G} = (G, \lambda)$ be a finite temporal graph with vertex set $V(G)$, lifetime $\Lambda(\mathcal{G}) \ge 1$, and edge activation sets $\lambda(e) \subseteq \{1, \dots, \Lambda(\mathcal{G})\}$. The **temporal cliquewidth** $\mathrm{tcw}(\mathcal{G})$ (`arXiv:2612.11340v1`, Definition 2) is the minimum number $k$ of vertex labels needed to construct $\mathcal{G}$ via:
1. creating a single vertex with label $i \in \{1, \dots, k\}$;
2. disjoint union of two labelled temporal graphs;
3. adding all edges between vertices with label $i$ and vertices with distinct label $j \neq i$ active at the same subset of times $T \subseteq \{1, \dots, \Lambda(\mathcal{G})\}$; and
4. relabelling all vertices of label $i$ to label $j$.

While exact computation of temporal cliquewidth is $\mathrm{NP}$-hard (generalizing static cliquewidth), static cliquewidth admits efficient fixed-parameter tractable ($\mathrm{FPT}$) approximation algorithms running in $f(k) \cdot n^{O(1)}$ time that either certify $\mathrm{cw}(G) > k$ or output a $g(k)$-expression.

**Open Problem (`arXiv:2612.11340v1`, Section 2.2):** Do there exist efficient (fixed-parameter tractable) approximation algorithms for **temporal cliquewidth**—computing, in $f(k) \cdot |\mathcal{G}|^{O(1)}$ time, a $g(k)$-approximation (certifying either $\mathrm{tcw}(\mathcal{G}) > k$ or $\mathrm{tcw}(\mathcal{G}) \le g(k)$)—as is the case for static cliquewidth?

## Known

- Temporal cliquewidth, temporal modular-width, and temporal neighbourhood diversity were introduced by Enright, Hand, Larios-Jones, and Meeks (MFCS 2024, `arXiv:2404.19453`, rev. Aug 2026) as structural parameters for dense temporal graphs.
- Both temporal neighbourhood diversity and temporal modular-width are computable in polynomial time (`arXiv:2404.19453` / `arXiv:2612.11340v1` Sec. 2.2), whereas computing temporal cliquewidth is $\mathrm{NP}$-hard (reducing from static cliquewidth when $\Lambda(\mathcal{G}) = 1$).
- Static cliquewidth admits $\mathrm{FPT}$ approximation algorithms (e.g., Oum 2008 / Hliněný–Oum 2008 giving $(2^{3k+2}-1)$-approximation in $O(n^3)$ time), whereas no $\mathrm{FPT}$ approximation algorithm is yet known for temporal cliquewidth (`arXiv:2612.11340v1` Sec. 2.2, Dec 8, 2026), nor is it known whether a Courcelle-style $\mathrm{MSO}$ metatheorem holds for temporal cliquewidth (`arXiv:2612.11340v1` Sec. 2.2).

In the primary source ([arXiv:2612.11340](https://arxiv.org/abs/2612.11340)), the authors state verbatim: "However, many fundamental concepts and results in graph theory do not transfer in a natural way to the temporal setting, and, in particular, even basic algorithmic questions become much more computationally challenging."

## Sources

- Kitty Meeks, "Techniques for Taming Temporal Graphs", *Surveys in Combinatorics 2026* (Cambridge University Press), [arXiv:2612.11340v1](https://arxiv.org/abs/2612.11340), Dec 8, 2026, Sections 1.1 and 2.2.
- Jessica Enright, Samuel D. Hand, Laura Larios-Jones, and Kitty Meeks, "Structural Parameters for Dense Temporal Graphs", MFCS 2024 (LIPIcs 306:52), [arXiv:2404.19453](https://arxiv.org/abs/2404.19453), rev. Aug 21, 2026.
