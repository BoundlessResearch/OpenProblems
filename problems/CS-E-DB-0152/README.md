# Complexity Dichotomy for Constrained Topological Sorting and Shuffle Under Regular Languages

## Question

Fix a finite alphabet $A$ and a regular language $K \subseteq A^*$.
Given an $A$-labeled directed acyclic graph $G = (V, E, \lambda)$ with vertex labeling $\lambda : V \to A$, a topological sort of $G$ enumerates all vertices in linear order respecting every directed edge $(u, v) \in E$, thereby producing a word over $A$.
The *constrained topological sorting* problem $\mathrm{CTS}[K]$ asks whether $G$ admits a topological sort whose induced label word belongs to $K$.
The *constrained shuffle* problem $\mathrm{CSh}[K]$ is the special case where the input DAG is a disjoint union of directed paths, equivalently asking whether a tuple of words $U = (u_1, \dots, u_k)$ admits an interleaving $w \in \bigsqcup(U)$ with $w \in K$.

Conjecture 1 of Amarilli and Paperman (`arXiv:1707.04310v3`, Section 2):
Does a strict $\mathrm{NL}$ vs. $\mathrm{NP}$-complete complexity dichotomy hold for both problems? Specifically, is it true that for every regular language $K$:
1. $\mathrm{CTS}[K]$ is either in $\mathrm{NL}$ or $\mathrm{NP}$-complete; and
2. $\mathrm{CSh}[K]$ is either in $\mathrm{NL}$ or $\mathrm{NP}$-complete?

## Known

- **Membership in NP and NL upper bounds**: Both $\mathrm{CTS}[K]$ and $\mathrm{CSh}[K]$ lie in $\mathrm{NP}$ for every regular language $K$, and both are in $\mathrm{NL}$ when restricted to DAGs of bounded width (or tuples of boundedly many words).
- **Tractable and intractable classes established**: Amarilli and Paperman (ICALP 2018, `arXiv:1707.04310v3`) characterized several families on both sides, establishing $\mathrm{NL}$ membership for monomials ($\mathrm{CTS}$) and tractability for group languages ($\mathrm{CSh}$) and complements of bounded-depth Dyck languages (traversing the dot-depth hierarchy), while proving $\mathrm{NP}$-hardness for languages such as $(ab)^*$ on height-$2$ DAGs and $u^*$ for multi-letter words $u$.
- **Coarser dichotomy variant**: The authors proved a coarser dichotomy under a modified formulation where tractable languages enjoy algebraic closure properties, but noted on their companion problem page that the general dichotomy for $\mathrm{CTS}[K]$ and $\mathrm{CSh}[K]$ remains open.
- **Status through December 2026**: Searches across arXiv and formal-language/database-theory literature through December 2026 (including recent work by Amarilli, Paperman, and collaborators such as `arXiv:2504.17536v2`, `arXiv:2602.13100v2`, and `arXiv:2610.16610v1`) confirm no proof or counterexample resolving the general $\mathrm{NL}$ vs. $\mathrm{NP}$-complete dichotomy for $\mathrm{CTS}[K]$ or $\mathrm{CSh}[K]$.

In the primary source ([arXiv:1707.04310](https://arxiv.org/abs/1707.04310)), the authors state verbatim: "We conjecture that a dichotomy should hold on the complexity of CTS[K] or CSh[K] depending on K, and substantiate this by proving a coarser dichotomy under a different problem phrasing which ensures that tractable languages are closed under common operators."

## Sources

- Antoine Amarilli and Charles Paperman, *Topological Sorting under Regular Constraints*, [`arXiv:1707.04310v3`](https://arxiv.org/abs/1707.04310) (ICALP 2018, LIPIcs Vol. 107; Abstract, Section 2 Conjecture 1, and Section 7).
- Antoine Amarilli and Charles Paperman, *Topological Sorting under Regular Constraints — Open Problems Companion Page*, [paperman.name/prob/dag_page/](https://paperman.name/prob/dag_page/).
- Antoine Amarilli, Corentin Barloy, Louis Jachiet, and Charles Paperman, *Dynamic Membership for Regular Tree Languages*, [`arXiv:2504.17536v2`](https://arxiv.org/abs/2504.17536) (MFCS 2025).
- Antoine Amarilli, Sébastien Labbé, and Charles Paperman, *Out-of-Order Membership in Regular Languages*, [`arXiv:2602.13100v2`](https://arxiv.org/abs/2602.13100) (2026).
- *Conditional Membership in Regular Languages*, [`arXiv:2610.16610v1`](https://arxiv.org/abs/2610.16610) (October 2026).
