# Computability of the Entropic Bound for Conjunctive Queries with Degree Constraints

## Question

Given a full conjunctive query $Q$ over $n$ variables $[n]$ and a finite set of general degree constraints $\mathsf{DC} = \{(X, Y, N_{Y \mid X})\}$, where each constraint bounds the conditional degree of variable set $Y$ given $X \subseteq Y$ by a positive number $N_{Y \mid X}$ (in particular capturing relation cardinality constraints when $X = \emptyset$ and functional dependencies when $N_{Y \mid X} = 1$), is the **entropic bound**
$$\max_{h \in \overline{\Gamma}^*_n \cap H_{\mathsf{DC}}} h([n])$$
computable—where $\overline{\Gamma}^*_n$ is the topological closure of the cone $\Gamma^*_n$ of discrete Shannon entropy functions and $H_{\mathsf{DC}} = \{ h : 2^{[n]} \to \mathbb{R}_+ \mid h(Y) - h(X) \le \log N_{Y \mid X} \text{ for all } (X, Y, N_{Y \mid X}) \in \mathsf{DC} \}$? Equivalently, is it decidable whether this entropic bound lies below a given threshold (or effectively $\varepsilon$-approximable for any rational accuracy $\varepsilon > 0$)?

## Known

- Hung Q. Ngo (*Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems*, PODS 2018 Gems / `arXiv:1803.09930v3`, Section 6, Open Problem 1) poses this explicitly: *"Open Problem 1. Is the entropic bound computable? We know that the entropic bound is tight, but we do not know if it is decidable whether the bound is below a given threshold."*
- The entropic bound $2^{\max_{h \in \overline{\Gamma}^*_n \cap H_{\mathsf{DC}}} h([n])}$ is asymptotically tight for worst-case query output size $|Q(\mathbf{D})|$ over databases satisfying $\mathsf{DC}$, via a group-theoretic construction derived from Chan and Yeung (Section 3.2).
- The looser polymatroid linear-programming bound (over $\Gamma_n \cap H_{\mathsf{DC}}$) is computable, and coincides with the entropic bound for cardinality constraints (the AGM bound), acyclic degree constraints, and simple degree constraints ($|X| \le 1$, where both are polynomial-time computable; Khamis–Ngo–Suciu and Hannula `arXiv:2309.11818v1`), but can be arbitrarily looser than the entropic bound in general because of non-Shannon inequalities (Zhang–Yeung; $\overline{\Gamma}^*_n \subsetneq \Gamma_n$ for $n \ge 4$).
- Distinct from `CS-E-DB-0023` (`arXiv:2608.26775v1`), which considers *projected* conjunctive queries under cardinality and functional dependency constraints only (leaving out general conditional degree bounds $N_{Y \mid X} > 1$), as well as from `CS-E-DB-0089` (Open Problem 2: polynomial-time computability of the polymatroid bound) and `CS-E-DB-0103` (Open Problem 3: acyclic subsets of degree constraints). Hannula (`arXiv:2309.11818v1`) and Khamis, Ngo, and Suciu (`arXiv:2604.04893v1`) leave general entropic bound computability open.

## Sources

- **Primary source:** Hung Q. Ngo (2018), *Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems*, PODS 2018 Gems / `arXiv:1803.09930v3`, Section 3.2 and Section 6 Open Problem 1 ([arXiv:1803.09930](https://arxiv.org/abs/1803.09930)).
- **Follow-up literature:** Miika Hannula (2023/2024), *Information inequality problem over set functions*, ICDT 2024 ([arXiv:2309.11818](https://arxiv.org/abs/2309.11818)); Mahmoud Abo Khamis, Hung Q. Ngo, and Dan Suciu (2026), *Query Optimization and Evaluation via Information Theory: A Tutorial* ([arXiv:2604.04893](https://arxiv.org/abs/2604.04893)).
