# Polynomial-Time Global Categoricity ($g$-Categoricity) for Single-Relation Non-Single-FD Schemas

## Question

Does there exist a relational schema $\mathbf{S}$ consisting of a single relation symbol $R$ and a finite set of functional dependencies (FDs) $\Delta$ over $R$, such that $\Delta$ is **not** equivalent to a single FD $X \to Y$, yet the global-optimality categoricity problem ($g$-categoricity$\langle \mathbf{S} \rangle$) is solvable in polynomial time (data complexity)?

Given an inconsistent prioritizing instance $(I, \succ)$ over $\mathbf{S}$—where $\succ$ is an acyclic binary relation restricted to conflicting pairs $\{f, g\} \subseteq I$ violating at least one FD in $\Delta$—a consistent subinstance $J \subseteq I$ is a *globally optimal repair* ($g$-repair) if no consistent subinstance $J' \subseteq I$ globally improves $J$ (meaning $J' \neq J$ and every $f \in J \setminus J'$ satisfies $g \succ f$ for some $g \in J' \setminus J$). The $g$-categoricity problem asks whether $|\mathrm{GRep}(I, \succ)| = 1$.

## Known

- Kimelfeld, Livshits, and Peterfreund (ICDT 2017 / arXiv:1603.01820v1) establish a complete $\mathrm{PTime}$ / $\mathrm{coNP}$-complete dichotomy for Pareto-optimal categoricity ($p$-categoricity$\langle \mathbf{S} \rangle$): it is in $\mathrm{PTime}$ if $\Delta$ associates (up to equivalence) at most one FD with each relation symbol, and $\mathrm{coNP}$-complete otherwise.
- For $g$-categoricity, the $\mathrm{PTime}$ side of the dichotomy extends whenever $\Delta$ is equivalent to a single FD per relation symbol, whereas hardness can escalate to $\Pi_2^p$-completeness already on schemas with two FDs (for example, $R(A, B, C)$ with $A \to B$ and $B \to C$, or $R(A, B)$ with $A \to B$ and $B \to A$).
- Completion-optimal categoricity ($c$-categoricity) is in $\mathrm{PTime}$ for all schemas (and even for arbitrary conflict hypergraphs), and $g$-categoricity coincides with $c$-categoricity when $\succ$ is assumed transitive. Without transitivity, completing a $\mathrm{PTime}$ vs. intractable dichotomy for $g$-categoricity over single-relation non-single-FD schemas remains open.

In the primary source ([arXiv:1603.01820](https://arxiv.org/abs/1603.01820)), the authors state verbatim: "Under Pareto optimality, the problem is coNP-complete, in data complexity, for every set of functional dependencies (FDs), except for the tractable case of (equivalence to) one FD per relation."

## Sources

- **Primary source:** Benny Kimelfeld, Ester Livshits, and Liat Peterfreund, *Unambiguous Prioritized Repairing of Databases* (ICDT 2017: *Detecting Ambiguity in Prioritized Database Repairing*), arXiv:1603.01820v1, Section 8 ([arXiv:1603.01820](https://arxiv.org/abs/1603.01820)).
- **Background:** Sławomir Staworko, Jan Chomicki, and Jerzy Marcinkowski, *Prioritized repairing and consistent query answering in relational databases*, *Annals of Mathematics and Artificial Intelligence* 64 (2012), arXiv:0908.0464v3 ([arXiv:0908.0464](https://arxiv.org/abs/0908.0464)).
