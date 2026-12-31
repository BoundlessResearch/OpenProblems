# Complexity Dichotomy for Probabilistic Database Consistency with Independent Cells under Arbitrary Functional Dependencies

## Question

A Cell-Independent Relation (CIR) $U$ over a schema $R$ partitions attributes into certain attributes $A \in R \setminus {?}\mathrm{Att}(U)$ (whose cells hold deterministic values) and uncertain attributes ${?}B \in {?}\mathrm{Att}(U)$ (whose cells hold independent finite probability distributions over domain values). Given a fixed set $F$ of functional dependencies (FDs) over $R$, the **possible consistency** problem asks whether an input CIR $U$ admits at least one consistent sample $r \in \mathrm{supp}(U)$ satisfying $r \models F$ (equivalently, $\Pr_U(F) > 0$), while the **most probable database** (MPD) and **probability of consistency** problems ask for a maximum-probability consistent sample and the exact probability $\Pr_U(F)$.

Does there exist a complete complexity dichotomy (e.g., $\mathrm{P}$ versus $\mathrm{NP}$-complete for possible consistency, and corresponding dichotomies/trichotomies for MPD and $\Pr_U(F)$) across **every** relational schema $R$ with designated uncertain attributes and **arbitrary** (not necessarily unary) sets $F$ of FDs?

## Known

- **All-uncertain intractability (Theorem 14):** If all attributes appearing in $F$ are allowed to be uncertain, both possible consistency ($\mathrm{NP}$-complete) and MPD ($\mathrm{NP}$-hard) are intractable for every nontrivial set of FDs.
- **Certain-LHS tractability (Theorem 18):** If the left-hand side of every FD in $F$ consists solely of certain attributes, all three problems (possible consistency, MPD, and $\Pr_U(F)$) are solvable in polynomial time.
- **Complete classification for unary FDs (Theorem 19):** For arbitrary sets $F$ of unary FDs, Gilad, Imber, and Kimelfeld (ICDT 2023) established a full trichotomy: (1) if every uncertain attribute is either a sink (appears on no nontrivial FD's LHS) or is $F$-equivalent to a certain attribute, MPD (and hence possible consistency) is in $\mathrm{PTime}$; otherwise possible consistency is $\mathrm{NP}$-complete; (2) $\Pr_U(F)$ is in $\mathrm{PTime}$ iff every uncertain attribute is a sink, and is $\mathrm{FP}^{\#\mathrm{P}}$-complete otherwise.
- **Arbitrary FD sets remain open:** Gilad, Imber, and Kimelfeld (ICDT 2023, Section 7, p. 22:17) also classified single FDs and matching constraints, while explicitly leaving the complexity classification for general multi-attribute FD sets open; no follow-up work through 2026 resolves the full FD classification.

In the primary source ([arXiv:2212.12104](https://arxiv.org/abs/2212.12104)), the authors state verbatim: "We study the computational complexity of problems that regard the selection of cell values in the presence of integrity constraints."

## Sources

- Amir Gilad, Aviram Imber, and Benny Kimelfeld, *The Consistency of Probabilistic Databases with Independent Cells*, 26th International Conference on Database Theory (ICDT 2023), LIPIcs Vol. 255, Article 22, pp. 22:1–22:19, Section 7 (p. 22:17): https://drops.dagstuhl.de/storage/00lipics/lipics-vol255-icdt2023/LIPIcs.ICDT.2023.22/LIPIcs.ICDT.2023.22.pdf
- Amir Gilad, Aviram Imber, and Benny Kimelfeld, *The Consistency of Probabilistic Databases with Independent Cells (Full Version)*, `arXiv:2212.12104v1`: https://arxiv.org/abs/2212.12104
