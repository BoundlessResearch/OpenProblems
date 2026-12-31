# Decidability of Description Logic ZOI Extended with Partial Functional Roles

## Question

Let $\mathcal{ZOI}$ (also written $\mathcal{ALCOI}b^{\mathit{Self}}_{\mathit{reg}}$) be the expressive description logic over relational signatures $(N_C, N_R, N_I)$ featuring atomic and nominal concepts $\{a\}$, Boolean concept constructors, $\forall R.C$, $\exists R.C$, $\exists S.\mathrm{Self}$, inverse roles $r^-$, nominal roles $\{(a,b)\}$, Boolean combinations $S \cap S'$, $S \cup S'$, $S \setminus S'$ of simple roles, and regular complex roles built from universal role $T$, identity $\varepsilon$, test $\mathrm{id}(C)$, simple roles $S$, union $\cup$, composition $\circ$, and Kleene star $*$, with knowledge bases formed from arbitrary Boolean combinations of concept inclusions, simple role inclusions, assertions, and inequalities (`LIPIcs.ICDT.2016.15`, Definitions 1 and 2). Consider extending $\mathcal{ZOI}$ with a designated subset $F \subseteq N_R$ of role names constrained to be interpreted as **partial functions** ($\forall x, y, z, (x,y) \in r^\mathcal{I} \land (x,z) \in r^\mathcal{I} \implies y = z$).

**Open Problem (`LIPIcs.ICDT.2016.15`, Section 5):** *"This is challenging, as e.g., the decidability of the extension of ZOI where some roles must be interpreted as partial functions is a long standing open problem."*

## Known

From the source abstract (arXiv:2406.07095):

> "We investigate the data complexity of the satisfiability problem for the very expressive description logic ZOIQ (a.k.a."


- Without partial functional roles, knowledge-base satisfiability in $\mathcal{ZOI}$ is $\mathsf{ExpTime}$-complete (Calvanese, Eiter, and Ortiz, 2009) and enjoys the finite model property, so unrestricted and finite satisfiability coincide (`LIPIcs.ICDT.2016.15`, Theorems 5 and 6).
- Extending $\mathcal{ZOI}$ simultaneously with counting/functionality and both inverses and nominals yields $\mathcal{ZOIQ}$ (or $\mathcal{ZOIF}$), whose knowledge-base satisfiability problem lies at the very frontier of decidability (`arXiv:2406.07095`, IJCAI 2024; Bednarczyk and Kieroński, AAAI 2022).
- Subsequent 2022–2026 works on finite query entailment and finite satisfiability in the $\mathcal{Z}$ family and $\mathrm{LoopPDL}$ (including `arXiv:2604.25549` for $\mathcal{S}$ and DL 2026 `Vol-4230/dl-paper30`) have not resolved decidability for $\mathcal{ZOI}$ extended with partial functional roles.

## Sources

- Diego Calvanese, Magdalena Ortiz, and Mantas Šimkus, "Verification of Evolving Graph-structured Data under Expressive Path Constraints", *19th International Conference on Database Theory (ICDT 2016)*, LIPIcs Vol. 48, pp. 15:1–15:19, [doi:10.4230/LIPIcs.ICDT.2016.15](https://doi.org/10.4230/LIPIcs.ICDT.2016.15), Section 2 (Definitions 1 and 2) and Section 5.
- Bartosz Bednarczyk, "Data Complexity in Expressive Description Logics with Path Expressions", *IJCAI 2024* / [arXiv:2406.07095](https://arxiv.org/abs/2406.07095), Jun 2024.
