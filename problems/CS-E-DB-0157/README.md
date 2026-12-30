# Complete Syntactic Characterization of Ranked Enumeration Dichotomies for Arbitrary Full Acyclic Conjunctive Queries

## Question

Consider a full acyclic conjunctive query (CQ) $Q$ evaluated over a database instance $D$, where answers in $Q(D)$ must be enumerated in increasing order of a black-box ranking function belonging to a structured family (such as coordinate-decomposable or edge-decomposable ranking functions). An algorithm achieves efficient ranked enumeration if it runs with linear (or $O(|D|)$) preprocessing time $T_p$ and $O(\log |D|)$ delay between consecutive output tuples, while lower bounds show $\Omega(|D|^2)$ (or superlinear) preprocessing is required for hard instances.

**Open Problem (`arXiv:1902.02698v6`, Section 5.1):** While tight dichotomies are established for full acyclic conjunctive queries over binary relations under coordinate-decomposable and edge-decomposable ranking functions, find a complete syntactic characterization of which arbitrary (higher-arity) full acyclic conjunctive queries admit linear-preprocessing, logarithmic-delay ranked enumeration—and identify any other natural families of ranking functions that are intrinsically hard across acyclic CQs.

## Known

- Deep and Koutris (*Ranked Enumeration of Conjunctive Query Results*, Logical Methods in Computer Science 21(2), May 2025 / `arXiv:1902.02698v6`, Section 5.1) prove exact dichotomies for full acyclic CQs over binary relations (`Lemma` `lem:vertex:binary` for coordinate-decomposable ranking functions: linear preprocessing and $O(\log |D|)$ delay holds if and only if the query hypergraph diameter satisfies $\mathrm{diam}(Q) \le 3$; and a corresponding depth-one join-tree dichotomy for edge-decomposable ranking functions).
- For higher-arity full acyclic CQs, Deep and Koutris show sufficiency when $Q$ admits a depth-one join tree (`thm:edge:dichotomy`), but note in Section 5.1 that characterizing all full acyclic CQs over arbitrary-arity relations—as well as discovering further natural hard families of ranking functions—remains open.
- Follow-up work by Deep, Hu, and Koutris (*Ranked Enumeration of Join Queries with Projections*, `arXiv:2201.05566v2`, 2022) and Tziavelis, Gatterbauer, and Riedewald (*Beyond Equi-joins: Ranking, Enumeration and Factorization*, `arXiv:2101.12158v4`, 2021; and *Ranked Enumeration for Database Queries*, SIGMOD Record / `arXiv:2409.08142v2`, September 2024 – February 2025) extends ranked enumeration to queries with projections, general join predicates, and comparison against direct access, while confirming in `arXiv:2409.08142v2` (Section 6 / Open Directions) that mapping out the complexity landscape between black-box and subset-monotone/decomposable ranking functions and characterizing higher-arity acyclic CQs remains open.

In the primary source ([arXiv:1902.02698](https://arxiv.org/abs/1902.02698)), the authors state verbatim: "We study the problem of enumerating answers of Conjunctive Queries ranked according to a given ranking function."

## Sources

- Shaleen Deep and Paraschos Koutris (2019 / 2025), *Ranked Enumeration of Conjunctive Query Results*, Logical Methods in Computer Science, Volume 21, Issue 2 ([arXiv:1902.02698v6](https://arxiv.org/abs/1902.02698)), Section 5.1.
- Nikolaos Tziavelis, Wolfgang Gatterbauer, and Mirek Riedewald (2024 / 2025), *Ranked Enumeration for Database Queries* ([arXiv:2409.08142v2](https://arxiv.org/abs/2409.08142)).
- Shaleen Deep, Xiao Hu, and Paraschos Koutris (2022), *Ranked Enumeration of Join Queries with Projections* ([arXiv:2201.05566v2](https://arxiv.org/abs/2201.05566)).
