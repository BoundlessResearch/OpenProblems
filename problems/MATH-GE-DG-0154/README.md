# Is the Inclusion Graph of Reflexive Lattice d-Polytopes Modulo Unimodular Equivalence Connected for d >= 5?

## Question

A lattice polytope $P = \operatorname{conv}(V) \subset \mathbb{R}^d$ ($V \subset \mathbb{Z}^d$ finite) is *reflexive* (Batyrev 1994) if $0 \in \operatorname{int}(P)$ and its polar dual $P^\circ = \{u \in \mathbb{R}^d : \forall x \in P,\, \langle u, x \rangle \le 1\}$ is also a lattice polytope. Let $\mathcal{R}_d$ be the graph whose vertices are $\mathrm{GL}_d(\mathbb{Z})$-unimodular equivalence classes $[P]$ of $d$-dimensional reflexive lattice polytopes, where $[P]$ and $[Q]$ are adjacent if there exists $U \in \mathrm{GL}_d(\mathbb{Z})$ such that $\operatorname{conv}(U \cdot P) \subseteq \operatorname{conv}(Q)$ or $\operatorname{conv}(U \cdot Q) \subseteq \operatorname{conv}(P)$.

Is the graph $\mathcal{R}_d$ connected for every dimension $d \ge 5$?

> "Finally, we show that the refined conjecture implies the inclusion-connectivity of reflexive $d$-polytopes modulo unimodular equivalence, which is known for $d \le 4$ and remains open for $d \ge 5$."
> "To the best of our knowledge, the inclusion-connectivity conjecture remains open in dimensions $d \ge 5$; Miura's related class-preserving question is likewise posed in arbitrary dimension [14, Problem 1.2]."
> — Avik Chakravarty, Daebeom Choi, and Shengjing Xu, *Counterexamples to Sato's Weak F-Equivalence Conjecture and a Gorenstein Refinement* (`arXiv:2608.18054v2`, Abstract and Section 9.1).

The formalization in [FM589.lean](../../Boundless/Problems/Curated/FM589.lean) defines lattice convex hulls [`latticePolytopeHull`](../../Boundless/Problems/Curated/FM589.lean#L29), polar duals [`polarDual`](../../Boundless/Problems/Curated/FM589.lean#L33), reflexivity [`IsReflexivePolytope`](../../Boundless/Problems/Curated/FM589.lean#L39), $\mathrm{GL}_d(\mathbb{Z})$ action [`applyUnimodular`](../../Boundless/Problems/Curated/FM589.lean#L45), unimodular inclusion adjacency [`ReflexiveInclusionAdj`](../../Boundless/Problems/Curated/FM589.lean#L52), the conjecture [`ReflexivePolytopeInclusionConnected`](../../Boundless/Problems/Curated/FM589.lean#L62), and sanity lemmas [`sanity_adj_symm`](../../Boundless/Problems/Curated/FM589.lean#L70) and [`sanity_empty_not_reflexive`](../../Boundless/Problems/Curated/FM589.lean#L77).

## Known

From the source abstract (arXiv:2608.18054):

> "We disprove Sato's weak \(F\)-equivalence conjecture for nonsingular projective toric weak Fano varieties in every dimension \(d \geq 3\)."


- By Lagarias and Ziegler (1991), there are finitely many $\mathrm{GL}_d(\mathbb{Z})$-equivalence classes of reflexive $d$-polytopes in every dimension $d$.
- Connectedness of $\mathcal{R}_d$ holds for $d = 1, 2, 3$ (1, 16, and 4,319 classes respectively) and was verified for $d = 4$ via the Kreuzer–Skarke classification of all 473,800,776 four-dimensional reflexive polytopes (connectedness of the resulting toric Calabi–Yau hypersurface web).
- Chakravarty, Choi, and Xu (`arXiv:2608.18054v2`, Aug/Sep 2026) disproved Sato's weak F-equivalence conjecture in general, proposed a Gorenstein toric Fano refinement proved in dimensions $d \le 3$, and showed that this refinement implies inclusion-connectivity of $\mathcal{R}_d$; both the refinement for $d \ge 4$ and inclusion-connectivity of $\mathcal{R}_d$ for $d \ge 5$ remain open.

## Sources

- Avik Chakravarty, Daebeom Choi, and Shengjing Xu, *Counterexamples to Sato's Weak F-Equivalence Conjecture and a Gorenstein Refinement*, `arXiv:2608.18054v2` [math.AG], Sep 2026, https://arxiv.org/abs/2608.18054.
