# Characterizing Degree Constraints for Which the Polymatroid Bound Is Tight

## Question

Let $Q$ be a full conjunctive query over attribute set $[n]$ and let $\mathbf{DC}$ be a finite set of degree constraints $(X, Y, N_{Y \mid X})$ with $X \subseteq Y \subseteq [n]$ and $N_{Y \mid X} \ge 1$, guarded by input relations of a database instance $\mathbf{D}$. Writing
$$\mathcal{H}_{\mathbf{DC}} := \{h \colon 2^{[n]} \to \mathbb{R}_+ \mid h(Y) - h(X) \le \log N_{Y \mid X} \text{ for all } (X, Y, N_{Y \mid X}) \in \mathbf{DC}\},$$
the worst-case output size $\sup_{\mathbf{D} \models \mathbf{DC}} |Q(\mathbf{D})|$ satisfies
$$\log |Q(\mathbf{D})| \le \max_{h \in \overline{\Gamma}_n^* \cap \mathcal{H}_{\mathbf{DC}}} h([n]) \le \max_{h \in \Gamma_n \cap \mathcal{H}_{\mathbf{DC}}} h([n]),$$
where $\overline{\Gamma}_n^*$ is the closure of the entropic cone and $\Gamma_n$ is the polymatroid cone. While the entropic bound $\max_{h \in \overline{\Gamma}_n^* \cap \mathcal{H}_{\mathbf{DC}}} h([n])$ is asymptotically tight, the polymatroid bound $\max_{h \in \Gamma_n \cap \mathcal{H}_{\mathbf{DC}}} h([n])$ is not tight in general.

**Open Problem 4 (`arXiv:1803.09930v3`, Section 6):** Characterize the class of degree constraints $\mathbf{DC}$ for which the polymatroid bound is tight (matching the entropic / worst-case output size bound).

## Known

- When the polymatroid bound is tight for $\mathbf{DC}$, the PANDA algorithm evaluates conjunctive queries (and disjunctive datalog rules) in time matching the worst-case output size bound up to a polylogarithmic factor in the data size (`arXiv:1803.09930v3`, Sections 5–6).
- Positive cases where the polymatroid bound is known to be tight include:
  - **Cardinality constraints only** (the Atserias–Grohe–Marx / AGM bound);
  - **Acyclic degree constraints**, where the constraint dependency graph $G_{\mathbf{DC}}$ with directed edges $(x, y) \in X \times (Y \setminus X)$ is acyclic; in this case the modular, entropic, and polymatroid maxima all collapse and can be computed in $\mathrm{poly}(n, |\mathbf{DC}|)$ time (`arXiv:1803.09930v3`, Proposition `prop:collapse`);
  - **Simple degree constraints** ($|X| \le 1$), where Im, Moseley, Ngo, and Pruhs (`arXiv:2504.02770v1`, April 2025) proved that the polymatroid bound equals the normal-cone bound and is computable in polynomial time;
  - **Prefix acyclic functional dependencies** (without general projections), studied by Mengel and Romashchenko (`arXiv:2608.26775v1`, August 2026).
- Negative cases: using the Zhang–Yeung non-Shannon-type information inequality, Khamis, Ngo, and Suciu showed that the polymatroid bound can be arbitrarily looser than the entropic bound even under functional dependencies and cardinality constraints (`arXiv:1803.09930v3`, Section 4). Mengel and Romashchenko (`arXiv:2608.26775v1`) further proved a strict gap between the entropic and polymatroid bounds even for acyclic functional dependencies when projections are present, noting that a complete characterization of tightness under degree constraints remains open.
- Related open problems from `arXiv:1803.09930v3`: Open Problem 1 asks whether the entropic bound itself is computable, `CS-E-DB-0089` covers Open Problem 2 (query complexity of computing the polymatroid bound), and `CS-E-DB-0103` covers Open Problem 3 (constraint modification equivalence).

In the primary source ([arXiv:1803.09930](https://arxiv.org/abs/1803.09930)), the authors state verbatim: "Finally, we conclude with a representative list of fundamental open problems in this area."

## Sources

- Hung Q. Ngo (2018), *Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems* (PODS 2018 / [arXiv:1803.09930v3](https://arxiv.org/abs/1803.09930)), Section 4 and Section 6 (Open Problem 4).
- Sungjin Im, Benjamin Moseley, Hung Q. Ngo, and Kirk Pruhs (2025), *Efficient Algorithms for Cardinality Estimation and Conjunctive Query Evaluation With Simple Degree Constraints* ([arXiv:2504.02770v1](https://arxiv.org/abs/2504.02770)).
- Stefan Mengel and Andrei Romashchenko (2026), *Size Bounds for CQs Under Acyclic Constraints* ([arXiv:2608.26775v1](https://arxiv.org/abs/2608.26775)).
