# Polynomial-Time Data Complexity of (GF_2, UCQ) Ontology-Mediated Query Evaluation on Bounded-Cliquewidth Databases

## Question

Is ontology-mediated query (OMQ) evaluation in $(\mathrm{GF}_2, \mathrm{UCQ})$—or even $(\mathrm{GF}_2, \mathrm{CQ})$—solvable in polynomial time ($\mathrm{PTime}$) in data complexity on databases of bounded cliquewidth?

Formally, fix a cliquewidth bound $k \ge 1$, a sentence ontology $O$ in the guarded two-variable fragment $\mathrm{GF}_2$ with equality (over unary and binary predicates under the unique name / standard names assumption), and a union of conjunctive queries $q(\bar{x}) \in \mathrm{UCQ}$. Given a finite database $D$ of cliquewidth at most $k$ and an answer tuple $\bar{c}$ over $\mathrm{adom}(D)$, can we decide in time $\mathrm{poly}(|D|)$ whether $D, O \models q(\bar{c})$?

## Known

From the source abstract (arXiv:2205.02190):

> "We study the evaluation of ontology-mediated queries (OMQs) on databases of bounded cliquewidth from the viewpoint of parameterized complexity theory."


- Lutz, Sabellek, and Schulze (KR 2022 / arXiv:2205.02190v2) prove that OMQ evaluation on databases of bounded cliquewidth is fixed-parameter linear (and hence in $\mathrm{PTime}$ in data complexity) for $(\mathcal{ALC}, \mathrm{UCQ})$, $(\mathcal{ALCI}, \mathrm{UCQ})$, and $(\mathrm{GF}_2, \mathrm{AQ})$ (atomic queries), via translations into monadic second-order logic $\mathrm{MSO}_1$ and custom $k$-expression dynamic programming algorithms.
- Theorem 7 of the same paper establishes $\mathrm{PTime}$ data complexity for $(\mathrm{GF}_2, \mathrm{UCQ})$ on databases of bounded **treewidth**, running in time $2^{2^{O(|\mathcal{O}| + |q| \cdot w)}} \cdot |D|$ (or single-exponential in $w$ depending on formulation) via tree decompositions.
- Unlike $(\mathcal{ALC}, \mathrm{UCQ})$, $(\mathcal{ALCI}, \mathrm{UCQ})$, and $(\mathrm{GF}_2, \mathrm{AQ})$, OMQs in $(\mathrm{GF}_2, \mathrm{UCQ})$ do not admit an obvious translation into $\mathrm{MSO}_1$ on bounded-cliquewidth databases because $\mathrm{GF}_2$ permits binary guards and equality between the two variables, leaving $\mathrm{PTime}$ data complexity (and fixed-parameter tractability) open.

## Sources

- **Primary source:** Carsten Lutz, Leif Sabellek, and Lukas Schulze, *Ontology-Mediated Querying on Databases of Bounded Cliquewidth*, KR 2022 (pp. 247–256) / arXiv:2205.02190v2, Sections 3.4 and 5 ([arXiv:2205.02190](https://arxiv.org/abs/2205.02190)).
