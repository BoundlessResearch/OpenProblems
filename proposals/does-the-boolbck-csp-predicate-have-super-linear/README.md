# Does the BoolBCK CSP Predicate Have Super-Linear Non-Redundancy?

## Question

For a finite Boolean predicate $P \subseteq \{0, 1\}^r$, an $n$-variable constraint satisfaction instance $\mathrm{CSP}(P)$ is *non-redundant* if no single constraint is logically implied by all remaining constraints in the instance; $\operatorname{NRD}(P, n)$ denotes the maximum number of constraints in a non-redundant $n$-variable instance of $\mathrm{CSP}(P)$.

Define the $9$-ary Boolean predicate $\operatorname{BoolBCK} \subseteq \{0, 1\}^9$ to consist of the five non-identity $3 \times 3$ permutation matrices read in row-major order:
$$\operatorname{BoolBCK} := \{010100001,\; 001010100,\; 100001010,\; 001100010,\; 010001100\}.$$
Every alternating sum of three tuples from $\operatorname{BoolBCK}$ lies back in $\operatorname{BoolBCK}$, while a five-tuple alternating sum recovers the identity matrix $100010001 \notin \operatorname{BoolBCK}$, making $\operatorname{BoolBCK}$ imbalanced and the minimal test case preventing classification of Boolean predicates with near-linear NRD.

Does $\operatorname{BoolBCK}$ admit a **super-linear** non-redundancy lower bound, i.e., does there exist a constant $\varepsilon > 0$ such that $\operatorname{NRD}(\operatorname{BoolBCK}, n) = \Omega(n^{1+\varepsilon})$?

> "The primary open question we leave is whether super-linear lower bounds exist for $\operatorname{BoolBCK}$. Given how our methods can yield such lower bounds for every nontrivial projection of $\operatorname{BoolBCK} \mid \operatorname{BoolBCK}^+$, the primary barrier at this point may be to identify a suitable (conditional) predicate with well-behaved shrinking instances."
> — Joshua Brakensiek, Venkatesan Guruswami, Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *Separating Non-Redundancy via Hypergraph Projections* (`arXiv:2605.19055v2`, IPEC 2026 Best Paper, Section 5).

The formalization in [TC1181.lean](../../Boundless/Problems/Curated/TC1181.lean) defines [`boolBCK`](../../Boundless/Problems/Curated/TC1181.lean#L45), exact CSP non-redundancy [`IsNonRedundant`](../../Boundless/Problems/Curated/TC1181.lean#L56), the open question [`BoolBCKSuperlinearNRDConjecture`](../../Boundless/Problems/Curated/TC1181.lean#L67), and decidable sanity checks [`sanity_boolBCK_basic`](../../Boundless/Problems/Curated/TC1181.lean#L76).

## Known

From the source abstract (arXiv:2605.19055):

> "We say that an instance of a constraint satisfaction problem (CSP) is non-redundant if the satisfaction of each clause cannot be implied by the satisfaction of the other clauses in the instance."


- Brakensiek, Guruswami, Jansen, Lagerkvist, and Wahlström (`arXiv:2605.19055v2`, IPEC 2026 Best Paper) showed that adding the identity matrix yields $\operatorname{BoolBCK}^+$ with $\operatorname{NRD}(\operatorname{BoolBCK}^+, n) = O(n)$, and proved via hypergraph projections and shrinking instances that every nontrivial proper projection of the conditional predicate $\operatorname{BoolBCK} \mid \operatorname{BoolBCK}^+$ has super-linear NRD lower bounds (via $C_6 \boxtimes C_6$ substructures).
- Subsequent work `arXiv:2610.38664v1` (Oct 2026) improves upper bounds to $\operatorname{NRD}(\operatorname{BoolBCK}, n) = O(n^{3/2} \log^{5/2} n)$ and $\operatorname{NRD}(\operatorname{BCK}, n) = O(n^{4/3})$, sharply narrowing the exponent from quadratic toward linear.
- Establishing any super-linear lower bound $\Omega(n^{1+\varepsilon})$ for $\operatorname{BoolBCK}$ itself (or proving near-linear $n^{1+o(1)}$ / $O(n)$ NRD) remains open.

## Sources

- Joshua Brakensiek, Venkatesan Guruswami, Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *Separating Non-Redundancy via Hypergraph Projections*, IPEC 2026 Best Paper / `arXiv:2605.19055v2` [cs.CC], May 2026, https://arxiv.org/abs/2605.19055.
- Subsequent upper bounds for `BoolBCK` and `BCK`, `arXiv:2610.38664v1`, Oct 2026, https://arxiv.org/abs/2610.38664.
