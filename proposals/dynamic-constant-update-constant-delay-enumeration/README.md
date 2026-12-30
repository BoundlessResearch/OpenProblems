# Dynamic Constant-Update Constant-Delay Enumeration Dichotomy for Conjunctive Queries with Self-Joins

## Question

Consider a fixed conjunctive query (CQ) $\phi(\bar{x})$—possibly containing **self-joins** (multiple atoms over the same relation symbol)—evaluated in data complexity on a dynamically changing relational database $\mathbf{D}$ under single-tuple insertions and deletions, in the $O(\log n)$-word uniform-cost RAM model with lazy array initialization. A dynamic enumeration algorithm supports a preprocessing phase (`PREPROCESS`) on $\mathbf{D}_0$, single-tuple updates (`UPDATE`), and answer enumeration (`ENUMERATE`) listing $\phi(\mathbf{D})$ without duplicates.

**Open Problem (`arXiv:1702.06370v1`, Section 7, p. 26):** What is the complexity classification of the dynamic enumeration problem for **conjunctive queries that contain self-joins** (in particular, characterizing which CQs with self-joins admit linear preprocessing, $O(1)$ update time, and $O(1)$ enumeration delay versus sublinear $O(n^{1-\varepsilon})$ lower bounds)?

## Known

- For **self-join-free** CQs, Berkholz, Keppeler, and Schweikardt (`arXiv:1702.06370v1`, Theorem 1.1) established a complete dichotomy: $\phi$ can be enumerated with constant update time and constant delay after $O(|\mathbf{D}_0|)$ preprocessing if and only if $\phi$ is **q-hierarchical**; otherwise, assuming the Online Matrix-Vector Multiplication ($\mathrm{OMv}$) conjecture, no dynamic algorithm achieves arbitrary preprocessing with $O(n^{1-\varepsilon})$ update time and $O(n^{1-\varepsilon})$ delay.
- For Boolean CQs and result-size counting even *with* self-joins, `arXiv:1702.06370v1` obtains complete dichotomies via the homomorphic core of $\phi$ (tractable iff the homomorphic core is q-hierarchical, modulo $\mathrm{OMv}$ and $\mathrm{OV}$ conjectures).
- However, enumeration with self-joins does **not** reduce to either the query's own q-hierarchical structure or its core's structure (`arXiv:1702.06370v1`, Section 7 & Appendix A): both
  $$\phi_1(x, y) := E(x, x) \wedge E(x, y) \wedge E(y, y), \qquad \phi_2(x, y, z_1, z_2) := E(x, x) \wedge E(x, y) \wedge E(y, y) \wedge E(z_1, z_2)$$
  are free-connex acyclic (hence constant-delay enumerable statically) and non-q-hierarchical (equal to their own cores); yet $\phi_1$ cannot be dynamically enumerated in $O(n^{1-\varepsilon})$ update time and delay under $\mathrm{OMv}$, whereas $\phi_2$ **can** be enumerated with $O(1)$ update time and $O(1)$ delay after $O(|\mathbf{D}|)$ preprocessing by amortizing static preprocessing during enumeration of $(c_0, c_0) \times E^{\mathbf{D}}$. Even in the static setting, a general structural characterization for join queries with self-joins remains missing.
- In subsequent work on the *static* enumeration complexity of conjunctive queries with self-joins, Carmeli and Segoufin (`arXiv:2206.04988v2`, Dec 2022) settled queries of arity $\le 2$ and queries with cyclic cores and identified cyclic self-join queries tractable with constant delay, while leaving both a complete static dichotomy and the dynamic constant-update classification open.

In the primary source ([arXiv:1702.06370](https://arxiv.org/abs/1702.06370)), the authors state verbatim: "All our lower bounds rely on the OMv-conjecture, a conjecture on the hardness of online matrix-vector multiplication that has recently emerged in the field of fine-grained complexity to characterise the hardness of dynamic problems."

## Sources

- Christoph Berkholz, Jens Keppeler, and Nicole Schweikardt, "Answering Conjunctive Queries under Updates", [arXiv:1702.06370v1](https://arxiv.org/abs/1702.06370), Feb 21, 2017, Sections 1–3, Section 7, and Appendix A.
- Nofar Carmeli and Luc Segoufin, "Conjunctive Queries With Self-Joins, Towards a Fine-Grained Complexity Analysis", [arXiv:2206.04988v2](https://arxiv.org/abs/2206.04988), Dec 2022.
