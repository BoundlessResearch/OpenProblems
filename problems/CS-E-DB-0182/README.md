# Constant-Time Testability of CMSO on Bounded-Degree Bounded-Treewidth Relational Databases

## Question

In the *Bounded Degree Relational Database* ($\mathrm{BDRD}$) model of property testing, a relational structure $\mathcal{D}$ over a fixed schema $\sigma$ has domain size $n$, degree at most $d$ (each element appears in at most $d$ tuples), and is accessed via uniform random element sampling and constant-time tuple queries returning the $i$-th tuple of relation $R$ containing a queried element $v$. Under the standard BDRD edit distance up to isomorphism (fraction of at most $\varepsilon d n$ tuple insertions or deletions), a property tester distinguishes structures satisfying a property $P$ from those $\varepsilon$-far from $P$ with success probability at least $2/3$.

**Open Problem (`arXiv:2009.07770v1`, Abstract and Section 1):** For fixed degree bound $d$ and treewidth bound $w$, is every property definable in monadic second-order logic with modulo counting ($\mathsf{CMSO}$) testable in *constant running time* (independent of $n$) in the BDRD model, improving upon the polylogarithmic running time established by Adler and Harwath (2018)?

## Known

From the source abstract (arXiv:2009.07770):

> "Property testing algorithms are highly efficient algorithms, that come with probabilistic accuracy guarantees."


- Adler and Harwath (2018) proved that on bounded-degree, bounded-treewidth relational databases $\mathcal{C}_d^w$, every $\mathsf{CMSO}$-definable property is testable in polylogarithmic running time $\mathrm{polylog}(n)$ in the BDRD model (whereas Newman and Sohler 2013 already yield constant *query* complexity, constant running time cannot compute global cardinality/tree-like properties by brute-force checking of $n$).
- Adler and Fahey (`arXiv:2009.07770v1`, FSTTCS 2020) introduced the *Bounded Degree Variation* ($\mathrm{BDV}$) model allowing both tuple and element modifications and achieved constant-time testability of $\mathsf{CMSO}$ on bounded-treewidth databases in $\mathrm{BDV}$, while noting that constant running time in the standard $\mathrm{BDRD}$ model (where the number of domain elements $n$ is fixed) remains open.
- In May 2026, Adler and Stimpson (`arXiv:2605.10841v1`) proved constant-time testability of $\mathsf{FOMOD}$ and $\mathsf{CMSO}$ in the bounded-degree model on *finitary* graph classes $\mathcal{C}_d^c$ (bounded degree and bounded component size), explicitly confirming that the bounded-treewidth problem on $\mathcal{C}_d^w$ remains open.

## Sources

- Isolde Adler and Polly Fahey, "Faster Property Testers in a Variation of the Bounded Degree Model", [arXiv:2009.07770v1](https://arxiv.org/abs/2009.07770), Sep 2020 (FSTTCS 2020), Abstract and Section 1.
- Isolde Adler and Jenny Stimpson, "Constant time testability of first-order logic with modulo counting on finitary graphs", [arXiv:2605.10841v1](https://arxiv.org/abs/2605.10841), May 2026.
