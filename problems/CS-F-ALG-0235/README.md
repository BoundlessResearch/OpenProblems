# Tightness of the Cubic Upper Bound on Maximal Repeats in LZ77-Compressed Strings Without High Powers

## Question

For strings without high powers (e.g., when $q$ is small relative to $z$, such as $3 \le q < z$, or for fixed constant $q \ge 3$), is the upper bound $3q(z + 1)^3 - 2 = O(q z^3)$ of Pape-Lange (CPM 2019, Theorem 1) on the number of maximal repeats in a string with $z$ self-referential LZ77-factors and no $q$-th powers still tight up to a constant factor?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CPM.2019.18):

> "This paper presents and proves a new non-trivial upper bound on the number of maximal repeats of compressed strings."


- Pape-Lange (CPM 2019, Theorem 1) proved that every string $S$ with $z$ self-referential LZ77-factors and no $q$-th powers has at most $3q(z + 1)^3 - 2$ maximal repeats (and at most $3q(z + 1)^3$ nodes in its Compacted Directed Acyclic Word Graph, CDAWG).
- Theorem 2 of Pape-Lange (CPM 2019) constructs, for $2000 \le z \le q$, a string without $q$-th powers having $z$ LZ77-factors and at least $\frac{1}{500} q z^3$ maximal repeats, establishing tightness up to a constant factor when $q \ge z$.
- However, that lower-bound family relies on containing powers of exponent larger than the parameter $d \approx z/3$; when the highest power $p$ is smaller than $z$, the construction yields only $c p^3 z$ maximal repeats, leaving open whether $\Theta(q z^3)$ remains tight when strings avoid high powers (CPM 2019 Section 5, p. 18:12; reaffirmed in Pape-Lange's 2023 PhD thesis, Section 7.4, p. 140).

## Sources

- Julian Pape-Lange, "On Maximal Repeats in Compressed Strings", *30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019)*, LIPIcs Vol. 128, Article 18, pp. 18:1–18:13 (`10.4230/LIPIcs.CPM.2019.18`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol128-cpm2019/LIPIcs.CPM.2019.18/LIPIcs.CPM.2019.18.pdf).
- Julian Pape-Lange, *Upper Bounds on Compression Measures and Related Structures*, PhD Thesis, Technische Universität Chemnitz (2023), Section 7.4, [PDF](https://monarch.qucosa.de/api/qucosa%3A87911/attachment/ATT-0/).
