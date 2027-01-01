# Constant-Time Testability of Counting Monadic Second-Order Properties on Bounded-Degree Bounded-Treewidth Relational Databases

## Question

In the classical bounded-degree model of property testing for finite relational databases over a fixed relational signature $\sigma$ with maximum degree at most $d$, distance between two $n$-element $\sigma$-structures is normalized by the number of tuple (edge) additions or deletions required to transform one structure into another. Adler and Harwath (STACS 2018) proved that on classes of relational databases of bounded degree $d$ and bounded tree-width $k$, every property expressible in counting monadic second-order logic ($\mathrm{CMSO}$) is $\varepsilon$-testable with constant query complexity $q(\varepsilon, d, k)$ and sublinear running time. Adler and Fahey (arXiv:2009.07770v1) achieve constant running time only in a modified distance model that also permits vertex (element) modifications. Determine whether every $\mathrm{CMSO}$-definable property on relational databases of bounded degree and bounded tree-width is testable in constant running time $T(\varepsilon, d, k)$ (independent of the domain size $n$) in the classical bounded-degree tuple-modification model, or prove a super-constant running-time lower bound.

## Known

Constant-time property testing for logical queries underpins sublinear database auditing, schema verification, and approximate query answering on large sparse relational stores. While Adler and Fahey (arXiv:2009.07770v1) resolve constant-time $\mathrm{CMSO}$ testability under combined tuple-and-element edits, the classical bounded-degree model remains open.

As stated in the primary source: "It remains open whether this can be improved to constant running time."

## Sources

- [Faster Property Testers in a Variation of the Bounded Degree Model (arXiv:2009.07770)](https://arxiv.org/abs/2009.07770)
