# Expander-Graph Implication of Comparison-Based Sorting with $O(\log n)$ Fragile Complexity and $O(n \log n)$ Work

## Question

Does any comparison-based sorting algorithm with $O(\log n)$ fragile complexity (each input element participates in at most $O(\log n)$ comparisons) and $O(n \log n)$ total work imply an expander graph?

## Known

- Afshani, Fagerberg, Hammer, Jacob, Kostitsyna, Meyer, Penschuck, and Sitchinava (ESA 2019) introduced fragile complexity, measuring the worst-case (or expected) maximum number of comparisons in which any single input element takes part.
- Comparator networks of depth $f(n)$ and size $w(n)$ immediately yield comparison-based algorithms of fragile complexity $f(n)$ and work $w(n)$, and the AKS sorting network achieves $O(\log n)$ depth and $O(n \log n)$ size via expander graphs, whereas finding a simple optimal sorting network without expanders remains open.
- Afshani et al. showed that fragile complexity is strictly weaker than comparator-network depth for problems like Selection and Heap Construction (achieving $O(\log n)$ fragile complexity with $O(n)$ work), while deterministic sorting has fragile complexity $\Theta(\log n)$.
- Whether even non-oblivious comparison-based sorting algorithms achieving $O(\log n)$ fragile complexity and $O(n \log n)$ work necessarily encode/imply expanders—which would establish an equivalence between expanders, optimal sorting networks, and fragile-optimal sorting algorithms—remains an open conjecture (ESA 2019, Section 1.2, pp. 2:4–2:5).

In the primary source ([arXiv:1901.02857](https://arxiv.org/abs/1901.02857)), the authors state verbatim: "We give a number of upper and lower bounds on the fragile complexity for fundamental problems, including Minimum, Selection, Sorting and Heap Construction."

## Sources

- Peyman Afshani, Rolf Fagerberg, David Hammer, Riko Jacob, Irina Kostitsyna, Ulrich Meyer, Manuel Penschuck, and Nodari Sitchinava, "Fragile Complexity of Comparison-Based Algorithms", *27th Annual European Symposium on Algorithms (ESA 2019)*, LIPIcs Vol. 144, Article 2, pp. 2:1–2:16 (`10.4230/LIPIcs.ESA.2019.2`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol144-esa2019/LIPIcs.ESA.2019.2/LIPIcs.ESA.2019.2.pdf) and [`arXiv:1901.02857v2`](https://arxiv.org/abs/1901.02857).
