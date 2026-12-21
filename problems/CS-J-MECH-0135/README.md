# The Chen–Zwicker conjecture: is the $\mathrm{EF1}^{\mathrm{outer}}$ spectrum of every connected graph contiguous?

## Question

For a connected graph $G$ and a given valuation class, the $\mathrm{EF1}^{\mathrm{outer}}$ spectrum is the set of integers $k\ge1$ such that every instance with $k$ agents and valuations in that class over the vertices of $G$ admits a connected allocation (empty bundles permitted) that is envy-free up to one outer good (an item can be removed from the envied bundle, keeping it connected, to remove the envy). The Chen–Zwicker conjecture states that this spectrum is a non-empty initial string of "yes", followed by a possibly empty string of "no", followed by an infinite string of "yes". Does this hold for every connected graph? (`Statement.lean` specifically formalizes the class of **arbitrary (heterogeneous) nonnegative additive valuations**, as distinct from common additive, common monotone, or common binary additive valuations.)

## Known

Nicolas Bousquet, Frank Connor, Agnès Totschnig, and Sébastien Zeitoun ("Fair Division of Graphs: Beyond Traceability", arXiv:2608.29902v1, 30 August 2026) record this as Conjecture 1, attributed to Jiehua Chen and William S. Zwicker ("Cutsets and EF1 Fair Division of Graphs", arXiv:2402.05884, 8 February 2024; extended abstract at AAMAS '24, May 2024, pp. 2192–2194): *"The EF1^outer spectrum of any connected graph must be composed of an initial yes string, followed by a (possibly empty) no string, followed by an infinite string of yes."* Immediately afterward, Bousquet et al. write: *"They give some examples to support this conjecture and define a notion of generalized cutset, whose presence in a graph ensures the contiguity of the no string."*

Bousquet et al. establish several special cases and complexity results: Conjecture 1 holds for common binary additive valuations on trees (Theorem 7), a tree threshold of at least $(1 - C/\ell)n$ (Theorem 21), a universal guarantee on double suns for common monotone valuations (Theorem 5), and $\mathsf{NP}$-completeness of deciding existence for binary additive valuations (Theorem 30). This general conjecture is distinct from, and cross-referenced with, the double-sun heterogeneous special case studied in the same paper (site entry CS-J-MECH-0038). arXiv and web searches through December 2026 found no resolution.

## Sources

- [Fair Division of Graphs: Beyond Traceability](https://arxiv.org/abs/2608.29902)
- [Cutsets and EF1 Fair Division of Graphs (AAMAS 2024)](https://arxiv.org/abs/2402.05884)
