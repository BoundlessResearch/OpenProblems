# The Chen–Zwicker conjecture: is the $\mathrm{EF1}^{\mathrm{outer}}$ spectrum of every connected graph contiguous?

## Question

For a connected graph $G$ and a given valuation class, the $\mathrm{EF1}^{\mathrm{outer}}$ spectrum is the set of integers $k\ge1$ such that every instance with $k$ agents and valuations in that class over the vertices of $G$ admits a connected allocation (empty bundles permitted) that is envy-free up to one outer good (an item can be removed from the envied bundle, keeping it connected, to remove the envy). The Chen–Zwicker conjecture states that this spectrum is a non-empty initial string of "yes", followed by a possibly empty string of "no", followed by an infinite string of "yes". Does this hold for every connected graph? (`Statement.lean` specifically formalizes the class of **arbitrary (heterogeneous) nonnegative additive valuations**, as distinct from common additive, common monotone, or common binary additive valuations.)

## Known

The Chen–Zwicker conjecture (arXiv:2402.05884, AAMAS 2024; also Bousquet et al., arXiv:2608.29902, Conjecture 1) asserted that the $\mathrm{EF1}^{\mathrm{outer}}$ spectrum of any connected graph is contiguous (a yes prefix, a no interval, and an infinite yes suffix). The conjecture was refuted by Salem Levinstein ("An Eight-Vertex Counterexample to the Chen–Zwicker EF1_outer Spectrum Conjecture", 25 November 2026, DOI 10.5281/zenodo.24536131), exhibiting an 8-vertex graph whose spectrum contains 3 but neither 2 nor 4 across all valuation classes between common binary additive and heterogeneous monotone valuations. Further 8-vertex counterexamples for common additive/monotone valuations were provided by Tomás Correia (10 December 2026, DOI 10.5281/zenodo.25053334).

## Sources

- [Salem Levinstein, An Eight-Vertex Counterexample to the Chen–Zwicker EF1_outer Spectrum Conjecture (2026)](https://doi.org/10.5281/zenodo.24536131)
- [Tomás Correia, Counterexamples to the Chen-Zwicker EF1_outer Spectrum Conjecture (2026)](https://doi.org/10.5281/zenodo.25053334)
- [Fair Division of Graphs: Beyond Traceability](https://arxiv.org/abs/2608.29902)
- [Cutsets and EF1 Fair Division of Graphs (AAMAS 2024)](https://arxiv.org/abs/2402.05884)
