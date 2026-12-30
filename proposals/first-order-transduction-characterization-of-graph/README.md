# First-Order Transduction Characterization of Graph Classes with Unbounded Cliquewidth via Wall Subdivisions

## Question

Let $\mathcal{C}$ be a class of finite simple graphs. Does $\mathcal{C}$ have unbounded cliquewidth if and only if there is a first-order ($\mathrm{FO}$) transduction $\mathsf{T}$ (allowing unary vertex coloring, a first-order adjacency/domain interpretation, and induced restriction) such that $\mathsf{T}(\mathcal{C})$ contains some subdivision of every elementary wall $W_r$?

Equivalently, must every graph class of unbounded cliquewidth $\mathrm{FO}$-transduce a graph class containing arbitrarily large subdivided walls?

## Known

- In the weaker logic $\mathrm{CMSO}$ (monadic second-order logic with modular counting predicates), Courcelle and Oum (2007) proved that a graph class $\mathcal{C}$ has unbounded cliquewidth if and only if $\mathcal{C}$ $\mathrm{CMSO}$-transduces the class of all finite grids (equivalently, all finite graphs under $\mathrm{CMSO}$-transductions over incidence/adjacency via vertex-minors), and replacing grids with subdivisions of walls yields an analogous $\mathrm{CMSO}$ characterization.
- Pilipczuk (arXiv:2501.04166v1, Conjecture 5, attributing the conjecture to Gajarský, Pilipczuk, and Toruńczyk, 2022) highlights that strengthening $\mathrm{CMSO}$ to $\mathrm{FO}$ transductions remains open, and that a positive answer would imply that the bounded-cliquewidth classes are preserved under replacing $\mathrm{CMSO}$ with $\mathrm{MSO}$ in the transduction hierarchy (connected to Seese's conjecture).
- For the sparser parameter of linear cliquewidth, Bojańczyk and Ohlmann (arXiv:2501.17556v5, 2025/2026) resolved the linear-cliquewidth analogue by showing that every class of bounded cliquewidth and unbounded linear cliquewidth $\mathrm{FO}$-transduces a class containing subdivisions of all binary trees (and $\mathrm{CMSO}$-transduces all trees without copying).
- Siebertz (arXiv:2611.36387v1, November 2026) constructed definable $\mathrm{MSO}$ clique-expression decompositions for every class of bounded cliquewidth, while leaving Seese's conjecture and the $\mathrm{FO}$ wall-subdivision obstruction characterization of unbounded cliquewidth (Conjecture 5) open.

In the primary source ([arXiv:2501.04166](https://arxiv.org/abs/2501.04166)), the authors state verbatim: "Graph transformations definable in logic can be described using the notion of transductions."

## Sources

- Michał Pilipczuk, *Graph classes through the lens of logic*, arXiv:2501.04166v1 (2025), Section 5 (Outlook), Conjecture 5: https://arxiv.org/abs/2501.04166
- Mikołaj Bojańczyk and Pierre Ohlmann, *Trees in graphs of large linear cliquewidth*, arXiv:2501.17556v5 (2025/2026): https://arxiv.org/abs/2501.17556
- Sebastian Siebertz, *Definable decompositions for graphs of bounded cliquewidth*, arXiv:2611.36387v1 (2026): https://arxiv.org/abs/2611.36387
