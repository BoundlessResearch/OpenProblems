# First-Order Transduction Obstruction Characterization of Unbounded Linear Cliquewidth via Subdivided Binary Trees

## Question

For graph classes $\mathcal{C}$ and $\mathcal{D}$, write $\mathcal{D} \sqsubseteq_{\mathrm{FO}} \mathcal{C}$ if $\mathcal{C}$ first-order ($\mathrm{FO}$) transduces $\mathcal{D}$ (i.e., there exists a coloring followed by a fixed $\mathrm{FO}$ interpretation—with or without bounded copying, as in Pilipczuk `arXiv:2501.04166v1`, Section 5—such that every graph in $\mathcal{D}$ is isomorphic to an induced subgraph of a graph produced from some graph in $\mathcal{C}$).

**Conjecture 4 (`arXiv:2501.04166v1`, Section 5; Gajarský, Pilipczuk, and Toruńczyk):** A class of graphs $\mathcal{C}$ has unbounded linear cliquewidth if and only if $\mathcal{C}$ $\mathrm{FO}$-transduces a class $\mathcal{D}$ that contains some subdivision of every binary tree.

## Known

- Pilipczuk (*Graph classes through the lens of logic*, `arXiv:2501.04166v1`, January 2025, Section 5 *Outlook*) attributes Conjecture 4 to joint work with Jakub Gajarský and Szymon Toruńczyk (2022), noting its equivalence to the hypothesis that classes of bounded linear cliquewidth form the largest $\mathrm{FO}$ ideal whose intersection with weakly sparse graph classes has bounded pathwidth.
- Every class containing subdivisions of all binary trees has unbounded pathwidth and therefore unbounded linear cliquewidth; since bounded linear cliquewidth is preserved by $\mathrm{FO}$ transductions, the backward implication holds automatically (`arXiv:2501.04166v1`, Section 5). The open direction is proving necessity: that every class $\mathcal{C}$ of unbounded linear cliquewidth $\mathrm{FO}$-transduces a class containing some subdivision of every binary tree.
- Bojańczyk and Ohlmann (*Trees in graphs of large linear cliquewidth*, LICS 2025 / `arXiv:2501.17556v5`, revised June 25, 2026) resolved the bounded-cliquewidth special case affirmatively (Corollary 2(2)): every graph class of bounded cliquewidth and unbounded linear cliquewidth admits a surjective $\mathrm{FO}$ transduction to a class containing subdivisions of all binary trees. For general classes (without assuming bounded cliquewidth), Bojańczyk and Ohlmann only obtain $\mathrm{CMSO}$-transducibility of all trees (`arXiv:2501.17556v5`, Section 6 *Conclusions*), leaving Conjecture 4 open when both cliquewidth and linear cliquewidth are unbounded.
- Brignall, Opler, and Vatter (*Linear clique-width and modular decomposition*, `arXiv:2602.22089v1`, February 2026) analyze linear cliquewidth structurally via modular decomposition without establishing the general $\mathrm{FO}$-transduction obstruction characterization.
- Related open problem from the same survey (`arXiv:2501.04166v1`, Section 5): Conjecture 5 asks analogously whether a class has unbounded cliquewidth if and only if it $\mathrm{FO}$-transduces a class containing some subdivision of every wall, and Conjecture 6 (`B250ccf-TC1257`) concerns $\mathrm{FO}$-incomparability of surface-embeddable graph classes.

In the primary source ([arXiv:2501.04166](https://arxiv.org/abs/2501.04166)), the authors state verbatim: "Graph transformations definable in logic can be described using the notion of transductions."

## Sources

- Michał Pilipczuk (2025), *Graph classes through the lens of logic* ([arXiv:2501.04166v1](https://arxiv.org/abs/2501.04166)), Section 5 (Outlook, Conjecture 4).
- Mikołaj Bojańczyk and Pierre Ohlmann (2025 / 2026), *Trees in graphs of large linear cliquewidth* (LICS 2025 / [arXiv:2501.17556v5](https://arxiv.org/abs/2501.17556)), Section 1 (Corollary 2) and Section 6 (Conclusions).
- Robert Brignall, Michal Opler, and Vincent Vatter (2026), *Linear clique-width and modular decomposition* ([arXiv:2602.22089v1](https://arxiv.org/abs/2602.22089)).
