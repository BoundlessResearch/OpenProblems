# Canonical Order and Free Completely Iterative Algebras for Accessible Set Functors

## Question

For a general accessible ($\lambda$-accessible) endofunctor $F : \mathbf{Set} \to \mathbf{Set}$ (replacing the finitary assumption), can the free $F$-algebra $\Phi X$ and the free completely iterative $F$-algebra $\Psi X$ (on a nonempty set $X$ with a chosen element) be canonically equipped with partial orders such that $\Phi X$ and $\Psi X$ share the same conservative completion (and in the bicontinuous case $\Psi X$ is the conservative cpo completion of $\Phi X$), with solutions of recursive equations in $\Psi X$ obtained as joins of canonical chains of approximate solutions in $\Phi X$?

In Adámek (*CSL 2020*, `LIPIcs.CSL.2020.7` / `arXiv:1906.11166v2`, Section 6, `Open problem`), the author states:

> "It is an open problem whether an analogous result can be proved for accessible set functors in general."

Immediate next sentence:

> "Another important question is whether there is a reasonable class of locally finitely presentable categories such that a similar order of free iterative algebras can be presented for every finitary endofunctor."

## Known

- **Finitary set functors (`LIPIcs.CSL.2020.7` / `arXiv:1906.11166v2`)**: Adámek proves that for every finitary endofunctor $F : \mathbf{Set} \to \mathbf{Set}$ (preserving filtered colimits), choosing an element in $X \neq \emptyset$ yields a canonical partial order on both the free algebra $\Phi X$ and the free completely iterative algebra $\Psi X$ (via presenting $F$ as a quotient of a polynomial signature functor $H_\Sigma$ ordered by tree cutting). In general, $\Phi X$ and $\Psi X$ share the same conservative completion; when $F$ is bicontinuous, $\Psi X$ is the cpo conservative completion of $\Phi X$, its algebra structure is the unique continuous extension of $\Phi X$, and every recursive equation $e$ in $\Psi X$ has its unique solution equal to the join of a canonical $\omega$-chain of approximate solutions in $\Phi X$.
- **Subsequent work (2021–2025)**: Adámek, Dostál, and Velebil (`hal-03232353v1`, 2021) addressed a related metric formulation for finitary endofunctors on strongly locally finitely presentable categories (constructing ultrametrics on free iterative algebras), and later categorical surveys (including Adámek–Milius–Moss monograph work and CALCO 2025) have not generalized the order-theoretic / conservative-completion characterization of $\Phi X$ and $\Psi X$ to arbitrary accessible ($\lambda$-accessible) set functors.

In the primary source ([arXiv:1906.11166](https://arxiv.org/abs/1906.11166)), the authors state verbatim: "For every finitary set functor F we demonstrate that free algebras carry a canonical partial order."

## Sources

- Jiří Adámek, *"On Free Completely Iterative Algebras"*, 28th EACSL Annual Conference on Computer Science Logic (CSL 2020), LIPIcs Vol. 152, Article 7, pp. 7:1–7:17. [DOI:10.4230/LIPIcs.CSL.2020.7](https://doi.org/10.4230/LIPIcs.CSL.2020.7)
- Preprint: [arXiv:1906.11166v2](https://arxiv.org/abs/1906.11166) (Open problem, `iterative5.tex`)
