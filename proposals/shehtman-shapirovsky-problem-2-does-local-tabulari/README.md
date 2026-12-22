# Shehtman–Shapirovsky Problem 2: does local tabularity of a normal modal logic imply finite modal depth?

## Question

Let $\Omega$ be a finite modality alphabet and let $L$ be a normal propositional (poly)modal logic over $\Omega$ (containing all classical tautologies and the distribution axioms for each modality in $\Omega$, and closed under modus ponens, necessitation, and uniform substitution; the unimodal case is $|\Omega| = 1$). Say $L$ is *locally tabular* if for every finite $k$, there are only finitely many formulas in $k$ propositional variables up to $L$-provable equivalence. Write $\mathrm{md}\,\varphi$ for the modal depth (maximum nesting depth of modal operators) of a formula $\varphi$, and $\mathrm{md}_L\,\varphi = \min\{\mathrm{md}\,\psi : (\varphi \leftrightarrow \psi) \in L\}$ for its $L$-modal depth. Say $L$ has *finite modal depth* if $\sup_{\varphi} \mathrm{md}_L\,\varphi < \infty$ uniformly across all formulas (equivalently, uniformly in the number of variables). Finite modal depth implies local tabularity; does local tabularity of a normal modal logic $L$ conversely imply that $L$ has finite modal depth?

## Known

Originally posed by V. B. Shehtman ("Bisimulation games and locally tabular logics", *Russian Mathematical Surveys* 71:5, 2016, pp. 979–981) and restated by Ilya B. Shapirovsky ("Generalizations of The Finite Height Criterion for Local Tabularity", arXiv:2509.17612, v1 22 September 2025, v2 22 March 2026, doi:10.48550/arXiv.2509.17612), Section 6.1, verbatim: *"It is unknown if the converse is true. The following problem was stated in [She16]: Problem 2. Does local tabularity of $L$ imply that $L$ has the finite modal depth?"* Immediately following Problem 2 is Proposition 6.5 (*"If $L$ is locally tabular, then for every finite $k$, $\sup\{\mathrm{md}_L\,\varphi \dots\}$"* is finite for formulas in $k$ variables, showing the gap is uniformity over $k$), and Corollary 6.25 (Corollary 6.24 in v1) gives an equivalent height-1 cluster formulation (also presented on slide 14 of Shapirovsky's May 2026 BLAST slides as still open).

Above $\mathsf{K4}$, $\mathsf{wK4}$, and for $1$-transitive logics, local tabularity, finite modal depth, and finite height are known to be equivalent. In 2026, Rodrigo Nicolau Almeida ("Uniform Local Tabularity in Intuitionistic Logic", arXiv:2601.11208, v1 16 January 2026, v2 30 June 2026; *Proceedings AiML 2026*, EPTCS 447, pp. 35–54, doi:10.4204/EPTCS.447.3) resolved Shehtman's **superintuitionistic (intermediate) logic** analogue in the negative by constructing a locally tabular intermediate logic without a finite implication-depth bound. As Almeida notes (and Shapirovsky's May 2026 slides confirm), this does not settle the normal modal logic problem, which remains open as of December 2026. Distinct from site entries CS-F-LOG-0034, CS-F-LOG-0103, CS-F-LOG-0106 (decidability of tabularity in $\mathrm{NExt}\,\mathbf{K4}$), and CS-H-KR-0028.

## Sources

- [Generalizations of The Finite Height Criterion for Local Tabularity (arXiv:2509.17612)](https://arxiv.org/abs/2509.17612)
- [arXiv DOI (doi:10.48550/arXiv.2509.17612)](https://doi.org/10.48550/arXiv.2509.17612)
- [V. B. Shehtman, Bisimulation games and locally tabular logics (Russian Math. Surveys 71:5, 2016)](https://www.mathnet.ru/eng/rm9731)
- [Rodrigo Nicolau Almeida, Uniform Local Tabularity in Intuitionistic Logic (AiML 2026, EPTCS 447, arXiv:2601.11208)](https://arxiv.org/abs/2601.11208)
- [Ilya B. Shapirovsky, BLAST May 2026 Slides](https://math.artsandsciences.baylor.edu/sites/g/files/ecbvkj1786/files/2026-05/slides_shapirovsky.pdf)
