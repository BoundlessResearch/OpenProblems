# Is the containment $\exists\mathbb{R}^\Sigma \subseteq \mathsf{PSPACE}$ of the existential theory of the reals with summation operators strict?

## Question

The complexity class $\exists\mathbb{R}^\Sigma$ extends the existential theory of the reals by Boolean summation operators $\sum_{b\in\{0,1\}} e$ (exponential sums). The class is known to satisfy $\exists\mathbb{R}\subseteq\exists\mathbb{R}^\Sigma\subseteq\mathsf{PSPACE}$. Is the containment $\exists\mathbb{R}^\Sigma\subseteq\mathsf{PSPACE}$ strict? Equivalently, does the $\mathsf{PSPACE}$-complete language $\mathrm{TQBF}$ fail to reduce (polynomial-time many-one) to the $\exists\mathbb{R}^\Sigma$-complete satisfiability problem for summation-ETR formulas over the reals?

## Known

Bläser, Dörfler, Liśkiewicz and van der Zander ("The Existential Theory of the Reals with Summation Operators", arXiv:2405.04697, ISAAC 2024) introduce $\exists\mathbb{R}^\Sigma$, prove $\exists\mathbb{R}^\Sigma\subseteq\mathsf{PSPACE}$, and state, verbatim: "We conjecture that this inclusion is strict, as this class is equivalent to adding a VNP-oracle to a polynomial time nondeterministic real RAM." No resolution has appeared; arXiv and web searches in December 2026 found no 2025-2026 proof of strictness or of collapse. The problem is distinct from the real-model question $\mathrm{P}_{\mathbb R}$ versus $\mathrm{NP}_{\mathbb R}$ in the Blum-Shub-Smale model (CS-F-CPLX-0191).

## Sources

- [The Existential Theory of the Reals with Summation Operators](https://arxiv.org/abs/2405.04697)
