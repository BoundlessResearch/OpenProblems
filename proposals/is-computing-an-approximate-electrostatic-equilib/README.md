# Is computing an approximate electrostatic equilibrium point CLS-complete or PPAD-complete?

## Question

Consider the total search problem of finding an $\varepsilon$-approximate equilibrium point of a generalized electrostatic potential: given $k$ fixed charges in $\mathbb R^d$ with nonzero strengths, find a point where the net force has norm at most $\varepsilon$ (such points are guaranteed to exist). Call this problem $\mathrm{ElecEq}$. Ghosh, Goldberg and Hollender prove that $\mathrm{ElecEq}$ is CLS-hard and lies in PPAD (where $\mathrm{CLS}=\mathrm{PPAD}\cap\mathrm{PLS}$). What is its exact complexity: is $\mathrm{ElecEq}$ CLS-complete (it reduces back to CLS), or is it PPAD-complete (PPAD reduces to it), or does it sit strictly between the two classes?

## Known

Ghosh, Goldberg and Hollender (Computing Equilibrium Points of Electrostatic Potentials, ITCS 2026, arXiv:2512.03249) give an algorithm approximating the potential by piecewise Taylor series on an adaptively refined grid, placing the generalized equilibrium-point problem in PPAD, and prove it is CLS-hard; under a strong-non-degeneracy assumption an approximate equilibrium can be computed efficiently, and in fixed dimension $\varepsilon$-approximate equilibria are computable in time polynomial in the input and $\log(1/\varepsilon)$. They state they are "leaving its precise classification as an intriguing open problem", i.e. whether the problem is CLS-complete or PPAD-complete (or neither) is unresolved. CLS was shown equal to $\mathrm{PPAD}\cap\mathrm{PLS}$ by Fearnley, Goldberg, Hollender and Savani. arXiv, OpenAI and Valency searches in December 2026 found no resolution; related 2026 work on CLS-completeness concerns competitive equilibria in Fisher markets with chores, a different problem.

## Sources

- [Computing Equilibrium Points of Electrostatic Potentials](https://arxiv.org/abs/2512.03249)
