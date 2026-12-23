# Is computing an approximate electrostatic equilibrium point CLS-complete or PPAD-complete?

## Question

Consider the total search problem (here denoted $\mathrm{ElecEq}$) of finding an $\varepsilon$-approximate equilibrium point of a **generalized** continuously differentiable electrostatic potential $f : \mathbb{R}^d \setminus P \to \mathbb{R}$ given by an arithmetic circuit (together with its gradient $\nabla f$), where $P \subset \mathbb{R}^d$ is a finite set of point singularities (with $|P| \ge 2$, avoiding degenerate cases such as a single charge or zero net charge where equilibria need not exist; Footnote 7 of Ghosh, Goldberg, and Hollender, ITCS 2026). To guarantee totality on a bounded domain containing all exact equilibria (Footnote 3), $f$ satisfies the boundary conditions of §1.1.2 / Appendix B: sufficiently far from $P$ the net force $-\nabla f$ points away from $P$, and near each singularity $p \in P$ the force points uniformly away from or towards $p$. Given $\varepsilon > 0$, the goal is to find a point $x \in \mathbb{R}^d \setminus P$ where $\|\nabla f(x)\| \le \varepsilon$ (or a violation of the boundary/Lipschitz promises).

Ghosh, Goldberg, and Hollender prove that even for $d = 2$ and $|P| = 2$, this generalized circuit-encoded problem is CLS-hard and lies in PPAD (Informal Theorem 4 / Open Problem 3), where $\mathrm{CLS} = \mathrm{PPAD} \cap \mathrm{PLS}$. What is its exact complexity: is it CLS-complete, is it PPAD-complete, or does it sit strictly between the two classes? *(By contrast, for standard Coulomb potentials, fixed-dimension $\varepsilon$-approximate equilibria are computable in polynomial time by Theorem 3.1 / Informal Theorem 1, while high-dimensional Coulomb potentials form a separate open question, Open Problem 2.)*

## Known

Ghosh, Goldberg, and Hollender ("Computing Equilibrium Points of Electrostatic Potentials", ITCS 2026, `arXiv:2512.03249`, `LIPIcs.ITCS.2026.69`) establish two distinct families of results. First, for standard Coulomb potentials (and more generally well-behaved potentials) in fixed dimension $d$, they give an algorithm approximating the potential by piecewise Taylor series on an adaptively refined grid that computes an $\varepsilon$-approximate equilibrium in time polynomial in the input size and $\log(1/\varepsilon)$ (Theorem 3.1 / Informal Theorem 1), and under a $\delta$-strong non-degeneracy assumption compute a strong $\varepsilon$-approximation efficiently (Informal Theorem 2). Second, for generalized circuit-encoded continuously differentiable potentials with singularities (already for $d = 2$ and $|P| = 2$), they prove PPAD membership via a topological hairy-ball / genus-$|P|$ surface-gluing argument (§1.1.2 and Appendix B) and prove CLS-hardness, explicitly stating they are *"leaving its precise classification as an intriguing open problem"* (Open Problem 3).

CLS was shown equal to $\mathrm{PPAD} \cap \mathrm{PLS}$ by Fearnley, Goldberg, Hollender, and Savani. arXiv and web searches in December 2026 found no resolution of whether the generalized electrostatic equilibrium problem is CLS-complete or PPAD-complete; related 2026 work on CLS-completeness concerns competitive equilibria in Fisher markets with chores, a different problem.

## Sources

- [Computing Equilibrium Points of Electrostatic Potentials (arXiv:2512.03249)](https://arxiv.org/abs/2512.03249)
- [Computing Equilibrium Points of Electrostatic Potentials (ITCS 2026, LIPIcs.ITCS.2026.69)](https://doi.org/10.4230/LIPIcs.ITCS.2026.69)
