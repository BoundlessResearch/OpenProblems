# Sufficiency of Polyhedral Invariants for Linear Ranking Functions of SLC Loops

## Question

Are polyhedral invariants sufficient for deciding whether a linear ranking function (LRF) exists for a given single-path linear-constraint (SLC) loop $T(\vec{x}, \vec{x}')$ with respect to a polyhedral set of initial states $S_0$? Equivalently, does the reachable transition relation $T_{S_0}$ admit an LRF if and only if there exists a polyhedral invariant $I(\vec{x})$ (specifically, an inductive polyhedral invariant containing $S_0$ and closed under $T$) such that $T(\vec{x}, \vec{x}') \wedge I(\vec{x})$ admits an LRF?

## Known

- Without an initial-state restriction ($S_0 = \mathbb{Q}^n$), existence of an LRF for a rational SLC loop $T$ is decidable in polynomial time via Farkas' Lemma and linear programming (Podelski and Rybalchenko, 2004).
- With a polyhedral initial set $S_0$, restricting $T$ directly to $T_{S_0}$ (transitions $(\vec{x}, \vec{x}') \in T$ with $\vec{x} \in \operatorname{reach}(T, S_0)$) yields a transition relation whose reachable set need not be convex or polyhedral.
- Ben-Amram, Genaim, Ouaknine, and Worrell (2026, Chapter 4, Section 4.1.1, Open Problem 4) note that if polyhedral invariants are *not* sufficient, a natural secondary question is whether it is even decidable whether a supporting polyhedral invariant $I(\vec{x})$ exists making $T(\vec{x}, \vec{x}') \wedge I(\vec{x})$ admit an LRF.
- While Monniaux (2019; 2026, `hal-05763487`) proved undecidability of polyhedral inductive invariants for control-location unreachability in multi-transition piecewise-affine systems, and Karimov, Ouaknine, and Worrell (`arXiv:2612.11770`, 2026) proved decidability of *universal* termination (all initial states) for linear constraint loops over $\mathbb{R}$ via rational multi-stage ranking functions, the sufficiency of polyhedral invariants for LRF existence with respect to $S_0$ remains open.

In the primary source ([arXiv:2509.06752](https://arxiv.org/abs/2509.06752)), the authors state verbatim: "This subarea of program analysis is challenging due to the existence of undecidable problems, and this Survey systematically explores approaches that mitigate this inherent difficulty."

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026), *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages 10(1–2):1–145 ([arXiv:2509.06752v3](https://arxiv.org/abs/2509.06752)), Chapter 4, Section 4.1.1, Open Problem 4.
- Toghrul Karimov, Joël Ouaknine, and James Worrell (2026), *Termination is Decidable for Linear Constraint Loops over the Reals* ([arXiv:2612.11770v1](https://arxiv.org/abs/2612.11770)).
