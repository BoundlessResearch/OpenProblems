# Decidability and Complexity of Linear Ranking Functions for Rational SLC Loops with Polyhedral Initial States

## Question

Given a rational single-path linear-constraint (SLC) loop specified by a transition polyhedron $T(\vec{x}, \vec{x}') \subseteq \mathbb{Q}^{2n}$ and a polyhedral set of initial states $S_0 \subseteq \mathbb{Q}^n$, is it decidable whether $T$ admits an affine linear ranking function (LRF) $\rho(\vec{x}) = \vec{\lambda}\cdot\vec{x} + \lambda_0$ with respect to $S_0$—that is, satisfying $\rho(\vec{x}) \ge 0$ and $\rho(\vec{x}) - \rho(\vec{x}') \ge 1$ on all transitions $(\vec{x}, \vec{x}') \in T$ whose pre-state $\vec{x}$ is reachable from $S_0$—and if decidable, what is the exact computational complexity of this problem?

## Known

From the source abstract (arXiv:2509.06752):

> "This paper provides an overview of techniques in termination analysis for programs with numerical variables and transitions defined by linear constraints."


- Without an initial-state restriction ($S_0 = \mathbb{Q}^n$), existence of an LRF for a rational SLC loop is decidable in polynomial time via Farkas' Lemma and linear programming (Podelski and Rybalchenko, 2004; Chapter 4, Section 4.1.1 of Ben-Amram, Genaim, Ouaknine, and Worrell, `arXiv:2509.06752v3`).
- Restricting to reachable transitions $T|_{S_0}$ makes the problem strictly harder: the concrete loop $T = \{x \ge 0, x' \le x - y, y' \ge y + 1\}$ (`Example ex:slc:init:0`) has no universal LRF on $\mathbb{Q}^2$, yet admits $\rho(x,y) = x$ with respect to $S_0 = \{y = 1\}$.
- Ben-Amram (`arXiv:1408.5955v1`, 2014) proved that deciding whether a rational SLC loop admits an LRF with respect to a polyhedral initial set $S_0$ is $\mathsf{PSPACE}$-hard (even when the loop is known to terminate).
- No matching upper bound or undecidability proof is known (`arXiv:2509.06752v3`, Ch. 4, §4.1.1, Open Problem 3). While Karimov, Ouaknine, and Worrell (`arXiv:2612.11770v1`, November 2026) recently proved decidability of *universal* termination for linear-constraint loops over $\mathbb{R}$, that result neither restricts to reachable states from $S_0$ nor decides existence of a single-stage LRF. A closely related open question (`Open Problem 4`, curated as `a related open problem`) asks whether *inductive polyhedral invariants* always suffice when an LRF with respect to $S_0$ exists.

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026), *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages 10(1–2):1–145 ([arXiv:2509.06752v3](https://arxiv.org/abs/2509.06752)), Chapter 4, Section 4.1.1, Open Problem 3.
- Amir M. Ben-Amram (2014), *The Hardness of Finding Linear Ranking Functions for Lasso Programs* ([arXiv:1408.5955v1](https://arxiv.org/abs/1408.5955)).
- Toghrul Karimov, Joël Ouaknine, and James Worrell (2026), *Termination is Decidable for Linear Constraint Loops over the Reals* ([arXiv:2612.11770v1](https://arxiv.org/abs/2612.11770)).
