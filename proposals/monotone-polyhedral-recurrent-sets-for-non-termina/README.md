# Monotone Polyhedral Recurrent Sets for Non-Terminating Rational SLC Loops

## Question

A **single-path linear-constraint (SLC) loop** over $\mathbb{Q}^d$ ($d \ge 1$) is a finite conjunction $Q \subseteq \mathbb{Q}^{2d}$ of rational linear inequalities on transitions $(x, x') \in \mathbb{Q}^d \times \mathbb{Q}^d$. Let $\operatorname{proj}_x(Q) = \{x \in \mathbb{Q}^d \mid \exists x' \in \mathbb{Q}^d,\, (x, x') \in Q\}$ denote the guard polyhedron, and let $\operatorname{proj}_x(Q)^\# = \{(a, b) \in \mathbb{Q}^{d+1} \mid a \cdot x + b \ge 0 \text{ for all } x \in \operatorname{proj}_x(Q)\}$ be its dual cone of implied linear inequalities.

A **polyhedral recurrent set of transitions** for $Q$ is a nonempty polyhedron $G \subseteq Q$ satisfying $\operatorname{proj}_{x'}(G) \subseteq \operatorname{proj}_x(G)$. Following Ben-Amram, Doménech, and Genaim (SAS 2019) and Definition 6.4 (`def:mrset`) of Ben-Amram, Genaim, Ouaknine, and Worrell (`arXiv:2509.06752v3`), $G$ is **monotone** if $a \cdot x + b \le a \cdot x' + b$ for all $(x, x') \in G$ and all $(a, b) \in \operatorname{proj}_x(Q)^\#$.

Open Problem 12 of Ben-Amram, Genaim, Ouaknine, and Worrell (`arXiv:2509.06752v3`, Section 6.4):

> **Does every non-terminating rational SLC loop have a monotone (polyhedral) recurrent set?**

## Known

- **Iterative refinement algorithm**: Ben-Amram, Doménech, and Genaim (`arXiv:1811.07340v2`, SAS 2019) introduced the backward refinement operator $F(Q_i) = Q_i \land \bigwedge_j (a_j \cdot x \le a_j \cdot x')$ ranging over generators $(a_j, b_j)$ of $\operatorname{proj}_x(Q_i)^\#$. Whenever $F^i(Q)$ reaches a nonempty fixpoint $F^i(Q) = F^{i+1}(Q)$ in finitely many steps, it produces a monotone polyhedral recurrent set of transitions witnessing rational non-termination; however, $F^i(Q)$ can strictly shrink forever, leaving open both whether a monotone polyhedral recurrent set always exists and whether $F$ finds one if it exists.
- **2026 real-termination decidability**: Karimov, Ouaknine, and Worrell (`arXiv:2612.11770v1`, December 2026) proved that universal termination of linear constraint loops over $\mathbb{R}$ is decidable in arbitrary dimension via real affine recurrent cones, while explicitly noting that their method does not apply to termination over $\mathbb{Q}$ or $\mathbb{Z}$ and does not resolve the existence of rational monotone polyhedral recurrent sets.
- **Status through December 2026**: Open.

In the primary source ([arXiv:2509.06752](https://arxiv.org/abs/2509.06752)), the authors state verbatim: "This subarea of program analysis is challenging due to the existence of undecidable problems, and this Survey systematically explores approaches that mitigate this inherent difficulty."

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell, *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages **10**(1–2):1–145 (2026) / [`arXiv:2509.06752v3`](https://arxiv.org/abs/2509.06752) (July 2026; Section 6.4, Open Problem 12).
- Amir M. Ben-Amram, Jesús J. Doménech, and Samir Genaim, *Multiphase-Linear Ranking Functions and their Relation to Recurrent Sets*, SAS 2019 / [`arXiv:1811.07340v2`](https://arxiv.org/abs/1811.07340) (January 2019).
- Toghrul Karimov, Joël Ouaknine, and James Worrell, *Termination is Decidable for Linear Constraint Loops over the Reals*, [`arXiv:2612.11770v1`](https://arxiv.org/abs/2612.11770) (December 2026).
