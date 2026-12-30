# Sufficiency of Finite Well-Founded Transition Covers for Rational SLC Loop Termination

## Question

For a single-path linear-constraint (SLC) loop $T(\vec{x}, \vec{x}') \subseteq \mathbb{Q}^n \times \mathbb{Q}^n$ over the rationals, does covering the single-step transition relation by a finite union of well-founded SLC loops $T \subseteq T_1 \cup \cdots \cup T_k$ (where each $T_i$ is a terminating SLC loop) necessarily imply termination of $T$?

## Known

- By Ramsey's theorem and the Podelski–Rybalchenko transition-invariant theorem (`arXiv:2509.06752v3`, Chapter 5, Section 5.1), a relation $T$ is well-founded whenever its transitive closure $T^+$ is contained in a finite union $T_1 \cup \cdots \cup T_k$ of well-founded relations. Problem #9 in Chapter 5, Section 5.9 asks whether restricting $T$ and $T_1, \dots, T_k$ to rational SLC loops allows relaxing the condition $T^+ \subseteq T_1 \cup \cdots \cup T_k$ to the single-step inclusion $T \subseteq T_1 \cup \cdots \cup T_k$.
- Over the integers $\mathbb{Z}$, the single-step relaxation fails: for $T = \{x \ge 0,\; x' = 1 - x\}$, one has $T \subseteq T_x \cup T_{-x}$ over $\mathbb{Z}$ even though $T$ admits the infinite execution $0, 1, 0, 1, \dots$ (`survey.tex`, Section 5.9). That cover does not hold over $\mathbb{Q}$ because intermediate rational states such as $x = 1/2$ fail strict integer descent constraints.
- For single-step covers built specifically from linear ranking relations $T_{\rho_i}$, Ben-Amram, Genaim, Ouaknine, and Worrell confirm sufficiency for $k \le 3$ and conjecture (`Conjecture 10`) that $T \subseteq T_{\rho_1} \cup \cdots \cup T_{\rho_k}$ implies existence of a multiphase linear ranking function (MLRF).
- Universal termination of a single SLC loop over the reals $\mathbb{R}$ was proved decidable by Karimov, Ouaknine, and Worrell (`arXiv:2612.11770v1`, 2026), who explicitly note that their methods do not settle rational or integer SLC termination and do not resolve single-step transition-invariant cover sufficiency over $\mathbb{Q}$.

In the primary source ([arXiv:2509.06752](https://arxiv.org/abs/2509.06752)), the authors state verbatim: "This subarea of program analysis is challenging due to the existence of undecidable problems, and this Survey systematically explores approaches that mitigate this inherent difficulty."

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026), *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages 10(1–2):1–145 ([arXiv:2509.06752v3](https://arxiv.org/abs/2509.06752)), Chapter 5, Section 5.9, Problem #9.
- Toghrul Karimov, Joël Ouaknine, and James Worrell (2026), *Termination is Decidable for Linear Constraint Loops over the Reals* ([arXiv:2612.11770v1](https://arxiv.org/abs/2612.11770)).
