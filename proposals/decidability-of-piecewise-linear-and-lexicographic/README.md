# Decidability of Piecewise Linear and Lexicographic Ranking Function Synthesis for MLC Loops

## Question

Given a rational control-flow graph (CFG) program—or even a multi-path linear-constraint (MLC) loop with two paths over $\mathbb{Q}^n$—is it decidable whether the program admits a piecewise linear ranking function (piecewise LRF)? Is it decidable whether it admits a piecewise lexicographic-linear ranking function (piecewise LLRF), where both the lexicographic components and the linear guard inequalities defining the pieces are arbitrary linear expressions in the program variables?

## Known

- In their monograph on termination analysis of linear-constraint programs (`arXiv:2509.06752v3`, Chapter 9, Section 9.1, "Monotonicity Constraints and Ranking Functions"), Ben-Amram, Genaim, Ouaknine, and Worrell recall that monotonicity-constraint CFGs always admit piecewise lexicographic-linear ranking functions built from variable differences when terminating, and pose this open problem for general CFGs and rational MLC loops with arbitrary piecewise linear guards and components.
- For non-piecewise (global) linear ranking functions ($\mathrm{LRF}$) and lexicographic-linear ranking functions ($\mathrm{LLRF}$), synthesis over rational and integer SLC/MLC loops has complete polynomial-time or exponential algorithms in many standard settings (`arXiv:2509.06752v3`, Chapters 2 and 4). By contrast, adding polyhedral case-splits produces strict expressive gains (e.g., $\rho(x,y,z) = \max(x,y) - z$), and no complete synthesis or decidability procedure is known for rational MLC loops.
- Template-based heuristics (such as Leike–Heizmann, 2015) can search over fixed piecewise templates, and control-flow refinement (Doménech–Genaim–Giacobazzi, 2019) eliminates some branching, but neither gives completeness or decidability across arbitrary polyhedral piece partitions.
- Universal termination of single-path SLC loops over the reals $\mathbb{R}$ was proved decidable by Karimov, Ouaknine, and Worrell (`arXiv:2612.11770v1`, December 2026), whose paper explicitly excludes rational and integer loops and does not resolve piecewise LRF or piecewise LLRF existence for multi-path loops or CFGs.

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine, and James Worrell (2026), *Termination Analysis of Linear-Constraint Programs*, Foundations and Trends in Programming Languages 10(1–2):1–145 ([arXiv:2509.06752v3](https://arxiv.org/abs/2509.06752)), Chapter 9, Section 9.1.
- Toghrul Karimov, Joël Ouaknine, and James Worrell (2026), *Termination is Decidable for Linear Constraint Loops over the Reals* ([arXiv:2612.11770v1](https://arxiv.org/abs/2612.11770)).
