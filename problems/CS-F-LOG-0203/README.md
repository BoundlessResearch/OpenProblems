# Upper and Lower Bounds for the 1-SRC-III Resolution Proof System with 1-Symmetries

## Question

In symmetric resolution proof systems introduced by Gaevoy (2026), a $1$-symmetry is a literal bijection commuting with negation that changes at most one variable's literal pair (i.e., either the identity or flipping the polarity $x_v \leftrightarrow \overline{x}_v$ of a single variable). In the justification-based system $\mathrm{SRC\text{-}III}[1]$ (denoted `1-SRC-III`), derivations start from input clauses and apply binary resolution (without weakening) together with a symmetry rule: whenever a subderivation from previously derived clauses $B_1, \dots, B_\ell$ yields $A$ and every shifted clause $\varphi(B_i)$ under a $1$-symmetry $\varphi$ has already been derived, one may infer $\varphi(A)$ in a single step.

**Open Problem (`arXiv:2606.25895v1`, Section 6):** What are the upper and lower bounds on proof size in `1-SRC-III`? In particular, are there explicit unsatisfiable CNF families requiring super-polynomial proof size in `1-SRC-III` (or, conversely, does `1-SRC-III` admit polynomial-size upper bounds on natural hard CNF benchmarks or in general)?

## Known

From the source abstract (arXiv:2606.25895):

> "Resolution with symmetries is a natural extension of the Resolution proof system that allows to use symmetries of the formula to simplify the proof."


- Gaevoy (`arXiv:2606.25895v1` / MFCS 2026) analyzed three variants of resolution augmented with $k$-symmetries ($\mathrm{SRC\text{-}I}[k]$, $\mathrm{SRC\text{-}II}[k]$, $\mathrm{SRC\text{-}III}[k]$) and established an exponential lower bound for $\mathrm{SRC\text{-}II}[1]$ on binary pigeonhole formulas (`Binary PHP`).
- Because $\mathrm{SRC\text{-}III}[1]$ tracks justifications dynamically via subderivations rather than requiring symmetry preservation of the entire CNF or single clauses, Gaevoy notes that operating freely on conjunctions in the lower-bound argument fails, leaving both non-trivial upper bounds and super-polynomial lower bounds for `1-SRC-III` open (together with extending small-symmetry rules to proof systems stronger than Resolution).

## Sources

- Nikita Gaevoy, "The Power of Small Symmetries", [arXiv:2606.25895v1](https://arxiv.org/abs/2606.25895), Jun 2026 (also *LIPIcs MFCS 2026*, 97), Section 2 (`definitions.tex`) and Section 6 (`open.tex`).
