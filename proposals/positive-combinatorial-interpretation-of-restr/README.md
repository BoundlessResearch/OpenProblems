# Positive Combinatorial Interpretation of Restriction Coefficients from GL(n) to S_n

## Question

The $n \times n$ permutation matrices form a subgroup of $\mathrm{GL}_n(\mathbb{C})$ isomorphic to the symmetric group $S_n$. Let $V_\mu$ denote the irreducible representation (Specht module) of $S_n$ indexed by a partition $\mu \vdash n$, and let $W_\lambda(\mathbb{C}^n)$ denote the irreducible polynomial representation of $\mathrm{GL}_n(\mathbb{C})$ indexed by a partition $\lambda$ with at most $n$ parts. Restricting $W_\lambda(\mathbb{C}^n)$ to the permutation-matrix subgroup yields a multiplicity decomposition
$$
\operatorname{Res}^{\mathrm{GL}_n(\mathbb{C})}_{S_n}\big(W_\lambda(\mathbb{C}^n)\big) \cong \bigoplus_{\mu \vdash n} V_\mu^{\oplus r_{\mu\lambda}}.
$$
Equivalently, in the ring of symmetric functions, Littlewood's plethysm identity gives
$$
s_\lambda[1 + s_{(1)} + s_{(2)} + \dotsb] = \sum_{\mu} r_{\mu\lambda}\, s_\mu.
$$
The **restriction problem** asks for an explicit, manifestly positive combinatorial interpretation (i.e., a subtraction-free counting rule or polynomial-time witness characterization, placing $r_{\mu\lambda}$ in $\#\mathrm{P}$ under unary partition encoding) of the restriction coefficients $r_{\mu\lambda}$ for all partitions $\mu \vdash n$ and $\lambda$ with at most $n$ parts.

## Known

- **Algebraic and signed expressions**: Via character inner products $\langle \chi_\mu, \chi_{W_\lambda} \rangle_n$, character polynomials, or Jacobi-Trudi determinants, $r_{\mu\lambda}$ admits explicit finite alternating formulas (for example, vector-partition signed sums for the trivial multiplicity $r_{(n)\lambda}$), but these involve cancellation and do not yield a positive combinatorial rule.
- **Symmetric-function and partition-algebra frameworks**: Assaf and Speyer (2020) and Orellana and Zabrocki (2021) independently introduced the irreducible character basis of symmetric functions tied to $r_{\mu\lambda}$; Orellana, Saliola, Schilling, and Zabrocki (2022) studied restriction coefficients via partition algebras; and Mitchell Lee (`arXiv:2307.06678v4`) analyzed the Frobenius transform whose Schur-basis matrix entries are $r_{\mu\lambda}$.
- **Solved special cases**: Positive combinatorial interpretations are known only for restricted families of partitions $\lambda$ and $\mu$, including trivial and sign multiplicities $r_{(n)\lambda}$ and $r_{(1^n)\lambda}$ when $\lambda$ has two rows, two columns, or a hook shape (Narayanan, Paul, Prasad, and Srivastava, 2021 and `arXiv:2211.15252v1`); all hook-shaped partitions $\lambda = (k|\ell)$ via colored supertableaux and sign-reversing involutions (Narayanan, `arXiv:2403.03443v2`); and all partitions $\lambda$ with at most three columns ($\lambda_1 \le 3$) via plethystic coalgebra formulas (Mitchell Lee, *Algebraic Combinatorics* 9(2):543-555, 2026 / `arXiv:2506.11837v2`).
- **Status through December 2026**: Recent work on superrestriction coefficients (`arXiv:2607.14939v2`, July 2026) and modified polynomial induction (`arXiv:2610.07929v2`, October 2026) confirms that a general positive combinatorial interpretation for all classical restriction coefficients $r_{\mu\lambda}$ remains open.

In the primary source ([arXiv:2403.03443](https://arxiv.org/abs/2403.03443)), the authors state verbatim: "Finding a combinatorial interpretation for $r_{\mu\lambda}$ remains an open problem in algebraic combinatorics, called the \emph{restriction problem}."

## Sources

- Sridhar P. Narayanan, *Hook restriction coefficients*, [`arXiv:2403.03443v2`](https://arxiv.org/abs/2403.03443) (March 2024 / revised December 2025; Abstract and Section 1).
- Mitchell Lee, *Restriction coefficients for partitions with at most three columns*, *Algebraic Combinatorics* 9(2) (2026), 543-555, [`arXiv:2506.11837v2`](https://arxiv.org/abs/2506.11837).
- Tirtharaj Basu, *A superplethystic formula for superrestriction coefficients*, [`arXiv:2607.14939v2`](https://arxiv.org/abs/2607.14939) (July 2026).
- Sridhar Narayanan, Digjoy Paul, Amritanshu Prasad, and Shraddha Srivastava, *Character Polynomials and the Restriction Problem*, [`arXiv:2001.04112v2`](https://arxiv.org/abs/2001.04112) (January 2020 / April 2021).
- Mitchell Lee, *The Frobenius transform of a symmetric function*, [`arXiv:2307.06678v4`](https://arxiv.org/abs/2307.06678) (July 2023 / June 2024).
