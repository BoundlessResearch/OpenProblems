# Optimality of the Welch Bound Under the Positive Definite Function Relaxation for Mutually Unbiased Bases

## Question

For dimension $d \ge 1$, let $U(d)$ be the unitary group equipped with normalized Haar probability measure $\mu$, let $H(d) \subset U(d)$ denote the set of complex Hadamard matrices rescaled by $d^{-1/2}$ (unitary matrices whose entries all have modulus $d^{-1/2}$), and let $C_{\succeq 0}(U(d))$ denote the cone of continuous positive definite functions $f : U(d) \to \mathbb{R}$. Define the Kolountzakis–Matolcsi–Weiner (KMW) positive definite function relaxation value
$$B(d) := \inf \left\{ \int_{U(d)} f(U) \, \mathrm{d}\mu(U) \;:\; f \in C_{\succeq 0}(U(d)),\; f(I) = 1,\; f(U) \le 0 \text{ for all } U \in H(d) \right\}.$$

Can the KMW method of positive definite functions ever improve upon the Welch upper bound $d + 1$ on the number $N(d)$ of mutually unbiased bases in $\mathbb{C}^d$? Equivalently, as conjectured in Conjecture 1.11 of Bandeira, Doppelbauer, and Kunisky (`arXiv:2202.13259v1`), does $B(d) = d + 1$ hold for every $d \ge 1$?

## Known

- By Kolountzakis, Matolcsi, and Weiner (2018), any collection of $N$ mutually unbiased bases in $\mathbb{C}^d$ satisfies $N \le B(d)$ (and $B(d) \le d + 1$, recovering the Welch / Bandyopadhyay et al. bound when $d$ is a prime power and $N(d) = d + 1$ exists).
- Bandeira, Doppelbauer, and Kunisky (2022, `arXiv:2202.13259v1`) study the polynomial restrictions $B_{\le k}(d)$ over positive definite functions represented by polynomials of degree at most $k$ in the entries of $U$ and $\overline{U}$, proving $B(d) = \lim_{k \to \infty} B_{\le k}(d)$ (`Theorem 1.8`), $B_{\le 2}(d) = d + 1$ for all $d \ge 1$, and $B_{\le 3}(d) = d + 1$ for all $d \ge 2$ (`Theorem 1.10`), using dual positive-definite measure witnesses on $U(d)$.
- Section 5 of `arXiv:2202.13259v1` formulates explicit finite-dimensional linear-algebraic conjectures that would imply $B_{\le k}(d) = d + 1$ for higher polynomial degrees $k \ge 4$.
- Recent 2026 breakthroughs attacking $N(6) < 7$ (such as mixed-moment SDP certificates across multiple test-function families using projective 2-design completeness identities in `arXiv:2611.19809v1`, as well as degree-four vector-coordinate SoS lower bounds in `arXiv:2606.13903v1`) exploit multi-basis joint-moment or vector-variable constraints rather than the single-unitary KMW relaxation $B(d)$, leaving Conjecture 1.11 open.

In the primary source ([arXiv:2202.13259](https://arxiv.org/abs/2202.13259)), the authors state verbatim: "A long-standing open problem asks if there can exist 7 mutually unbiased bases (MUBs) in $\mathbb{C}^6$, or, more generally, $d + 1$ MUBs in $\mathbb{C}^d$ for any $d$ that is not a prime power."

## Sources

- Afonso S. Bandeira, Nikolaus Doppelbauer, and Dmitriy Kunisky (2022), *Dual bounds for the positive definite functions approach to mutually unbiased bases*, Sampling Theory, Signal Processing, and Data Analysis 20, 18 ([arXiv:2202.13259v1](https://arxiv.org/abs/2202.13259)), Section 1.2, Conjecture 1.11.
- Shreyhaan Sarkar (2026), *Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound* ([arXiv:2606.13903v1](https://arxiv.org/abs/2606.13903)).
- Jinze Yang, Yile Liu, Yangyang Li, and Xiu-Hao Deng (2026), *No complete set of mutually unbiased bases in $\mathbb{C}^6$ without Fourier vanishing* ([arXiv:2611.19809v1](https://arxiv.org/abs/2611.19809)).
