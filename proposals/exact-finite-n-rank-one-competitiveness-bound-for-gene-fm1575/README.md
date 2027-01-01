# Exact Finite-n Rank-One Competitiveness Bound for General Matroid Secretary Problems

## Question

Let $\mathcal{M}$ be an arbitrary (not necessarily linear/representable) matroid on $n \ge 2$ elements containing at least one nonloop, known to the algorithm in advance, and let $\rho(\mathcal{M})$ denote its optimal probability-competitive ratio among ordinal secretary algorithms.
1. **Exact Finite-$n$ Dominance**: Prove or disprove that $\rho(\mathcal{M}) \le \rho(U_{1,n})$ for every matroid $\mathcal{M}$ on $n \ge 2$ elements with a nonloop -- equivalently, that there always exists an ordinal algorithm selecting every element of $\operatorname{Greedy}(V)$ with probability at least $\max_{1 \le s < n} c_{n}(s)$.
2. **Nonrepresentable Witness or Invariant**: If the inequality holds in general, construct a purely matroid-theoretic (representation-free) invariant replacing the finite-field subspace-load argument of Theorem 7.2; if it fails, exhibit a finite nonrepresentable matroid $\mathcal{M}$ (for example, on $n \ge 8$ elements) with $\rho(\mathcal{M}) > \rho(U_{1,n})$.

## Known

In `arXiv:2611.08869v1`, Abdi et al. resolve the strong matroid secretary conjecture in the known-matroid model (Theorems 1.1 and 6.1): for any matroid $\mathcal{M}$ on $n$ elements with weights arriving in uniformly random order, there is an ordinal algorithm that selects every element of $\operatorname{Greedy}(V)$ with probability at least $1/e$ (using continuous-time survivor distributions $\mathcal{D}_{O,t}$ and forward/reverse simulation in expected polynomial arithmetic and independence queries). They also prove an optimal 2-competitive single-sample matroid prophet inequality in $O(n^{2})$ independence queries (Theorems 1.2 and 3.1).

Beyond the asymptotic $e$-competitive bound, Section 4 characterizes all accepted-set distributions achievable by ordinal secretary algorithms on a fixed known matroid $\mathcal{M}$ via a finite polytope $\mathcal{P}(\mathcal{M})$ (Theorem 4.1), yielding exact linear programs for the infimum probability-competitive ratio $\rho(\mathcal{M})$ (Corollary 4.2) and the ordinal expected-value competitive ratio $\rho_{\mathrm{ord}}(\mathcal{M})$ (Corollary 4.3). For the rank-one uniform matroid $U_{1,n}$ on $n \ge 2$ elements, the classical cutoff threshold $1 \le s < n$ achieves selection probability
$$c_{n}(s) = \frac{s}{n} \sum_{i=s}^{n-1} \frac{1}{i}, \qquad \frac{1}{\rho(U_{1,n})} = \max_{1 \le s < n} c_{n}(s) > \frac{1}{e}.$$
Theorem 7.2 proves that for every linear (representable) matroid $\mathcal{M}$ on $n \ge 2$ elements with a nonloop, known in advance, the exact finite-$n$ bound $\rho(\mathcal{M}) \le \rho(U_{1,n}) < e$ holds, via a finite subspace-load invariant over a finite-field representation guaranteed by Rado's theorem. In Appendix C.1, numerical LP computations further verify $\rho_{\mathrm{ord}}(\mathcal{M}) \le \rho_{\mathrm{ord}}(U_{1,n})$ for all positive-rank matroids on $n \le 7$ elements and 1,655 of 1,723 positive-rank matroids on $n = 8$ elements (including 43 of 44 nonrepresentable matroids on $n = 8$). Whether the exact finite-$n$ rank-one dominance $\rho(\mathcal{M}) \le \rho(U_{1,n})$ holds for every non-linear matroid $\mathcal{M}$ remains open.

Primary source open-problem quote: > "Does every matroid M on n >= 2 elements with a nonloop, known in advance, satisfy rho(M) <= rho(U_{1,n})?"

## Sources

- [As Easy as Rank One: Optimal Algorithms for Matroid Secretary and Single-Sample Matroid Prophet (arXiv:2611.08869)](https://arxiv.org/abs/2611.08869)
