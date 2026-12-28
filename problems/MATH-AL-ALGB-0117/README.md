# Asymptotically Optimal Compactly Supported Betti Number Bounds for General Affine Varieties

## Question

For an algebraic variety $V$ over an algebraically closed field $k$ and a prime $\ell \neq \operatorname{char}(k)$, let
$$B_c(V, \ell) := \sum_{i} \dim_{\overline{\mathbb{Q}}_\ell} H_c^i(V; \overline{\mathbb{Q}}_\ell)$$
be the sum of its compactly supported $\ell$-adic Betti numbers. For positive integers $n, r, d$, define
$$B_c(n, r; d) := \sup_{\ell \neq \operatorname{char}(k)} \left\{ B_c(V, \ell) : V = \operatorname{Spec} k[x_1, \dots, x_n]/(f_1, \dots, f_r),\; \deg f_i \le d \right\},$$
where $k$ ranges over all algebraically closed fields and $\ell$ ranges over all primes different from $\operatorname{char}(k)$.

While $B_c(n, r; d) \asymp_{n, r} d^n$ is known, does there exist a constant $b_{n, r} > 0$ such that the asymptotic formula
$$B_c(n, r; d) = b_{n, r} d^n + o_{n, r}(d^n) \quad (d \to \infty)$$
holds in general, and what is the optimal leading constant $b_{n, r}$? Specifically (Wan–Zhang, Section 1.2, Question 1.2.1), is it true that for $r \le (n+1)/2$,
$$B_c(n, r; d) = \binom{n-1}{r-1} d^n + o_{n, r}(d^n),$$
and more generally for arbitrary $r \ge 1$ (since $B_c(n, r; d)$ is non-decreasing in $r$ and stabilizes by Kronecker's theorem at $r = n+1$), does
$$B_c(n, r; d) = \binom{n-1}{\min\{r-1, \lfloor (n-1)/2 \rfloor\}} d^n + o_{n, r}(d^n)$$
hold?

## Known

- **Primary source (`arXiv:2501.12623v1`, *Advances in Mathematics* 490 (2026), 110852)**: Improving Katz's classical bound $B_c(n,r;d) \le 2^r \cdot 6 (rd+3)^{n+1}$, Wan and Zhang prove in Theorem 1.1.2 that for all positive integers $n, r, d$,
  $$(d - 1)^n \le B_c(n, r; d) \le 3^r \binom{n + r - 1}{r - 1} (2d + 1)^n,$$
  thereby completely determining the sharp asymptotic growth order $B_c(n, r; d) \asymp_{n, r} d^n$ (Corollary 1.1.3), together with an $r$-independent bound $B_c(V, \ell) \le 3^{n+1} \binom{2n}{n} (2d+1)^n$ (Corollary 1.1.4). In the **complete intersection** case ($r \le n$, $\dim V = n - r$), Theorem 1.2.2 proves the asymptotically optimal bound
  $$\binom{n-1}{r-1}(d-1)^n \le B_c^{\mathrm{ci}}(n, r; d) \le \binom{n-1}{r-1}(d+1)^n = \binom{n-1}{r-1} d^n + O_{n,r}(d^{n-1}).$$
- **Verbatim open problem statement**: In the Abstract (immediately following *"In the complete intersection case, our total Betti number bound is asymptotically optimal as a function in $d$."*), Wan and Zhang write: *"In general, it remains an open problem to find an asymptotically optimal bound as a function in $d$."* Section 1.2 ("Compactly supported Betti numbers of affine complete intersections") explicitly notes that the leading factor $3^r \binom{n+r-1}{r-1} 2^n$ of Theorem 1.1.2 is not optimal and poses Question 1.2.1 above for the exact asymptotic formula $B_c(n, r; d) = b_{n, r} d^n + o_{n, r}(d^n)$.
- **2025–2026 follow-up status**:
  - In `arXiv:2411.02970v1` (*Finite Fields Appl.* 2025), Zhang bounded the closed-support Betti sum $B(V, \ell) \le 2(N+1)^{2N+1}(d+1)^N$, answering a question of Katz (2001).
  - In `arXiv:2601.20179v1` (Jan 2026), Pan, Zhang, and Zhang established asymptotic upper bounds $3\deg(X) d^n + C d^{n-1}$ (for arbitrary singular projective varieties $X \subset \mathbb{P}^N$) and asymptotically sharp bounds $\deg(X) d^n + C d^{n-1}$ (when $X$ is a local complete intersection) for a single degree-$d$ projective hypersurface $Y \subset X$, leaving the general multi-equation non-complete-intersection affine bound $B_c(n, r; d)$ open.
  - Subsequent 2026 arithmetic-geometry works (`arXiv:2608.28465v2`, Sep 2026) apply `[WZ26]` (*Adv. Math.* 490:110852) and Katz's bounds without sharpening $b_{n, r}$ for general affine $B_c(n, r; d)$. As of December 2026, determining $b_{n, r}$ and resolving Question 1.2.1 remains open.
- **Formalization note (`prose-only`)**: Staged as prose-only because Mathlib `v4.36.0` lacks compactly supported $\ell$-adic étale cohomology $H_c^i(V; \overline{\mathbb{Q}}_\ell)$ for general affine varieties over arbitrary algebraically closed fields.

## Sources

- [Betti number bounds for varieties and exponential sums](https://arxiv.org/abs/2501.12623) — Daqing Wan and Dingxin Zhang (*Advances in Mathematics* 490 (2026), 110852; `arXiv:2501.12623v1`)
- [Asymptotic Betti bounds for hypersurfaces in a singular variety](https://arxiv.org/abs/2601.20179) — Xuanyu Pan, Dingxin Zhang, and Xiping Zhang (`arXiv:2601.20179v1`, Jan 2026)
- [On sums of Betti numbers of affine varieties](https://arxiv.org/abs/2411.02970) — Dingxin Zhang (*Finite Fields and Their Applications* 2025; `arXiv:2411.02970v1`)
- [Betti bounds for spaces of curves on varieties and Manin's conjecture for quartic del Pezzo surfaces](https://arxiv.org/abs/2608.28465) — Enhao Feng and Matthew Hase-Liu (`arXiv:2608.28465v2`, Sep 2026)
