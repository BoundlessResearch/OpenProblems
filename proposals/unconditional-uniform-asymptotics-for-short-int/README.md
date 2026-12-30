# Unconditional Uniform Asymptotics for Short-Interval Sums of Least Prime Factors

## Question

Let $p(n)$ denote the least prime factor of an integer $n \ge 2$, and for fixed $C > 0$ let $L_C(x) := C x^{1/2} (\log x)^2$ and
$$\mu_C(x) := \sum_{\substack{x \le n \le x + L_C(x) \\ n\text{ composite}}} \frac{p(n)}{n}.$$
Does the uniform asymptotic $\mu_C(x) = 4C + o(1)$ as $x \to \infty$ hold unconditionally for every fixed $C > 0$? In particular, does this imply an affirmative answer to the Erdős–Graham question (Problem #462) asking whether there exists a constant $C > 0$ with $\mu_C(x) \gg 1$ uniformly for all sufficiently large $x$?

## Known

- Erdős and Graham (1980, p. 92; Erdős Problem #462) noted that $\sum_{n < x,\; n\text{ not prime}} p(n)/n \sim c\,x^{1/2}/(\log x)^2$ for some constant $c > 0$ and asked whether $\mu_C(x) \gg 1$ holds for all large $x$ for a suitable constant $C > 0$ (as noted by Tao in September 2025, excluding primes places the question on the distribution of semiprimes $pq$ with $p, q \approx x^{1/2}\log^{O(1)} x$ in windows of length $O(x^{1/2}\log^2 x)$).
- Xu Zhang (`arXiv:2608.24930v2`, August / October 2026) determines the constant $c = 8$ in the global composite asymptotic (Theorem 1.1), proves that the short-interval sums $\mu_C(x)$ have average $4C + O_C(1/\log X)$ (Theorem 1.3) and second moment $\frac{1}{X}\sum_{x \le X}(\mu_C(x) - 4C)^2 = O_C(1)$ (Theorem 1.4), and shows conditionally under a Maier-consistent bounded-fluctuation prime hypothesis at scale $(\log y)^2$ (Hypothesis 1.5) that $\mu_C(x) = 4C + O_C(1)$ holds uniformly (Theorem 1.7; note `v2` removed `v1`'s stronger $O_C(1/\log x)$ error claim after accounting for Maier's theorem in Remark 1.6).
- In November 2026, conditional proofs of the composite Erdős–Graham Problem #462 under the Riemann Hypothesis were reported (including Henriksson's explicit window $C = 384$ and Martins's $4C \pm O(\sqrt{C})$ bound under RH and $4C + o(1)$ under pair correlation), while both Erdős–Graham #462 and Conjecture 1.8 remain open unconditionally.

In the primary source ([arXiv:2608.24930](https://arxiv.org/abs/2608.24930)), the authors state verbatim: "Unconditionally, the uniform statement remains open; proving it would require resolving short-interval prime estimates at scale $(\log y)^2$."

## Sources

- Xu Zhang (2026), *On the sum of least prime factors in short intervals* ([arXiv:2608.24930v2](https://arxiv.org/abs/2608.24930)), Abstract and Section 1, Theorem 1.7 and Conjecture 1.8.
- Paul Erdős and Ronald L. Graham (1980), *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique 28, p. 92; tracked as [Erdős Problem #462](https://www.erdosproblems.com/462).
