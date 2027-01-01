# Unconditional Sharp Exponent and Critical Divergence Threshold for Prime-Triple Diophantine Approximation on Power Curves

## Question

Fix a real exponent $\tau > 1$.
1. **Unconditional Sharp Exponent for Prime Triples**: Prove unconditionally (without assuming the Density Hypothesis (DH), the Riemann Hypothesis, or unproved zero-density conjectures for $\zeta(s)$) that for Lebesgue-almost every $x > 0$ and every $\varepsilon > 0$, there exist infinitely many prime triples $(p, q, r) \in \mathbb{P}^{3}$ satisfying
   $$0 < px - q < p^{-1/2 + \varepsilon}, \qquad 0 < px^{\tau} - r < p^{-1/2 + \varepsilon},$$
   closing the unconditional gap from $3/16$ (Harman-Jones) and $3/10$ up to the extremal supremum $1/2$.
2. **Critical Khintchine-Groshev Divergence Threshold**: Let $\psi: \mathbb{N} \to (0, \infty)$ be eventually nonincreasing. Determine whether the critical logarithmic-density divergence condition
   $$\sum_{p \in \mathbb{P}} \frac{\psi(p)^{2}}{(\log p)^{2}} = \infty$$
   (removing the $p^{-\eta}$ power loss in Theorem 1.2 of `arXiv:2612.00696v1`, even for critical functions such as $\psi(p) = p^{-1/2} (\log p)^{1/2}$) is sufficient to guarantee that for Lebesgue-almost every $x > 0$, infinitely many prime triples $(p, q, r) \in \mathbb{P}^{3}$ satisfy $0 < px - q < \psi(p)$ and $0 < px^{\tau} - r < \psi(p)$, or whether an arithmetic obstruction on the power curve $(x, x^{\tau})$ forces a strictly stronger divergence threshold.

## Known

Fix $\tau > 1$ and let $\mathbb{P}$ denote the set of positive primes. Harman and Jones (2002) proved unconditionally that for Lebesgue-almost every $x > 0$ and every $\varepsilon > 0$, infinitely many prime triples $(p, q, r) \in \mathbb{P}^{3}$ satisfy
$$0 < px - q < p^{-3/16 + \varepsilon}, \qquad 0 < px^{\tau} - r < p^{-3/16 + \varepsilon}.$$
In `arXiv:2612.00696v1`, Jiang establishes two major advances toward the sharp Kleinbock-Margulis extremal supremum exponent $1/2$ (forced by the nondegeneracy $(x^{\tau})'' = \tau(\tau - 1)x^{\tau - 2} > 0$ on $(0, \infty)$):
- **Theorem 1.1 (Unconditional, two primes and one positive integer)**: For every $\tau > 1$, almost every $x > 0$, and every $\varepsilon > 0$, there exist infinitely many triples $(p, q, r) \in \mathbb{P}^{2} \times \mathbb{Z}_{>0}$ satisfying
  $$0 < px - q < p^{-1/2 + \varepsilon}, \qquad 0 < px^{\tau} - r < p^{-1/2 + \varepsilon}.$$
- **Theorem 1.2 & Corollary 1.3 (Conditional on the Density Hypothesis (DH), all three coordinates prime)**: Assuming the classical Density Hypothesis $N(\sigma, T) \ll_{\xi} T^{2(1-\sigma)+\xi}$ for $\zeta(s)$ and taking any eventually nonincreasing $\psi: \mathbb{N} \to (0, \infty)$ satisfying the weak Duffin-Schaeffer condition
  $$\sum_{p \in \mathbb{P}} \frac{\psi(p)^{2}}{p^{\eta}} = \infty \qquad \text{for some } 0 < \eta < 1,$$
  for Lebesgue-almost every $x > 0$ there exist infinitely many prime triples $(p, q, r) \in \mathbb{P}^{3}$ satisfying $0 < px - q < \psi(p)$ and $0 < px^{\tau} - r < \psi(p)$. In particular, assuming (DH), the sharp exponent $1/2 - \varepsilon$ holds for $(p, q, r) \in \mathbb{P}^{3}$.

Two fundamental gaps remain open. First, the three-prime proof in Sections 5--6 hinges on the cubic moment bound $\int_{|t| \le C P^{b}} |E_{w}(t; P)|^{3}\,dt = o(P^{3}(\log P)^{-A})$ for prime Mellin sums (Lemma 5.1), which under a general zero-density bound $N(\sigma, U) \ll_{a,\xi} U^{a(1-\sigma)+\xi}$ requires $1 + \theta < b < \min(3/2, 3/a)$; unconditionally, this stalls well short of $\theta = 1/2$ (Jiang notes an unpublished unconditional bound of $3/10 - \varepsilon$). Second, on a dyadic block $P < p \le 2P$, the expected local count of approximating prime triples is $G_{P,3} = P \psi(P)^{2} / (\log P)^{3}$ (Propositions 6.2 and 7.1), so summing over dyadic blocks yields the natural Borel-Cantelli divergence threshold $\sum_{p \in \mathbb{P}} \psi(p)^{2} / (\log p)^{2} = \infty$. Theorem 1.2 loses a full power factor $p^{-\eta}$ above this critical threshold because its proof extracts dyadic blocks where $\psi(p) \ge p^{-\theta}$ with $\theta < 1/2$.

## Sources

- [Metric Diophantine Approximation on Power Curves (arXiv:2612.00696)](https://arxiv.org/abs/2612.00696)
