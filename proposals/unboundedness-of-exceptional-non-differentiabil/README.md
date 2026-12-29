# Unboundedness of Exceptional Non-Differentiability Points for the t-Metric Mahler Measure

## Question

For each non-zero algebraic number $\alpha \in \overline{\mathbb{Q}}^\times$, let $m(\alpha) = \log |a| + \sum_{i=1}^d \log \max\{1, |\alpha_i|\}$ denote the (logarithmic) Mahler measure of its minimal polynomial $F(z) = a \prod_{i=1}^d (z - \alpha_i) \in \mathbb{Z}[z]$. Let $\mathcal{P}(\alpha)$ denote the set of all finite non-empty product representations $\bar{\alpha} = (\alpha_1, \dots, \alpha_N) \in (\overline{\mathbb{Q}}^\times)^N$ satisfying $\alpha = \prod_{n=1}^N \alpha_n$, with associated measure function $f_{\bar{\alpha}}(t) = \bigl(\sum_{n=1}^N m(\alpha_n)^t\bigr)^{1/t}$ for $t > 0$. The $t$-metric Mahler measure of $\alpha$ is
$$m_t(\alpha) := \inf\left\{ f_{\bar{\alpha}}(t) : \bar{\alpha} \in \mathcal{P}(\alpha) \right\}.$$

A point $t > 0$ is called **standard** for $\alpha$ if there exist a representation $\bar{\alpha} \in \mathcal{P}(\alpha)$ and an open neighborhood $U \ni t$ such that $m_s(\alpha) = f_{\bar{\alpha}}(s)$ holds for all $s \in U$ (equivalently, $s \mapsto m_s(\alpha)$ is infinitely differentiable at $t$), and **exceptional** for $\alpha$ otherwise.

Does there exist a sequence of elements $\alpha_n \in \overline{\mathbb{Q}}^\times$ such that the number of exceptional points for $\alpha_n$ tends to $\infty$ as $n \to \infty$ (equivalently, for every $N \in \mathbb{N}$, does there exist a non-zero algebraic number — or even a rational number — with at least $N$ exceptional points)?

## Known

- **Primary source (`arXiv:1607.02081v1`, *Periodica Mathematica Hungarica* 75 (2017), no. 2, 221–243)**: Samuels established earlier that every algebraic number has only finitely many exceptional points (Corollary 1.2) and that $m_t(\alpha)$ is attained on a finite $t$-independent subset $\mathcal{X} \subseteq \mathcal{P}(\alpha)$ (Theorem 1.1). In the Abstract, Samuels states: *"It remains open to determine whether there is a sequence of elements $\alpha_n\in \bar{\mathbb Q}$ such that the number of exceptional points for $\alpha_n$ tends to $\infty$ as $n\to \infty$."* (Immediately followed by: *"We utilize a connection with the Fibonacci sequence to formulate a conjecture on the $t$-metric Mahler measures."* Section 1 also records Question 1.3 asking whether every integer $k \ge 0$ occurs as the exceptional-point count of some algebraic number.)
- **Fibonacci reduction and initial computational bounds (`1607.02081v1`, §§2–3)**: For compatible primes $(p, q)$ and Fibonacci numbers $(h_i)$, Conjecture 2.2 replaces the full exponential search set $\mathcal{V}_n$ for $\alpha_n = p^{h_n}/q^{h_{n-1}}$ by an explicit small subset $\mathcal{S}_n$, which if true produces rational numbers with $n - 2$ exceptional points for every $n \ge 2$ (Theorem 2.3(ii)). Brute-force Mathematica computations in `1607.02081v1` verified Conjecture 2.2 up to $N \le 13$, yielding rational numbers with at least $11$ exceptional points.
- **2021 polynomial-time test and current status through December 2026 (`arXiv:2111.01002v1`)**: Carpenter and Samuels (2021) bypassed the exponential growth of $\#\mathcal{V}_n$ by constructing a polynomial-time verification condition (Theorem 1.4, inspecting $O(n^3)$ vectors in $\mathcal{F}_n^+$) and proved via MATLAB computations at $n = 39$ that infinitely many rational numbers have at least $37$ exceptional points (Theorem 1.5). Precision limits at $n = 40$ blocked verification of $38$ exceptional points, and neither the general unboundedness conjecture nor Conjecture 2.2 has been resolved in subsequent 2022–2026 literature; the problem remains open as of December 2026.

## Sources

- [Counting Exceptional Points for Rational Numbers Associated to the Fibonacci Sequence](https://arxiv.org/abs/1607.02081) — Charles L. Samuels (*Periodica Mathematica Hungarica* 75 (2017), no. 2, 221–243; `arXiv:1607.02081v1`)
- [A Polynomial Time Test to Detect Numbers with Many Exceptional Points](https://arxiv.org/abs/2111.01002) — Ryan Carpenter and Charles L. Samuels (*Int. J. Number Theory*; `arXiv:2111.01002v1`)
