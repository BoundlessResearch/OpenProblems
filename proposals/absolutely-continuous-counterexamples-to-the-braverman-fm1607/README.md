# Absolutely Continuous Counterexamples to the Braverman-Mallows-Shepp First-Absolute-Moment Characterization of the Gaussian

## Question

Does there exist an absolutely continuous (with respect to Lebesgue measure on $\mathbb{R}$) non-Gaussian real-valued random variable $X$ whose i.i.d. cumulative sums $S_{n} = X_{1} + \dots + X_{n}$ satisfy
$$\mathbb{E}|S_{n}| = \sqrt{\frac{2n}{\pi}} \quad \text{for every integer } n \ge 1?$$
Equivalently, does absolute continuity of the law of $X$ (even without assuming symmetry) force $X \sim N(0, 1)$ whenever $\mathbb{E}|S_{n}| = \sqrt{2n/\pi}$ for all $n \ge 1$?

## Known

Let $X_{1}, X_{2}, \dots$ be i.i.d. real-valued random variables with common distribution $\mu$ and cumulative sums $S_{n} = X_{1} + \dots + X_{n}$ for $n \ge 1$. In 1995, Braverman, Mallows, and Shepp asked whether the infinite system of first-absolute-moment identities
$$\mathbb{E}|S_{n}| = \sqrt{\frac{2n}{\pi}} \quad \text{for all } n \ge 1$$
characterizes the standard Gaussian law $N(0, 1)$ once symmetry of $X$ is dropped. (For symmetric $X$, the characterization was established by Braverman-Mallows-Shepp under additional hypotheses and resolved in general by Il'inskii and Chistyakov in 1998.)

In `arXiv:2612.20988v1` (**Theorem 1** and **Corollaries 1-2**), Lara Benitez resolves the 31-year-old question in the negative by constructing purely atomic asymmetric counterexamples. Specifically, for every sufficiently large integer $j$, there exist a scale parameter $\sigma > 1$ and strictly positive point masses $(p_{x})_{x \in \Lambda}$ supported on $\Lambda = \mathbb{Z}[1/5] = \{m / 5^{r} : m \in \mathbb{Z},\; r \ge 0\}$ such that a random variable $X$ with $\Pr\{X = x/\sigma\} = p_{x}$ is asymmetric (has no center of symmetry), satisfies $\mathbb{E}|S_{n}| = \sqrt{2n/\pi}$ for every $n \ge 1$ even though each $S_{n}$ is mutually singular with $N(0, n)$, and matches all ordinary Gaussian moments through order $4j + 4$ while $\mathbb{E}|X|^{4j+5} = \infty$. Its characteristic function $\varphi(t) = \mathbb{E}[e^{itX}]$ is real in a neighborhood of $0$ with $|\varphi(t)| < 1$ for all $t \ne 0$, yet satisfies $\varphi(2\pi \sigma 5^{g}) \to 1$ as $g \to \infty$, thereby violating Cramer's condition $\limsup_{|t| \to \infty} |\varphi(t)| < 1$.

In **Section 2.1** (immediately after Corollary 2), Lara Benitez highlights a sharp structural obstruction for non-singular laws: if $X$ has an absolutely continuous component of mass $a > 0$, the Riemann-Lebesgue lemma forces $\limsup_{|t| \to \infty} |\varphi(t)| \le 1 - a < 1$, and by Il'inskii-Chistyakov (1998, Theorem 3) any counterexample with such a component must have nonreal values of $\varphi(t)$ arbitrarily close to $t = 0$. Consequently, the purely atomic construction on $\mathbb{Z}[1/5]$ cannot produce an absolutely continuous counterexample, and a companion question notes that it also remains open whether any counterexample can have all moments finite (matching all Gaussian moments would force $X \sim N(0, 1)$ since $\mathbb{E}[\cosh(tX)] = e^{t^{2}/2}$).

Primary source open-problem quote: > "Whether an absolutely continuous counterexample exists remains open."

## Sources

- [First absolute moments of partial sums do not characterize the Gaussian law (arXiv:2612.20988)](https://arxiv.org/abs/2612.20988)
