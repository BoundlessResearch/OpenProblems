# Tight Asymptotic Ratio Between Adversarial Half-Duplex and Classical Communication Complexities

## Question

Over non-constant total Boolean functions $f : X \times Y \to \{0, 1\}$, what are the exact values of
$$\liminf_{D(f) \to \infty} \frac{D_a^{\mathrm{hd}}(f)}{D(f)} \qquad \text{and} \qquad \liminf_{N^1(f) \to \infty} \frac{D_a^{\mathrm{hd}}(f)}{N^1(f)},$$
where $D_a^{\mathrm{hd}}(f)$ is the deterministic half-duplex communication complexity with a malicious adversary, $D(f)$ is Yao's classical deterministic communication complexity, and $N^1(f) = \lceil \log_2 C^1(f) \rceil$ is the $1$-nondeterministic communication complexity? In particular, is either lower bound $\frac{1}{2}$ (for $D_a^{\mathrm{hd}}/D$) or $\frac{1}{\log_2 3}$ (for $D_a^{\mathrm{hd}}/N^1$) tight?

## Known

- Hoover, Impagliazzo, Mihajlin, and Smal (ISAAC 2018) proved $\frac{1}{2} D(f) \le D_a^{\mathrm{hd}}(f) \le D(f)$ for all functions $f$.
- Vereshchagin and Dektiarev (`arXiv:2405.16881`, 2024/2025) gave the first total separation ($D_a^{\mathrm{hd}} = 5 < 6 = D$) on a $13$-valued function, and Kuptsov (`arXiv:2612.08850v1`, December 2026) obtained the first linear separation for total Boolean predicates with asymptotic ratio at most $4/\log_2 17 \approx 0.9786$.
- Dektiarev (`arXiv:2612.14026v1`, December 2026, Theorem 1) strengthens the upper bound to $2/\log_2 5 < 0.8614$ for both $D_a^{\mathrm{hd}}(g_n)/D(g_n)$ and $D_a^{\mathrm{hd}}(g_n)/N^1(g_n)$, while proving the lower bound $C^1(f) \le 3^{D_a^{\mathrm{hd}}(f)}$ (so $\liminf D_a^{\mathrm{hd}}(f)/N^1(f) \ge 1/\log_2 3 > 0.6309$).
- Furthermore, Theorem 2 of `arXiv:2612.14026v1` proves that every fooling set $F$ of $f$ has size $|F| \le (29/12)^{D_a^{\mathrm{hd}}(f)}$, showing that fooling-set methods alone cannot push either $\liminf$ below $1/\log_2(29/12) > 0.7855$.

In the primary source ([arXiv:2612.14026](https://arxiv.org/abs/2612.14026)), the authors state verbatim: "Encoding inputs in binary yields $h_m : \{0, 1\}^m \times \{0, 1\}^m \to \{0, 1\}$ ($m \ge 3$) with $D(h_m) \ge m - 2$ and $D^{\mathrm{hd}}_a(h_m) \le (2/\log_2 5)m + 2$, answering Open Problem 3 of Hoover et al."

## Sources

- Mikhail Dektiarev (2026), *Fooling Sets in Half-Duplex Communication with an Adversary: A Linear Separation and an Upper Bound* ([arXiv:2612.14026v1](https://arxiv.org/abs/2612.14026)), Section 5, Open Question 1.
- Timur Kuptsov (2026), *A Linear Separation Between Classical and Adversarial Half-Duplex Communication Complexity for Total Boolean Predicates* ([arXiv:2612.08850v1](https://arxiv.org/abs/2612.08850)).
