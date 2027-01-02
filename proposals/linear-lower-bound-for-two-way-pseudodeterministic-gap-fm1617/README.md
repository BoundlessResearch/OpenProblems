# Linear Lower Bound for Two-Way Pseudodeterministic Gap Hamming Distance and Multi-Pass Frequency Moment Streaming

## Question

1. For fixed $0 < \gamma < 1/2$ and $0 < \delta < 1/4$, determine whether the interactive two-way $\delta$-pseudodeterministic communication complexity of $\mathrm{GapHam}_{n, \gamma}$ satisfies
$$\mathrm{PD}_{\delta}(\mathrm{GapHam}_{n, \gamma}) = \Omega_{\gamma, \delta}(n),$$
or whether there exists an interactive two-way $\delta$-pseudodeterministic protocol using $o(n)$ bits of communication (between $\Omega(n^{2/3})$ and $o(n)$).
2. Equivalently for multi-pass insertion-only streams over universe size $N$, determine whether every $t$-pass $\delta$-pseudodeterministic streaming algorithm that $(1 \pm \varepsilon)$-approximates $\mathsf{F}_{p}$ (for fixed $p \in \{0, 2, 3, \dots\}$) requires $\Omega(N/t)$ bits of space, or whether multiple passes allow $o(N/t)$ space.

## Known

A randomized algorithm (or communication protocol) $\mathcal{A}$ is $\delta$-pseudodeterministic for a relation or promise problem if, on every valid input $x$, there exists a single canonical valid output $c_{x}$ such that
$$\Pr[\mathcal{A}(x) = c_{x}] \ge 1 - \delta,$$
where the probability is taken over the internal randomness of $\mathcal{A}$. For $n \ge 1$ and constant gap parameter $0 < \gamma < 1/2$, the linear-gap Hamming distance promise problem $\mathrm{GapHam}_{n, \gamma}$ gives Alice $x \in \{0, 1\}^{n}$ and Bob $y \in \{0, 1\}^{n}$ with the promise that either $\mathrm{dist}(x, y) \ge (1 - \gamma)n$ (output $1$) or $\mathrm{dist}(x, y) \le \gamma n$ (output $0$). Every total completion $f : \{0, 1\}^{n} \times \{0, 1\}^{n} \to \{0, 1\}$ of $\mathrm{GapHam}_{n, \gamma}$ defines a hypothesis class of rows $\mathcal{H}_{f} = \{f(x, \cdot) : x \in \{0, 1\}^{n}\}$.

In `arXiv:2612.17953v1`, Chen, Chakraborty, Pavan, and Vinodchandran prove:
- **Theorem 4.1**: Every total completion $f$ of $\mathrm{GapHam}_{n, \gamma}$ has Littlestone dimension $\mathrm{LDim}(\mathcal{H}_{f}) = \Omega_{\gamma}(n)$.
- **Theorem 5.1**: The one-way $\delta$-pseudodeterministic communication complexity satisfies $\mathrm{PD}^{\to}_{\delta}(\mathrm{GapHam}_{n, \gamma}) = \Omega_{\gamma, \delta}(n)$.
- **Theorems 5.2 and 5.3**: For every fixed $p \in \{0, 2, 3, \dots\}$ and $\varepsilon, \delta \in (0, 1/4]$, any one-pass $\delta$-pseudodeterministic streaming algorithm that $(1 \pm \varepsilon)$-approximates the $p$-th frequency moment $\mathsf{F}_{p}(\mathcal{D}) = \sum_{u \in U} (f_{u}(\mathcal{D}))^{p}$ of an insertion-only stream $\mathcal{D}$ over a universe $U$ of size $N$ requires $\Omega(N)$ bits of space (even when every item appears at most twice).

For interactive two-way communication protocols, Dahiya, Goos, Harms, H. Hatami, P. Hatami, Lovett, and Yuan (2026, `arXiv:2611.32837`) proved an $\Omega_{\gamma}(n^{2/3})$ lower bound on the two-way randomized communication complexity of every total completion of $\mathrm{GapHam}_{n, \gamma}$, which implies an $\Omega_{\gamma, \delta}(n^{2/3})$ two-way pseudodeterministic lower bound for $\mathrm{GapHam}_{n, \gamma}$ and an $\Omega(N^{2/3}/t)$ space lower bound for $t$-pass pseudodeterministic streaming approximation of $\mathsf{F}_{p}$. Whether the true two-way bound is linear $\Omega(n)$ remains unresolved.

Primary source open-problem quote: > "An $\Omega(n)$ two-way pseudodeterministic communication complexity lower bound of $\mathrm{GapHam}$ still remains open."

## Sources

- [Pseudodeterministic Approximation of Frequency Moments Requires Linear Space (arXiv:2612.17953)](https://arxiv.org/abs/2612.17953)
