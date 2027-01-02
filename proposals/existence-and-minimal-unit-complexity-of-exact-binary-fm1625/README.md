# Existence and Minimal Unit Complexity of Exact Binary Feedforward Twins for Noisy Recurrent Systems with Non-Power-of-Two Skeleton Cycles

## Question

1. Consider the **noisy ring of three copying units** on $\{0, 1\}^{3}$ where $u'_{i} = u_{i-1 \bmod 3} \oplus \xi_{i}$ with independent Bernoulli($\varepsilon$) flips $\xi_{i}$ on every unit ($0 < \varepsilon < 1/2$, skeleton order $3$, $\varepsilon_{\mathrm{tot}} = 1 - (1 - \varepsilon)^{3}$). Does this system possess an exact binary feedforward twin at **any** noise level $\varepsilon \in (0, 1/2)$ (in particular at $\varepsilon = 0.1$, where $\varphi_{\mathrm{s}} = 0.456$ ibits)?
2. More generally, for the 2-unit noisy 3-cycle $f_{3}$ (outside $\varepsilon \ge 1/7$), for the rotation of $\mathbb{Z}_{5}$ (or $\mathbb{Z}_{p}$ for odd prime $p \ge 5$), and for arbitrary noisy reversible binary systems whose skeleton has a cycle of length not a power of $2$, characterize when an exact binary feedforward twin exists at every noise level $\varepsilon \in (0, 1/2)$ and determine whether the minimal memory-bit complexity $m(\varepsilon)$ is universally $\log_{2}(1/\varepsilon) + O(1)$ (matching Theorem 10 up to an additive constant).

## Known

Let $P$ be a discrete-time stochastic system of $n$ binary units with state space $\Omega_{P} = \{0, 1\}^{n}$ and transition kernel $T_{P}(s' \mid s) = \prod_{i=1}^{n} T_{P, i}(s'_{i} \mid s)$ (units draw their next states conditionally independently given $s$). A system $P$ is **feedforward** (cascade / loop-free with self-loops allowed) if its units can be ordered $U_{1}, \dots, U_{m}$ so that each $U_{i}$'s next-state distribution depends only on $(U_{1}, \dots, U_{i})$. A **binary feedforward twin** of $P$ is a binary feedforward system $Q$ on $\{0, 1\}^{m}$ equipped with a surjective **lumping** map $h : \{0, 1\}^{m} \to \Omega_{P}$ satisfying
$$\sum_{v' : h(v') = w} T_{Q}(v' \mid v) = T_{P}(w \mid h(v)) \qquad \text{for all } v \in \{0, 1\}^{m},\ w \in \Omega_{P}.$$
By **Proposition S1** and **Proposition 6** (pre-sampling), a Markov chain $M$ in which every state can be entered has a binary feedforward twin if and only if, for some $m$, a Markov chain on $\{0, 1\}^{m}$ with lumpable prefixes (equivalently, a fixed-probability mixture of binary triangular maps) lumps onto $M$.

Suppose $P$ has a reversible deterministic skeleton $f : \{0, 1\}^{n} \to \{0, 1\}^{n}$ with independent bit-flip noise $\varepsilon_{i} \in (0, 1/2)$ on unit $i$ (and total skeleton-deviation probability $\varepsilon = 1 - \prod_{i}(1 - \varepsilon_{i})$):
- **Theorem 5**: If every unit is noisy, $P$ has no binary feedforward twin with $m = n$ units.
- **Theorem 7**: If $f$ and the noisy-unit flips generate a group of order a power of $2$ (for example, any noisy linear network whose skeleton has power-of-2 order, such as the 4-unit copying ring), then $P$ has an exact binary feedforward twin with $n + k$ units (and no IIT 4.0 complex) at every noise level.
- **Theorem 8, Theorem 10, Corollary 11**: If $f$ has a cycle whose length is not a power of $2$, then no binary feedforward twin exists at $\varepsilon = 0$, and for $\varepsilon > 0$ every binary feedforward twin requires at least $m \ge \log_{2}(1/\varepsilon) + 1$ units (and at least $\log_{2}(1/\varepsilon) + 1$ memory bits).
- **Special Upper Bounds (Proposition S4, Theorem S5)**: For the rotation of $\mathbb{Z}_{3}$ with stay probability $\varepsilon$, $m(\varepsilon)$ memory bits satisfy $\log_{2}(1/\varepsilon) + 1 \le m(\varepsilon) \le \log_{2}(1/\varepsilon) + 3$ (with $2m$ total units); for the 2-unit noisy 3-cycle $f_{3}$ with noise on the second unit, exact rational certificates give twins for $\varepsilon \in [1/7, 1/2)$ using $m = 5$ memory bits.

Primary source open-problem quote: > "Whether the ring of three has a twin at any noise level is open."

## Sources

- [When does an integrated system have a feedforward twin? Noise, size and the location of integration in integrated information theory (arXiv:2612.26452)](https://arxiv.org/abs/2612.26452)
