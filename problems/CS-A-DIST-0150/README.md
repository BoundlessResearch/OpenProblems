# Sharp Round Complexity and Uplink Communication Frontier of Byzantine-Resilient Gradient Coding

## Question

1. **Minimum Interactive Round Complexity**: For general balanced allocations $\mathbf{A} \in \{0, 1\}^{p \times n}$ with $s + 1 \le \rho \le 2s$ ($u = \rho - s \ge 1$) constrained to optimal local computation $c = \lfloor s / u \rfloor$, determine the sharp worst-case minimum number of interactive rounds $T^{*}(n, p, s, \rho)$ needed to reconstruct $\mathbf{g}$ exactly against $s$ Byzantine workers. In particular, settle whether $T^{*}(n, p, s, \rho) = \Theta(s - \bar{c}(u - 1))$ is tight or whether batched discrepancy localization achieves sublinear-in-$s$ (or constant) round complexity without increasing $c$.
2. **Closing the Factor-$n$ Uplink Gap for Non-Divisible Allocations**: Determine the sharp minimum interactive uplink communication overhead $\kappa_{\mathrm{up}}^{*}(n, p, s, \rho, |\mathbb{F}|)$ at optimal local computation $c = \lfloor s / u \rfloor$ for general balanced allocations when $\rho \nmid n$ (such as cyclic repetition). Settle whether the $\Theta(n)$ multiplicative uplink gap between general balanced allocations and fractional repetition ($\rho \mid n$) is information-theoretically unavoidable or can be closed to $O((s - \bar{c}(u - 1)) \log p \log |\mathbb{F}|)$ (or $o(n)$ dependence in $n$).

## Known

**Background Reference**: Adrian Wullner, Christoph Hofmeister, and Luis Massny (Technical University of Munich), *A Unifying Perspective on Byzantine-Resilient Gradient Coding*, arXiv:2612.48108v1 [cs.IT], December 30, 2026 (`https://arxiv.org/html/2612.48108v1`).

**Technical Context and Formal Statement**:
Consider synchronous distributed gradient descent with a trusted main node, $n$ workers, and $p$ data samples whose per-sample gradients $\mathbf{g}_{1}, \dots, \mathbf{g}_{p} \in \mathbb{F}^{d}$ lie in a large finite field $\mathbb{F}$ ($p, d, |\mathbb{F}| \gg n$). The main node seeks exact reconstruction of the full gradient $\mathbf{g} = \sum_{i=1}^{p} \mathbf{g}_{i}$ despite up to $s$ computationally unbounded, colluding Byzantine workers that may return arbitrary adversarial messages.

Sample-to-worker assignment is specified by a binary allocation matrix $\mathbf{A} \in \{0, 1\}^{p \times n}$ with replication factor $\rho = \min_{i \in [p]} |\mathcal{W}(i)|$, where $\mathcal{W}(i) = \{j \in [n] : \mathbf{A}_{i,j} = 1\}$. The allocation is **balanced** if $|\mathcal{W}(i)| = \rho$ for all $i \in [p]$. Focus on the active Byzantine-resilient regime $s + 1 \le \rho \le 2s$ and set $u := \rho - s \ge 1$. An $(n, p, \rho)$-gradient code $\mathbf{G} \in \mathbb{F}^{p \times n}$ obeys (i) support consistency $\mathbf{A}_{i,j} = 0 \implies \mathbf{G}_{i,j} = 0$, (ii) minimum Hamming distance $d(\mathbf{G}) = \rho$, and (iii) $\mathbf{G}\mathbf{v}^{\mathsf{T}} = \mathbf{1}_{p}^{\mathsf{T}}$ for some reconstruction vector $\mathbf{v} \in \mathbb{F}^{n}$. After each worker transmits its initial encoded gradient $\mathbf{z}_{j}^{[p]} \in \mathbb{F}^{d}$, the main node executes a $T$-round interactive verification protocol exchanging $\kappa = \kappa_{\mathrm{up}} + \kappa_{\mathrm{down}}$ additional bits and computing $c$ per-sample gradients locally.

Every $s$-BGC scheme on a balanced allocation (with $n \ll p$) obeys the fundamental local-computation lower bound $c \ge \lfloor s / u \rfloor$. In `arXiv:2612.48108v1` (Table I and Section III-D), Wullner, Hofmeister, and Massny construct a unified $s$-BGC scheme that operates on **any** balanced allocation $\mathbf{A}$ with $s + 1 \le \rho \le 2s + 1$, matches the optimal local computation $c \le \lfloor s / u \rfloor$, terminates in $T \le s - \bar{c}(u - 1)$ interactive rounds (where $\bar{c} := \max\{1, c\}$), and incurs uplink communication overhead
$$\kappa_{\mathrm{up}} \le \bigl(s - \bar{c}(u - 1)\bigr) n \lceil \log_{2} p \rceil \lceil \log_{2} |\mathbb{F}| \rceil \text{ bits}$$
(with downlink $\kappa_{\mathrm{down}} \le T n (\lceil \log_{2} d \rceil + \lceil \log_{2} p \rceil - 1)$ bits). By contrast, in the special divisible case $\rho \mid n$, Fractional Repetition BGC (Hofmeister et al., IEEE TIT 2025) achieves the same optimal local computation $c \le \lfloor s / u \rfloor$ with uplink overhead
$$\kappa_{\mathrm{up}} \le \bigl(s - \bar{c}(u - 1)\bigr) \lceil \log_{2}(p/m) \rceil \bigl(1 + \lceil \log_{2} |\mathbb{F}| \rceil\bigr) \text{ bits} \quad (m = n / \rho),$$
saving a multiplicative factor of $\Theta(n)$ on the uplink.

## Sources

- [A Unifying Perspective on Byzantine-Resilient Gradient Coding (arXiv:2612.48108)](https://arxiv.org/abs/2612.48108)
