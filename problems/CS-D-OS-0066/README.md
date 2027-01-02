# Tight Competitive Ratios for Non-Clairvoyant Rigid-Job Scheduling with Long-Term Service Constraints at Arbitrary Job Lengths

## Question

**Original Open Question (Path B)**:
In the 5-processor (or Corollary 2 equivalent $(u, v, m)$) non-clairvoyant rigid-job scheduling model of `arXiv:2612.36838v1` with admissible narrow/wide arrivals and long-term wide-job service constraint $\varepsilon$:
1. For every integer $P \ge 4$ and $0 \le \varepsilon < 1/2$, determine whether the optimal deterministic competitive ratio equals
$$\beta_{P}^{*}(\varepsilon) = \max\left\{\frac{3}{2},\; \frac{2P + 1 + \varepsilon}{(P + 1)(1 + \varepsilon)}\right\}$$
(and whether there exists a uniform analytic potential pair $(F_{P}, G_{P})$ certifying the credit-reservation policy $C_{P}(c)$ at $c = \max\{2(P+1)/(P-1), (1-\varepsilon)/\varepsilon\}$ for all $P \ge 2$), or whether there exists an integer $P \ge 4$ and $\varepsilon \in (0, 1/2)$ for which $\beta_{P}^{*}(\varepsilon)$ strictly exceeds this lower bound.
2. Determine the exact optimal deterministic competitive ratio $\beta_{P}^{*}(\varepsilon)$ at the excluded boundary $\varepsilon = 1/2$ and across $\varepsilon \in [1/2, 1)$, and determine whether randomized non-clairvoyant schedulers can achieve a competitive ratio strictly below the deterministic floor $3/2$ when $\varepsilon > \tau_{P} = (P-1)/(3P+1)$.

## Known

**Primary Source Anchor**: Aleksandr E. Lyakh (Novosibirsk State University, Russia), *Tight Competitive Ratios for Non-Clairvoyant Online Scheduling with Long-Term Service Constraints*, `arXiv:2612.36838v1 [cs.DS]`, December 22, 2026 (`https://arxiv.org/html/2612.36838v1`).

**Technical Context and Formal Statement**:
Consider slotted non-preemptive online scheduling of rigid parallel jobs on $m = 5$ identical processors (equivalently, by **Corollary 2** of `arXiv:2612.36838v1`, any processor capacity $m$ with narrow width $u$ and wide width $v$ satisfying $u + v \le m < \min\{3u, 2v\}$). Each arriving job $j$ belongs to either:
- **Narrow class $A$**: processor demand $h_{j} = 2$ and hidden duration $p_{j} \in \{1, P\}$ for a fixed integer $P \ge 2$, where $p_{j}$ is revealed to the online scheduler only after executing $j$ for $1$ slot; or
- **Wide class $B$**: processor demand $h_{j} = 3$ and known duration $p_{j} = 1$.

An infinite arrival sequence $I$ is admissible if narrow arrivals $k_{t}$ at slot $t$ obey the token-bucket constraint $x_{0} = 2P$, $P k_{t} \le x_{t}$, $x_{t+1} = \min\{2P, x_{t} - P k_{t} + 1\}$, and successive wide-job releases are spaced by at least $P$ slots. The scheduler minimizes total flow time $J(I) = \sum_{j \in I} (C_{j} - r_{j})$ against a clairvoyant offline optimum $\mathrm{OPT}(I)$ (which is unconstrained), while satisfying the long-term Cesaro late-start service constraint on wide jobs:
$$\lim_{T \to \infty} \frac{[M(T) - \varepsilon N(T)]_{+}}{T} = 0$$
on every infinite admissible input, where $N(T)$ is the number of wide jobs released by slot $T$ and $M(T)$ is the number of those wide jobs not started immediately upon release.

In `arXiv:2612.36838v1`, Lyakh proves (**Theorem 1**) that for $P \in \{2, 3\}$ and every delay allowance $0 \le \varepsilon < 1/2$, the optimal deterministic competitive ratio is
$$\beta_{P}^{*}(\varepsilon) = \max\left\{\frac{3}{2},\; \frac{2P + 1 + \varepsilon}{(P + 1)(1 + \varepsilon)}\right\},$$
attained with zero additive constant by the safe policy $S_{P}$ (for $\varepsilon = 0$) and the credit-reservation policy $C_{P}(c)$ with $c = \max\{2(P+1)/(P-1), (1-\varepsilon)/\varepsilon\}$, with phase transition at $\tau_{P} = (P-1)/(3P+1)$. Crucially, while the matching lower bounds (**Propositions 10 and 11**) hold for every integer $P \ge 2$ and $0 \le \varepsilon < 1/2$, the upper-bound proof (**Lemma 8**, Section 5.3) relies on computer-checked finite-state rational-arithmetic amortized potential certificates whose state space grows sharply with $P$ (37 states and 1,010 cells for $P = 2$; 120 states and 2,335 cells for $P = 3$, with a qualitatively new offline conflict weight $h_{t}$ appearing at $P = 3$ as noted in Section 3.4). Consequently, whether the exact competitive-ratio formula persists for $P \ge 4$ remains completely open, as do the boundary regime $\varepsilon \in [1/2, 1)$ and randomized online schedulers.

## Sources

- [Tight Competitive Ratios for Non-Clairvoyant Online Scheduling with Long-Term Service Constraints (arXiv:2612.36838)](https://arxiv.org/abs/2612.36838)
