# Exact Price of Non-Pipelining and Optimal Buffer Size for Multi-Channel Rateless Age of Information

## Question

1. **Exact Price of Non-Pipelining**: Determine the sharp worst-case multiplicative ratio
   $$\rho_{\mathrm{np}}^{*} := \sup_{k, c \ge 1,\; q \in (0, 1]} \frac{J_{\mathrm{np}}^{*}(k, c, q)}{J^{*}(k, c, q)} \in [1, 2],$$
   and settle whether $\rho_{\mathrm{np}}^{*} < 2$ strictly (bounded away from $2$ by a universal constant) or whether there exists a sequence $(k_{n}, c_{n}, q_{n})$ along which $J_{\mathrm{np}}^{*}(k_{n}, c_{n}, q_{n}) / J^{*}(k_{n}, c_{n}, q_{n}) \to 2$.
2. **Optimal Incomplete-Packet Buffer Size**: For every $k, c \ge 1$, let $B^{*}(k, c)$ be the minimum integer $B \ge 1$ such that the infimum of $J^{\pi}$ over causal policies retaining at most $B$ incomplete packets concurrently equals $J^{*}(k, c, q)$ for all $q \in (0, 1]$. Determine whether $B^{*}(k, c)$ is uniformly bounded (e.g., whether the $4$-threshold two-packet class $\bar{\pi}_{\alpha,\beta,\gamma,\tau}$ of `arXiv:2612.47076v1` achieves $B^{*}(k, c) \le 2$ or a strictly tighter universal approximation ratio than $2$) or whether $B^{*}(k, c)$ grows unboundedly with $\min\{k, c\}$.

## Known

**Background Reference**: Subhankar Banerjee and Sennur Ulukus (University of Maryland), *Information Freshness with Multi-Channel Rateless Codes*, arXiv:2612.47076v1 [cs.IT], December 29, 2026 (`https://arxiv.org/html/2612.47076v1`).

**Technical Context and Formal Statement**:
Consider a time-slotted generate-at-will pervasive sensor status-updating system operating over $c \ge 1$ parallel independent erasure channels, each delivering a transmitted sub-packet in a slot with probability $q \in (0, 1]$ (independently across channels and slots) with instantaneous error-free receiver feedback. Each newly sampled status update is encoded using a repetition-based rateless code into $k \ge 1$ distinct sub-packets; the receiver decodes an update packet as soon as all $k$ distinct sub-packets of that packet have been received, resetting the receiver Age of Information (AoI) $v_{r}^{\pi}(t)$ to the age of the newly decoded packet.

At each slot $t$, a causal scheduling policy $\pi \in \Pi$ decides which currently incomplete packets to retain or discard, whether to generate one or more fresh update packets, and how to assign the $c$ parallel channels across sub-packets of active packets -- permitting continuation of a single packet, restart with a fresh packet, repetition of the same sub-packet across multiple channels, or **multi-packet pipelining** (allocating channels across distinct packets in the same slot). The objective is to minimize the long-run average AoI
$$J^{\pi} = \limsup_{T \to \infty} \frac{1}{T} \sum_{t=1}^{T} \mathbb{E}_{\pi}\!\left[v_{r}^{\pi}(t)\right], \qquad J^{*}(k, c, q) = \inf_{\pi \in \Pi} J^{\pi}.$$

Let $\Pi_{\mathrm{np}} \subset \Pi$ denote the subclass of **non-pipelining** causal policies that allocate all $c$ channels to a single packet in every slot (never splitting channels across multiple distinct packets), with optimal non-pipelining AoI
$$J_{\mathrm{np}}^{*}(k, c, q) = \inf_{\pi \in \Pi_{\mathrm{np}}} J^{\pi}.$$
In `arXiv:2612.47076v1`, Banerjee and Ulukus prove three foundational results:
1. **Universal lower bound (Theorem 1)**: $J^{*}(k, c, q) \ge L_{k,c,q} := \max\{M_{k},\; m + \bar{a} - \bar{a}(\bar{a}+1)/(2a)\}$, where $M_{k}$ is the expected single-packet decoding time under balanced channel allocation, $m = \lceil k/c \rceil$, $a = \max\{1, k/(cq)\}$, and $\bar{a} = \lfloor a \rfloor$.
2. **Exact optimal structure for $k = c = 2$ (Theorem 2)**: A deterministic stationary policy retaining at most one incomplete packet before new sampling is optimal and exhibits monotone switching among Continuation ($C$), Pipelining ($P$), and Restart ($R$).
3. **Universal $2$-approximation without pipelining (Theorem 4)**: Both the completion policy $\bar{\pi}_{\infty} \in \Pi_{\mathrm{np}}$ and the age-cutoff policy $\bar{\pi}_{A} \in \Pi_{\mathrm{np}}$ ($A \ge A_{0}$) satisfy $J^{\bar{\pi}_{\infty}} \le 2 M_{k} - 1/p_{0} < 2 J^{*}(k, c, q)$ where $p_{0} = 1 - (1 - q)^{c}$, establishing $1 \le J_{\mathrm{np}}^{*}(k, c, q) / J^{*}(k, c, q) < 2$ uniformly over all $k, c \ge 1$ and $q \in (0, 1]$.

However, for general $(k, c, q)$ -- especially $k, c \ge 3$ -- both the tight multiplicative value of multi-packet pipelining and the minimum receiver buffer size needed for exact optimality remain open.

## Sources

- [Information Freshness with Multi-Channel Rateless Codes (arXiv:2612.47076)](https://arxiv.org/abs/2612.47076)
