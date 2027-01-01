# Exact Optimal Average Age of Information and Multi-Unit Battery Scaling for Energy-Harvesting Rateless-Coded Status Update Channels

## Question

Consider a discrete-time status update channel with:
- i.i.d. $\mathrm{Bernoulli}(p)$ unit energy arrivals ($p \in (0, 1]$) into a finite battery of capacity $B \in \mathbb{Z}_{\ge 1}$;
- an independent erasure channel where each transmitted coded sub-packet costs 1 unit of energy and succeeds with probability $q \in (0, 1]$; and
- a rateless code requiring $\ell \ge 2$ successfully received sub-packets of the *same* packet for decoding at the monitor.

At each slot $t$, the state is $s_t = (\Delta_t, d_t, r_t, b_t)$, where $\Delta_t \ge 1$ is the monitor's current AoI, $d_t \ge 0$ is the age of the in-progress packet, $r_t \in \{0, 1, \dots, \ell\}$ is the number of remaining sub-packets needed for decoding, and $b_t \in \{0, 1, \dots, B\}$ is the current battery level. When $b_t \ge 1$, the sampler chooses an action $a_t \in \{\mathrm{idle}, \mathrm{continue}, \mathrm{drop\text{-}and\text{-}resample}\}$. Define the long-run average AoI of a policy $\pi$ as
$$\bar{\Delta}^\pi(\ell, p, q, B) = \limsup_{T \to \infty} \frac{1}{T} \mathbb{E}^\pi\left[\sum_{t=1}^T \Delta_t\right], \qquad \bar{\Delta}^*(\ell, p, q, B) = \inf_\pi \bar{\Delta}^\pi(\ell, p, q, B).$$

**Open Questions:**
1. **Tight Constant-Factor Closing for $B = 1$:** For unit battery capacity $B = 1$, determine the exact optimal average age $\bar{\Delta}^*(\ell, p, q, 1)$ (or tight upper and lower bounds whose ratio converges to $1$ as $\ell \to \infty$ uniformly over $(p, q) \in (0, 1]^2$), and determine whether a simple two-parameter threshold policy is asymptotically optimal or incurs a strictly positive multiplicative gap $\gamma > 1$ in the high-erasure regime $q \ll 1$.
2. **Multi-Unit Battery ($B \ge 2$) Structural Optimality and Scaling:** For finite battery capacity $B \ge 2$, prove or disprove whether an optimal stationary policy retains a monotone multi-threshold structure in $(\Delta_t, d_t, b_t)$ for every fixed $r_t \in \{1, \dots, \ell - 1\}$, and characterize the exact decay rate of the finite-battery penalty $\bar{\Delta}^*(\ell, p, q, B) - \bar{\Delta}^*(\ell, p, q, \infty)$ as a function of $(B, \ell, p, q)$.

## Known

Status-update networks increasingly deploy energy-harvesting samplers transmitting rateless-coded packets over erasure channels to minimize the average Age of Information (AoI) at a monitor. In arXiv:2612.49052, Banerjee and Ulukus study a unit-capacity ($B = 1$) energy-harvesting sampler with i.i.d. Bernoulli($p$) energy arrivals and an erasure channel with sub-packet success probability $q \in (0, 1]$, where the monitor decodes an update packet after receiving $\ell \ge 2$ rateless-coded sub-packets (each transmission costing 1 unit of energy). They formulate the problem as a Markov Decision Process (MDP), prove existence of an optimal stationary policy with threshold structure, derive a universal lower bound
$$L_{\ell, p, q} = \frac{\ell + 0.11}{pq}$$
on the optimal average age $\bar{\Delta}^*(\ell, p, q, B = 1)$, and design a dual-threshold policy (thresholding monitor age and packet age) with a constant-factor approximation guarantee.

Two fundamental theoretical gaps remain open beyond arXiv:2612.49052: (i) closing the constant-factor gap between the lower bound $L_{\ell, p, q}$ and the exact optimal average age $\bar{\Delta}^*(\ell, p, q, 1)$ (especially determining whether the optimal preemption/drop-and-resample policy is strictly better than fixed dual-threshold policies and finding the exact asymptotic constant $c^*(\ell, p, q)$), and (ii) characterizing the exact optimal policy structure and average-age scaling when the battery capacity $B \ge 2$ is finite and arbitrary, where energy accumulation couples with rateless-code progress across multiple sub-packets.

## Sources

- [Information Freshness With Energy Harvesting and Rateless Coding (arXiv:2612.49052)](https://arxiv.org/abs/2612.49052)
