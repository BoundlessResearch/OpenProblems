# Expressiveness Hierarchy and Hardware Complexity Lower Bounds for Bounded-Class Two-Level Programmable Packet Schedulers

## Question

Let $\mathcal{F} = \{1, \dots, N\}$ be a set of active packet flows arriving at a single bottleneck egress link of capacity $1$ packet per time slot. A dynamic packet-scheduling policy $\Pi$ maps the current buffered packet multiset $Q_t$ and per-flow state vector $s_t \in \mathcal{S}^N$ (e.g., remaining flow size, slack, or virtual finish time) to the next transmitted packet $p_t \in Q_t$.

A *bounded-$C$ UIFO scheduler* maintains $C \ge 1$ FIFO class queues $Q_t^{(1)}, \dots, Q_t^{(C)}$ together with a dynamic class-rank vector $r_t \in \mathbb{R}^C$ and an online mapping $\phi_t: \mathcal{F} \to \{1, \dots, C\}$ such that:
1. Every packet of flow $f$ arriving at time $t$ is enqueued at the tail of $Q_t^{(\phi_t(f))}$ (no mid-queue insertion inside a class).
2. At each time slot $t$, the scheduler may update at most $u \ge 1$ entries of the class-rank vector $r_t$ and dequeues the head-of-line packet of $\arg\min_{c : Q_t^{(c)} \ne \emptyset} r_t(c)$.

For any target dynamic-ordering policy $\Pi$ (such as pFabric/SRPT, Earliest Deadline First, or Weighted Fair Queueing) and metric $M(\Pi; \sigma)$ (such as mean flow completion time, $99$-th percentile tail latency, or worst-case rank inversion count $\text{Inv}(\sigma)$), say that bounded-$C$ UIFO is *$\beta$-competitive* for $\Pi$ if there exists an online class-assignment and rank-update algorithm achieving $M(\text{UIFO}_C; \sigma) \le \beta \cdot M(\Pi; \sigma)$ for all arrival sequences $\sigma$.

**Open Problem (NW1721):**
1. **Exact Class-Count Thresholds**: For $N$ active flows with flow sizes in $[1, R]$, determine the tight minimum number of UIFO classes $C^{\star}(N, R, \epsilon)$ and per-slot rank-update budget $u$ required to achieve $(1 + \epsilon)$-competitive mean flow completion time against ideal SRPT (pFabric) under adversarial packet arrivals, and determine whether $C = \Theta(\log_{1+\epsilon} R)$ is both necessary and sufficient.
2. **Formal Expressiveness Separation**: Characterize the exact subclass of dynamic-reordering policies realizable with zero rank inversions by bounded-$C$ UIFO ($C = o(N)$) versus PIFO and PIEO of equal priority-queue capacity, and prove a tight lower bound on the comparator/priority-queue circuit depth and SRAM overhead required to emulate arbitrary flow-level rank updates at line rate.

## Known

Programmable line-rate switch schedulers such as Push-In-First-Out (PIFO) and Push-In-Extract-Out (PIEO) assign each arriving packet a static rank at enqueue time, which prevents dynamically reordering already-buffered packets when flow state changes (as required by shortest-remaining-processing-time policies such as pFabric). Wang et al. (2026) introduce Update-In-First-Out (UIFO), a two-level hardware scheduling abstraction over classes and packets: packets within a class are served in FIFO order, while class-level scheduling ranks can be dynamically updated at line rate ($100$ Gbps in FPGA and $28$ nm ASIC prototypes) using bitmap-tree priority queues.

While UIFO strictly generalizes both PIFO and PIEO when the number of logical classes $C$ is unrestricted, practical switch ASICs can sustain only a bounded number of hardware classes $C \ll N$ (where $N$ is the number of concurrent active flows) due to LUT/FF and priority-queue critical-path scaling. No formal expressiveness hierarchy or hardware complexity lower bound characterizes what dynamic-ordering scheduling policies remain exactly or approximately realizable under bounded class count $C$.

## Sources

- [Programmable Packet Scheduling with Dynamic Reordering at Line Rate (arXiv:2604.11453)](https://arxiv.org/abs/2604.11453)
