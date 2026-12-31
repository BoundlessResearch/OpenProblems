# Delay-Optimal Load-Balancing Policies for Heterogeneous Multi-Server Queueing Systems

## Question

Consider a continuous-time parallel-queue load-balancing system consisting of $N \ge 2$ heterogeneous servers with distinct exponential service rates $\mu_1, \dots, \mu_N > 0$, each maintaining its own dedicated infinite-capacity FIFO queue. Jobs arrive according to a Poisson process of rate $\lambda < \sum_{i=1}^N \mu_i$ and must be immediately and irrevocably dispatched upon arrival to one of the $N$ queues based on the current queue-length vector $(Q_1(t), \dots, Q_N(t))$ and server speeds $(\mu_1, \dots, \mu_N)$ (with no central buffer and no jockeying between queues).

Can one explicitly characterize a delay-optimal (mean response-time minimizing) state-dependent load-balancing policy for general finite heterogeneous parallel-queue systems with $N \ge 2$ servers?

## Known

From the source abstract (arXiv:2203.01721):

> "The Join-the-Shortest-Queue (JSQ) load-balancing scheme is known to minimise the average delay of jobs in homogeneous systems consisting of identical servers."


- In homogeneous systems ($\mu_1 = \dots = \mu_N$), Join-the-Shortest-Queue (JSQ) is strictly delay-optimal for every finite $N$ (Winston, 1977; Weber, 1978).
- In heterogeneous systems, speed-unaware schemes such as JSQ and $\mathrm{SQ}(d)$ can perform poorly and even fail to be throughput-optimal.
- For $N = 2$ heterogeneous exponential parallel servers, Hajek (1984) proved via dynamic programming that an optimal dispatching policy is governed by a monotone switching curve, though no closed-form expression for the switching curve is known; for $N \ge 3$, even the structural form of the exact delay-optimal policy remains open.
- Asymptotic optimality has been established in several scaling regimes: Bhambay and Mukhopadhyay (2022) prove that Speed-Aware JSQ (SA-JSQ) achieves delay optimality in the fluid limit ($N \to \infty$), later extended to the Halfin-Whitt regime (2023), and subsequent work (2025) establishes heavy-traffic delay optimality conditions for heterogeneous load-balancing policies. Exact finite-$N$ delay-optimal dispatching remains open.
- This problem is distinct from the slow-server problem (a single shared central queue feeding heterogeneous exponential servers).

## Sources

- Sanidhay Bhambay and Arpan Mukhopadhyay, *Asymptotic Optimality of Speed-Aware JSQ for Heterogeneous Systems*, arXiv:2203.01721v3 (2022), Abstract and Section 1: "Finding a delay optimal scheme remains an open problem for heterogeneous systems." [https://arxiv.org/abs/2203.01721](https://arxiv.org/abs/2203.01721)
