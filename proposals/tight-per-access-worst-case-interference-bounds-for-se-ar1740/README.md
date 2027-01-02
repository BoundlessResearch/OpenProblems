# Tight Per-Access Worst-Case Interference Bounds for Set-Associative Shared Caches with Bounded MSHRs and Multi-Bank Memory

## Question

Consider an $N$-core shared-memory multicore architecture ($N \ge 2$) executing a pinned critical task $T$ on core $0$ alongside $N - 1$ arbitrary contending tasks on cores $1, \dots, N - 1$, subject to:
1. A shared $W$-way set-associative L2 cache ($W \ge 2$) with deterministic replacement policy $\mathcal{R} \in \{\text{LRU}, \text{PLRU}\}$.
2. A non-blocking cache hierarchy with $M \ge 1$ MSHRs per core (so each core may have up to $M$ in-flight misses simultaneously queued at the shared L2/memory controller).
3. A multi-bank DRAM subsystem with $B \ge 2$ banks, FR-FCFS or round-robin bank arbitration, row-hit latency $L_{\text{hit}}$, row-empty latency $L_{\text{empty}}$, and row-conflict latency $L_{\text{conflict}} > L_{\text{empty}} > L_{\text{hit}} > 0$.

For any execution trace $\tau$ of $T$ issuing $K$ critical memory accesses, let $I_{\max}(N, W, M, B, \mathcal{R}; K)$ denote the worst-case total stall cycles imposed on $T$ by cores $1, \dots, N - 1$, and define the amortized per-critical-access worst-case interference bound
$$\bar{I}^{\star}(N, W, M, B, \mathcal{R}) = \sup_{K \ge 1} \frac{I_{\max}(N, W, M, B, \mathcal{R}; K)}{K}.$$

**Open Problem (AR1740):**
1. **Tight Closed-Form Per-Access Bound**: Derive an exact closed-form (or tight up to an additive constant independent of $N$ and $M$) expression for $\bar{I}^{\star}(N, W, M, B, \mathcal{R})$ under both LRU and tree-PLRU replacement, together with a constructive synchronized adversarial workload proving attainability, and determine the exact threshold of $W$ and $B$ at which set-associativity or bank interleaving strictly reduces the per-access stall below $(N - 1) M L_{\text{conflict}}$.
2. **PLRU versus LRU Anomaly Gap**: Determine whether tree-PLRU exhibits a strictly larger worst-case per-access interference constant $\bar{I}^{\star}(N, W, M, B, \text{PLRU}) > \bar{I}^{\star}(N, W, M, B, \text{LRU})$ when $M \ge 2$ MSHRs allow out-of-order miss completions to reorder cache-fill updates.

## Known

Certifying Worst-Case Execution Time (WCET) for safety-critical airborne and automotive software (e.g., under DO-178C / CAST-32A) requires traceable, non-empirical upper bounds on multicore shared-resource interference. Pedroni (2026) establishes a direct analytical per-access upper bound showing that on an $N$-core processor under five strict invariants -- direct-mapped ($1$-way) shared L2 cache, disabled Miss Status Handling Registers (MSHRs), single-bank main memory, pinned deterministic tasks, and pessimistic arbitration -- the stall imposed on a target task $T$ per critical memory access is bounded above by $(N - 1) L_{\text{mem}}$, and this bound is attained by a synchronized adversarial workload of $N - 1$ congruent-different-tag requests.

However, commercial off-the-shelf (COTS) multicore processors deployed in modern avionics and autonomous systems almost universally feature $W$-way set-associative shared L2 caches (with LRU or tree-PLRU replacement), $M \ge 1$ active MSHRs per core permitting overlapping outstanding misses, and $B \ge 2$ interleaved DRAM banks with open-page row-buffer hit/miss latency asymmetry ($L_{\text{hit}} < L_{\text{miss}} < L_{\text{conflict}}$). No tight, constructively attainable closed-form per-access WCET interference bound is known once these three invariants are relaxed simultaneously.

## Sources

- [A Per-Access Upper Bound for Shared-Resource Interference in Direct-Mapped Multicore Architectures (arXiv:2605.24026)](https://arxiv.org/abs/2605.24026)
