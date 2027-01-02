# Competitive Bounds for Tiered KV-Cache Storage Eviction under Three-Signal Workload and Session Interfaces

## Question

Consider a multi-tier KV-cache storage hierarchy with $L \ge 2$ tiers (e.g., HBM, DRAM, NVMe SSD) of capacities $C_1 < C_2 < \dots < C_L$ (measured in fixed-size KV blocks) and per-block fetch latencies $0 = d_1 < d_2 < \dots < d_L < d_{\text{recomp}}$, where $d_{\text{recomp}}$ is the prefill recomputation cost incurred on a full storage miss (which may depend on prefix position $p$ via quadratic attention recomputation cost $r(p)$).

A request stream $\sigma = (e_1, e_2, \dots, e_T)$ consists of KV-block prefix access events and session-termination notifications, where each event reveals only the **three-signal tuple** $(w_t, s_t, \delta_t)$ consisting of workload class $w_t \in \mathcal{W}$, session identifier $s_t \in \mathcal{S}$, and completion bit $\delta_t \in \{0, 1\}$, together with the requested prefix block sequence $(b_{t,1}, \dots, b_{t,k_t})$. When $\delta_t = 1$, all blocks uniquely owned by session $s_t$ (not shared as multi-session prefixes) have zero future reuse probability.

Let $\mathcal{A}_3$ denote the class of online tiered caching algorithms observing only the three-signal interface $(w_t, s_t, \delta_t)$, and let $\text{OPT}$ denote the offline clairvoyant optimal policy minimizing total fetch-plus-recomputation cost:
$$\text{Cost}(\mathcal{A}; \sigma) = \sum_{t=1}^T \sum_{j=1}^{k_t} c_{\text{tier}}(\mathcal{A}, b_{t,j}, t).$$

**Open Problem (`AR1735`)**:
1. **Exact Competitive Ratio of Three-Signal Tiered Caching**: For $L \ge 2$ tiers with prefix-coupled recomputation costs $r(p)$ and a mixed stream of single-session deepening requests plus multi-session shared prefixes, prove tight upper and lower bounds on the competitive ratio $\inf_{\mathcal{A} \in \mathcal{A}_3} \sup_\sigma \text{Cost}(\mathcal{A}; \sigma) / \text{Cost}(\text{OPT}; \sigma)$ as a function of tier capacities $(C_1, \dots, C_L)$, number of concurrent sessions $S_{\max}$, and workload count $|\mathcal{W}|$.
2. **Information-Theoretic Value of the Three Signals**: Quantify the strict separation between (a) zero-signal oblivious paging (LRU/LFU), (b) three-signal paging $\mathcal{A}_3$, and (c) full application-semantic lookahead (e.g., agent DAG / next-turn token prediction). Under what stochastic workload laws (Zipfian multi-session prefix reuse + heavy-tailed session idle times) does $\mathcal{A}_3$ achieve a constant-factor $(1 + \varepsilon)$ approximation to full-lookahead caching?
3. **SSD Write-Amplification & Endurance-Constrained Placement**: Incorporating a finite SSD write-bandwidth / wear budget $W_{\max}$ per epoch, design an online admission-and-eviction algorithm in $\mathcal{A}_3$ that jointly minimizes expected TTFT recomputation cost and SSD write amplification, and prove its asymptotic regret bound against the best static workload-partitioned allocation.

## Known

Production LLM serving systems increasingly spill key-value (KV) cache blocks from GPU HBM into host DRAM, local NVMe SSDs, and remote storage, yet manage these storage tiers with workload-agnostic policies such as LRU or fixed TTLs. Across 11 production and public traces spanning six workload classes (chat, API serving, RAG, coding agents, tool-using agents, and multi-lineage workflows), Chen, Waddington, Batsoyol, and Chidambaram [arXiv:2611.10178] show that KV state bifurcates into two structurally distinct regimes:
1. **Single-session state**, whose footprint deepens over turns and remains useful across long idle gaps, then drops to zero reuse value immediately upon session completion;
2. **Multi-session state**, which recurs across independent sessions of the same workload, spanning hot shared prefixes down to a heavy infrequent tail.

Their trace-driven study indicates that exposing just three application-agnostic signals -- `(workload_id, session_id, session_done)` -- captures much of the reuse structure (retaining up to 22% more within-budget hit value than workload-agnostic baselines). However, no formal online-algorithms theory establishes tight competitive ratios for tiered KV-cache eviction and placement under this minimal three-signal interface, nor characterizes the exact information-theoretic gap between three-signal storage managers and clairvoyant or application-semantic policies.

## Sources

- [The Storage View Of KV Cache: Characterizing Cache Behavior Across LLM Workloads (arXiv:2611.10178)](https://arxiv.org/abs/2611.10178)
