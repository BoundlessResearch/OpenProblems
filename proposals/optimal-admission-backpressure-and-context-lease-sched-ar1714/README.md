# Optimal Admission Backpressure and Context-Lease Scheduling to Eliminate Eviction-Resync Thrashing in Append-Only LLM Agent Serving

## Question

Consider a serving engine with hard KV-cache capacity $B > 0$ tokens hosting a stream of $N$ append-only agent sessions $s_1, \dots, s_N$. Each session $s_i$ arrives at time $a_i$, runs for an unknown number of turns $K_i \ge 1$ with turn-by-turn token increments $\delta_{i,1}, \dots, \delta_{i,K_i} > 0$ (so cumulative prefix length after turn $t$ is $L_{i,t} = \sum_{u=1}^t \delta_{i,u}$), and pauses for an inter-turn tool think time $z_{i,t} \ge 0$.

At any time, the protocol maintains a set $A(t)$ of admitted active sessions with leased prefixes in cache such that $\sum_{i \in A(t)} L_i(t) \le B$. If a session $i \in A(t)$ is evicted before completion, resuming it incurs a deterministic resynchronization cost $C_{\mathrm{resync}}(L_i) = c_0 + c_1 L_i$ (wire transmission plus full-prefix prefill recomputation), whereas a delta turn on a resident leased session costs only $C_{\mathrm{delta}}(\delta_{i,t}) = c_1 \delta_{i,t}$.

An **online admission-backpressure and ContextLease policy** $\pi$ decides (i) whether to admit a newly arriving session or hold it via backpressure at the gateway, (ii) what lease duration $\tau_i$ to grant, and (iii) which session to evict if aggregate growth of already-admitted sessions exceeds $B$.

**Open Questions:**
1. **Zero-Thrash Admission-Backpressure Competitive Ratio:** Without knowing each session's final length $L_{i, K_i}$ in advance (non-clairvoyant growing footprints), characterize the tight competitive ratio on total work (prefill + resync tokens) and session completion throughput achievable by online admission-backpressure policies compared to an offline clairvoyant oracle, and determine the exact reserve-headroom fraction $\rho^*(B, L_{\max})$ needed to guarantee zero eviction-resync thrashing.
2. **Optimal Lease Duration Under Heavy-Tailed Tool Delays:** When inter-turn tool delays $z_{i,t}$ follow a heavy-tailed distribution and session lifetimes are correlated with prefix length, derive the optimal dynamic `ContextLease` expiration and admission-control threshold minimizing tail session completion time subject to a bounded resync rate $\Pr[\text{resync}] \le \varepsilon$.

## Known

Multi-turn LLM agents execute long append-only trajectories in which each turn appends a small delta of tokens to an unchanged prefix. In *AgentSession* (arXiv:2612.48137), Hu et al. elevate an agent conversation to a first-class serving object using canonical message deltas, `ContextLease` lifecycle management, engine-native suffix splicing, and deterministic token-echo resynchronization. On an A100 80GB GPU running Qwen4-35B-A3B BF16, AgentSession cuts 38k-token wire traffic by 72.2x and median TTFT by 35.1%.

However, when multiple concurrent append-only sessions share a hard KV-cache token budget $B$, admitting more sessions than the budget can sustain triggers a destructive **eviction-resync thrash** cycle: evicting a leased session's prefix forces a full-prefix resynchronization on its next turn, which in turn evicts another active session. Empirically, six sequential 32k-token sessions under a 120k-token budget produced nine evictions and zero stable survivors. As the authors explicitly state:
> "Hard-budget oversubscription can cause eviction/resync thrash (six sequential 32k sessions under a 120k budget produced nine evictions and zero stable survivors); admission backpressure is future work."

- **Primary Source Confirmation**: arXiv:2612.48137 (2026-12-30) demonstrates the six-session 120k-budget eviction-resync thrash failure mode and explicitly leaves admission backpressure for future work.
- **Openness Check (through 2026-12-31)**: Classical paging and online bin packing assume fixed item sizes, while variable-size ski-rental / lease caching does not capture append-only growing trajectories with multiplicative full-prefix resync penalties under hard token budgets.

## Sources

- [AgentSession: A Session Protocol for Low-Overhead LLM Agent Serving (arXiv:2612.48137)](https://arxiv.org/abs/2612.48137)
