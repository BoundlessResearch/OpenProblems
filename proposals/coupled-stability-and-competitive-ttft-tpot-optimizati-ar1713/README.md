# Coupled Stability and Competitive TTFT/TPOT Optimization for Closed-Loop Prefill-Decode Disaggregated KV-Cache Routing Under Block-Level Eviction Overhead and Hardware Calibration Residuals

## Question

Consider a PD-disaggregated serving cluster with $N_P$ prefill nodes and $N_D$ decode nodes sharing a tiered KV cache hierarchy (HBM, host DRAM, SSD) with per-node capacities $(C_{\mathrm{HBM}}, C_{\mathrm{DRAM}}, C_{\mathrm{SSD}})$ and interconnect bandwidth $B_{\mathrm{net}}$. Multi-turn sessions arrive as a stochastic process with heavy-tailed inter-turn think times $Z \sim F_Z$ (having hazard rate $h_Z(t)$) and growing prefix lengths $L_1 < L_2 < \dots < L_k$.

At each request arrival $r$, the coupled controller chooses:
1. a prefill node $i \in \{1, \dots, N_P\}$ and decode node $j \in \{1, \dots, N_D\}$, and
2. a block-level tier-placement and eviction policy $\pi_{\mathrm{evict}}$ over KV blocks, where each block eviction or tier migration incurs a non-zero CPU/DMA service overhead $c_{\mathrm{evict}} > 0$ and the controller's structural latency model $\hat{T}(r, i, j)$ deviates from true hardware latency $T(r, i, j)$ by a bounded calibration residual $|T(r, i, j) - \hat{T}(r, i, j)| \le \Delta_{\mathrm{cal}}(r)$.

The system must simultaneously satisfy a joint tail SLO:
$$\Pr\left[\mathrm{TTFT}(r) \le D_{\mathrm{TTFT}} \;\wedge\; \mathrm{TPOT}(r) \le D_{\mathrm{TPOT}}\right] \ge 1 - \varepsilon.$$

**Open Questions:**
1. **Closed-Loop Stability Under Calibration Residuals and Eviction Overhead:** Characterize the exact maximum sustainable throughput region $\Lambda^*(c_{\mathrm{evict}}, \Delta_{\mathrm{cal}}, D_{\mathrm{TTFT}}, D_{\mathrm{TPOT}}, \varepsilon)$ for coupled PD routing and hazard-conditioned reuse-value eviction, and determine the critical threshold on the calibration residual $\Delta_{\mathrm{cal}}$ above which closed-loop routing-retention controllers experience oscillatory prefix thrashing (route-evict instability).
2. **Competitive Ratio for Joint TTFT-TPOT Disaggregated Control:** Establish tight competitive bounds (relative to an offline clairvoyant joint router-evictor) for online closed-loop policies that simultaneously bound tail TTFT and tail TPOT when prefill-to-decode KV transfer traffic competes with cross-node prefix-fetch traffic on shared RDMA links.

## Known

In prefill-decode (PD) disaggregated LLM serving clusters with tiered GPU HBM, host DRAM, and SSD key-value (KV) cache pools, multi-turn agentic sessions send long, prefix-reusable prompts separated by heavy-tailed tool execution delays. In arXiv:2612.48021, Chaofan Ling shows that prefill request routing and tiered KV-cache retention form a coupled closed-loop control system: routing determines where KV prefixes are materialized and fetched, while retention determines which prefixes remain fast to reuse on subsequent turns. Pairing single-authority soft-holder residency and hazard-conditioned expected-savings-per-token retention with deadline-bounded minimum-work (DB-MinWork) and Erlang-C congestion-priced (CP-Route) routing raises simulated sustainable throughput by 1.33x--1.82x over least-loaded shared-pool dispatch under tail time-to-first-token (TTFT) SLOs.

However, the simulation model in arXiv:2612.48021 isolates prefill TTFT without modeling physical multi-node hardware calibration residuals (mismatch between modeled and actual PCIe/RDMA/NVLink transfer latencies), non-zero block-level eviction/compaction overhead, or coupled end-to-end interactions between prefill TTFT and decode time-per-output-token (TPOT) under KV-transfer contention. As the author explicitly notes:
> "Deploying the controller on a physical multi-node PD-disaggregated cluster to measure hardware calibration residuals, block-level eviction overhead, and end-to-end TTFT/TPOT interactions is the primary direction for future work."

- **Primary Source Confirmation**: arXiv:2612.48021 (2026-12-30) validates DB-MinWork and CP-Route in discrete-event prefill simulations and explicitly identifies physical multi-node hardware calibration residuals, block-level eviction overhead, and end-to-end TTFT/TPOT interactions as the primary direction for future work.
- **Openness Check (through 2026-12-31)**: Prior disaggregated LLM serving analyses (DistServe, Splitwise, Mooncake) study static prefill-decode provisioning or decoupled caching without characterizing closed-loop stability under calibration residuals $\Delta_{\mathrm{cal}}$, eviction overhead $c_{\mathrm{evict}}$, and coupled TTFT/TPOT link contention.

## Sources

- [Closed-Loop Routing and Reuse-Value KV Cache Management for Disaggregated Agentic LLM Serving (arXiv:2612.48021)](https://arxiv.org/abs/2612.48021)
