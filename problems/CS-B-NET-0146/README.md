# Joint Disaggregated Prefill-Decode Scheduling and KV-Transfer Stability in Optical Broadcast Memory Datacenter Fabrics

## Question

Consider an OBM datacenter cluster with $N_P \ge 1$ prefill nodes, $N_D \ge 1$ decode nodes, a continuous optical broadcast weight stream of bandwidth $B_{\text{fiber}}$ (period $T_{\text{pass}} = W_{\text{model}} / B_{\text{fiber}}$ per full layer pass), per-node compute-knee token budget $b^* \in \mathbb{Z}_{\ge 1}$ per weight pass, local KV-attention DRAM bandwidth $B_{\text{DRAM}}$ per decode node, and an inter-node KV-transfer network fabric of bisection capacity $B_{\text{KV}}$ (with per-token KV state size $s_{\text{KV}}$ bytes).

Requests arrive according to a stochastic process of rate $\lambda$ with prompt lengths $L_p$ and output generation lengths $L_g$, subject to Time-To-First-Token (TTFT) deadline $D_{\text{TTFT}}$ and Time-Between-Tokens (TBT) deadline $D_{\text{TBT}}$. Under a **disaggregated OBM scheduling policy** $\pi$:
- Each prefill prompt of length $L_p$ is chunked into $\lceil L_p / c_i \rceil$ chunks with $c_i \le b^*$ tokens per broadcast pass (yielding prefill latency $\ge \lceil L_p / c_i \rceil T_{\text{pass}}$) and generates $L_p \cdot s_{\text{KV}}$ bytes of KV cache;
- The KV cache is transmitted over $B_{\text{KV}}$ (possibly layer-by-layer pipelined with broadcast passes) to a selected decode node $j \in \{1, \dots, N_D\}$;
- Decode node $j$ holds active context sum $C_j(t) = \sum_{r \in \mathcal{R}_j(t)} C_r(t)$ and batch size $b_j(t) = |\mathcal{R}_j(t)| \le b^*$, incurring per-pass attention latency $\tau_{\text{attn}}(C_j(t)) = s_{\text{KV}} C_j(t) / B_{\text{DRAM}}$, which must satisfy $\max(T_{\text{pass}}, \tau_{\text{attn}}(C_j(t))) \le D_{\text{TBT}}$.

**Open Problem (`NW1717`)**:
1. **Exact Capacity Region of Disaggregated vs. Colocated OBM**: Characterize the exact stabilizable arrival-rate region $\Lambda(N_P, N_D, b^*, B_{\text{fiber}}, B_{\text{DRAM}}, B_{\text{KV}})$ under simultaneous $(D_{\text{TTFT}}, D_{\text{TBT}})$ constraints, and prove necessary and sufficient conditions on $(B_{\text{KV}} / B_{\text{fiber}}, \mathbb{E}[L_p] / b^*, \mathbb{E}[L_g])$ under which disaggregated OBM strictly expands goodput over chunked colocated prefill-decode on the same optical broadcast tree.
2. **Online Layer-Pipelined KV-Transfer & Node-Assignment Competitiveness**: Design an online scheduling and decode-node placement algorithm (without clairvoyant knowledge of output lengths $L_g$) that pipelines layer-wise KV transfers with the periodic optical weight broadcast $T_{\text{pass}}$, and prove tight competitive ratio bounds on tail TTFT and TBT violations relative to an offline omniscient scheduler.
3. **Optimal Broadcast-Period and Optical-Split Co-Design**: Determine the optimal split ratio $N_P / (N_P + N_D)$ and broadcast cycle period $T_{\text{pass}}$ (balancing optical split power budget against $b^*$ compute-knee saturation) that minimizes total datacenter energy-per-token under heavy-tailed prompt-length workloads.

## Known

Datacenter-scale LLM serving is severely bottlenecked by HBM capacity and bandwidth because identical read-only model weights are replicated across tens of thousands of accelerators. Atmer, Yao, Voigt, and Kaxiras [arXiv:2611.17097] propose **Optical Broadcast Memory (OBM)**, an open-ended hierarchical Tap-and-Amplify optical fiber architecture in which a centralized memory server continuously broadcasts model weights to distributed inference nodes equipped with receive-only co-packaged optics.

In OBM, every weight pass delivers parameters to compute units without local weight HBM, imposing a strict compute-knee batch ceiling of at most $b^*$ tokens per weight pass. While OBM is analyzed for memory-bound decode (with local DRAM serving per-request KV attention at bandwidth $B_{\text{DRAM}}$), compute-bound prefill prompts span hundreds or thousands of tokens and must either be chunked into the shared $b^*$ budget (competing directly with decode tokens) or disaggregated onto separate prefill nodes whose KV caches must be transferred over the datacenter fabric to decode nodes. Integrating disaggregated prefill and KV transfer into the OBM broadcast-roofline framework is explicitly left as open future work.

Primary source open-problem statement: "Integration of the disaggregated prefill in the OBM framework is left for future work."

## Sources

- [Broadcast, Don't Replicate: Eliminating Weight HBM in Datacenter LLM Serving (arXiv:2611.17097)](https://arxiv.org/abs/2611.17097)
