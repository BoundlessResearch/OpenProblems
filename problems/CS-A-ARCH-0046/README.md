# Optimal Multi-Bank Weight-Layout and Mode-Reassignment Scheduling for Shape-Adaptive Output-Stationary Systolic Arrays Under Bank Conflicts and Routing-Frequency Penalties

## Question

Consider an $R \times R$ output-stationary systolic array equipped with a set of operating modes $\mathcal{M} = \{(r_m, c_m)\}_{m=1}^M$, where mode $m$ processes $r_m \le R$ activation rows and $c_m \ge R$ weight columns per tile using a fixed total input port width $P = r_m + c_m$ (or $P = 2R$) and incurs a mode-dependent critical-path clock period $T_{\mathrm{clk}}(\mathcal{M}) \ge T_{\mathrm{clk}}^{(0)}$ growing with the number of supported muxing configurations $|\mathcal{M}|$.

Weights are stored across $B_m$ single-port SRAM banks via a static (or dynamically re-installed with cost $C_{\mathrm{reorg}}$) bank-assignment map $\phi : \{0, \dots, d - 1\}^2 \to \{0, \dots, B_m - 1\}$. A workload consists of a mixed sequence of matrix shapes $\mathcal{W} = \{(n_t, k_t, d_t)\}_{t=1}^T$ spanning both short-batch decode projections ($n_t \ll R$) and long-sequence prefill projections ($n_t \ge R$). On shape $(n_t, k_t, d_t)$ executed in mode $m_t \in \mathcal{M}$, let $\mathrm{Cyc}(n_t, k_t, d_t; m_t, \phi)$ denote the exact cycle count including single-port bank-conflict replay stalls and mode-switching drain cycles.

**Open Questions:**
1. **Optimal Shared-Weight Bank Coloring Across Heterogeneous Modes:** Given $R$, $B_m$ single-port banks, and a set of two or more lane-reassignment modes $\mathcal{M}$ (e.g., $(R, R)$ full mode and $(R/2, 3R/2)$ short mode), determine the exact minimum number of single-port banks $B_m^*(R, \mathcal{M})$ for which a single static weight bank-coloring $\phi$ achieves zero bank-conflict replays across *all* modes $m \in \mathcal{M}$ simultaneously, and prove a tight lower bound on the worst-case pooled conflict rate when $B_m < B_m^*(R, \mathcal{M})$.
2. **Wall-Clock-Optimal Mode-Set Sizing Under Multiplexing Frequency Penalty:** When supporting $M$ distinct lane-reassignment modes increases the critical-path period by $T_{\mathrm{clk}}(M) = T_0 (1 + \gamma \log_2 M)$ (modeling mux tree depth on FPGA/ASIC), characterize the exact wall-clock-optimal mode set $\mathcal{M}^*$ and online mode/layout-reorganization schedule minimizing total wall-clock time $\sum_t \mathrm{Cyc}_t \cdot T_{\mathrm{clk}}(|\mathcal{M}|)$ over mixed prefill-decode distributions.

## Known

During incremental LLM decoding, dense Transformer projections multiply short activation matrices of shape $(BL) \times d$ (often with $BL \in \{1, 2, 4\}$) by weight matrices of shape $d \times d$, leaving most activation lanes idle in a square $R \times R$ output-stationary systolic array. In arXiv:2612.47260, Chiwoo Jeon redirects idle activation lanes to carry weights and broadcasts activations across two synchronized slabs so an $8 \times 8$ array computes 12 columns per tile through a 128-bit port, reducing cycle count by 29.55--30.80% under ideal memory service.

However, two hardware realities sharply constrain the net end-to-end speedup: (i) adding lane-reassignment multiplexing degrades post-route clock frequency (from 79.51 MHz to 62.29 MHz on ECP5, leaving only a 1.123x net throughput gain), and (ii) with $B_m = 4$ single-port SRAM banks shared across both short-band (decode) and full-band (prefill) shapes, bank conflicts swing the 4-token projection from a 29.56% cycle reduction to a 24.49% cycle *increase* depending on weight placement, while holding a fixed two-bank layout yields only 0.009% pooled savings across 2,048 resident shapes.

## Sources

- [Reassigning Input Lanes in a Systolic Array for Short Transformer Projections (arXiv:2612.47260)](https://arxiv.org/abs/2612.47260)
