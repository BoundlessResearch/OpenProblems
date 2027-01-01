# Optimal Adaptive Entropy-Value Probing and Tail-Latency Bounds for Receiver-Driven Multipath RDMA Loss Detection

## Question

1. **Minimax Detection-Congestion Trade-Off**: Given $K$ paths with time-varying congestion states $(d_e(t), q_e(t))$, header predecessor depth $m \ge 1$, and probe overhead budget $\rho$, derive tight upper and lower bounds on the worst-case expected tail recovery latency $\sup_{\text{adv}} \mathbb{E}[\max_{p} \tau_{\mathrm{det}}(p)]$ achievable with zero redundant retransmissions ($R_{\mathrm{red}} = 0$).
2. **Optimal Abandonment-Safe Probing Rule**: Characterize the optimal online probing/re-visitation schedule $\pi_{\mathrm{probe}}^*$ for an EV that a congestion-avoiding balancer (e.g., REPS) has blacklisted: specifically, determine the minimum probe rate $\rho^*(K, q_{\max}, T_{\mathrm{RTO}})$ required to guarantee bounded detection latency $O(d_{\max})$ without re-injecting data payloads onto congested paths.
3. **Header-Depth Sufficiency Under Bursty Losses**: For bursty drop runs of length $h$ on an EV, determine the exact relationship between carried predecessor count $m$ (versus AnchorMap's $m = 2$), sender backward-scan latency, and receiver NACK traffic under adversarial loss patterns.

## Known

In multipath Remote Direct Memory Access (RDMA) networks using adaptive packet spraying, a sender assigns each outgoing packet an entropy value (EV) to select among parallel ECMP paths based on real-time congestion feedback. Because cross-path reordering creates packet sequence number (PSN) gaps indistinguishable from packet drops, fast loss detection relies on per-EV arrival ordering. Yang and Pan (2026) introduced AnchorMap, which encodes two PSN offsets in a $4$-byte header extension (reusing a vendor-specific field in Ultra Ethernet Transport) identifying the last two packets transmitted on the same EV.

Under fixed round-robin spraying with an ACK coalescing threshold of $M = 16$ packets, $28.15\%$ of baseline Sender-EV retransmissions are redundant, whereas AnchorMap incurs $0\%$ redundant retransmissions. With $h = 16$ consecutive losses, enabling AnchorMap's receiver-triggered backward scan reduces recovery time from $340.44\,\mu\text{s}$ to $177.96\,\mu\text{s}$ and flow completion time (FCT) from $491.85\,\mu\text{s}$ to $346.72\,\mu\text{s}$ (outperforming PSN-PATH at $229.11\,\mu\text{s}$ recovery and $380.52\,\mu\text{s}$ FCT).

However, AnchorMap's receiver-driven detection fundamentally depends on a subsequent packet traversing the same EV. Under genuinely adaptive load balancers (such as REPS or congestion-avoiding spraying), a sender that shifts traffic away from a congested or degraded EV delays or completely eliminates successor packets on that EV, forcing lost tail packets on abandoned EVs to fall back to expensive retransmission timeouts (RTO). Characterizing the optimal trade-off between adaptive congestion avoidance, EV-successor liveness, and probe overhead remains open.

Primary source open-problem statement: "If the sender stops using that EV, however, the receiver may never see a successor that would reveal the loss."

## Sources

- [AnchorMap: Loss Detection and Multi-Packet Recovery for Adaptive Packet Spraying (arXiv:2612.48102)](https://arxiv.org/abs/2612.48102)
