# Minimax Competitive Ratio and Tail-Latency Pareto Frontier for Physical-Layer Assisted Real-Time Congestion Control under Encoder Lag and APP-Limited Bursts

## Question

In physical-layer assisted real-time communication (RTC) congestion control, as studied by Zhuang, Meng, Lin, and Zhang (arXiv:2604.22383v1, Apr 2026), a sender adapts its target bitrate $R_t$ using noisy physical-layer capacity telemetry $\hat{C}_t$ of a time-varying wireless link $C_t$, while actual frame injection is subject to bounded encoder actuation lag $\tau \ge 1$, periodic keyframe bursts, and intermittent application-limited (APP-limited) intervals where produced bitrate falls strictly below $R_t$. Formulate and characterize the minimax-optimal online rate-control policy and exact Pareto frontier between long-run throughput utilization $U(\pi)$ and $q$-quantile frame queuing delay $D_q(\pi)$: specifically, (1) determine the sharp dependence of the achievable $(U, D_q)$ frontier on encoder lag $\tau$, physical-layer telemetry error bound $\sigma$, and maximum link variation rate $L = \sup_t |C_{t+1} - C_t|$; and (2) establish tight information-theoretic lower bounds on the competitive ratio of any causal controller that observes only end-to-end packet feedback versus one augmented with frame-aware physical-layer telemetry under adversarial APP-limited intermittency.

## Known

Real-time XR, teleoperation, and 6G mobile video streams rely on tight cross-layer coupling between wireless channel state and video encoders. Quantifying the exact theoretical gain of physical-layer telemetry over end-to-end congestion control clarifies fundamental latency limits.

## Sources

- [OCC: Physical-Layer Assisted Congestion Control for Real-Time Communications (arXiv:2604.22383)](https://arxiv.org/abs/2604.22383)
