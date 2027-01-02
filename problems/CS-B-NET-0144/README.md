# Formal Stability, Fairness, and Bounded-Reaction Guarantees for Event-Driven Programmable Terabit RDMA Congestion Control

## Question

PCM (Khalilov et al., arXiv:2610.13130v1, Oct 2026) introduces a portable event-driven programming model for datacenter RDMA congestion control and load balancing that decouples flow-telemetry signals and trigger handlers from NIC hardware backends, running at 800 Gbit/s (one reaction per three 4 KiB packets on ConnectX-8) and 1.56 Tbit/s with 64 KiB chunk-level control. Establish a formal control-theoretic and verification foundation for trigger-sampled programmable congestion management under heterogeneous NIC reaction intervals $\Delta_i$ and finite hardware-thread budgets: (1) derive necessary and sufficient Lyapunov stability and queue-boundedness conditions for event-triggered rate controllers when feedback is coalesced over multi-packet chunks of size $B$ at terabit bandwidth-delay products; and (2) prove tight fairness and convergence-time bounds when heterogeneous flows with mismatched trigger granularities $\Delta_1 \ne \Delta_2$ share a bottleneck link.

## Known

Terabit RDMA fabrics interconnect exascale AI-for-science training clusters and distributed HPC workloads; formal stability and fairness guarantees for coalesced event-triggered NIC offloads prevent oscillation and tail-latency collapse.

## Sources

- [PCM: Programmable Congestion Management for Terabit RDMA NICs (arXiv:2610.13130)](https://arxiv.org/abs/2610.13130)
