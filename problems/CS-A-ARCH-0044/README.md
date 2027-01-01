# Delay-Aware Multi-Objective Graph Partitioning and Critical-Path Speedup Bounds for Fully Asynchronous Sparse Spiking Network Simulation

## Question

1. **Approximation Complexity of Delay-Weighted Hardware Partitioning**: Given an SNN graph $G = (V, E, d, w)$ and hardware latency metric $L$ on $P$ processors, determine the computational complexity and best achievable polynomial-time approximation ratio for finding a partition $\pi^*$ minimizing the asymptotic asynchronous step-time $\lambda(\pi)$ (maximizing speedup over barrier-synchronized execution $\lambda_{\mathrm{sync}}(\pi) = \max_p c_p + \max_{q \neq p} L(q, p)$).
2. **Lookahead-vs-Balance Trade-Off**: Characterize the exact conditions on local connectivity, synaptic delay distribution $d(e)$, and spike sparsity under which trading load balance (allowing $\max_p c_p > \frac{1}{P} \sum_u w(u)$) to increase minimum cross-partition delay $D_{\min}(q, p)$ strictly reduces $\lambda(\pi)$.
3. **Dynamic Spike-Burst Robustness**: Extend the static max-plus cycle-mean bound to stochastic non-stationary spike bursts $c_p(t)$ and characterize the minimum lookahead buffer depth required to prevent cascading causal stalls across $P$ processors.

## Known

Conventional Spiking Neural Network (SNN) simulators enforce global barrier synchronization at every discrete time step, forcing idle neuron groups to wait for the slowest partition even when spiking activity and synaptic connectivity are highly sparse and localized. Nguyen, Ferreira Ruiz, and Subramoney (2026) introduced a fully asynchronous execution scheme that preserves exact bit-for-bit time-stepped dynamics and causality while allowing partitioned neuron groups to advance independently whenever their incoming causal synaptic dependencies permit.

In this causality-preserving asynchronous model, the achievable parallel speedup over barrier-synchronized execution is governed by a three-way coupling: (i) minimum cross-partition synaptic delay $d(u, v) \ge 1$ (which determines the lookahead window by which two partitions can safely advance without waiting for each other), (ii) time-varying sparse spiking workload per neuron group, and (iii) the physical communication latency matrix of the underlying parallel hardware topology. Standard balanced min-cut graph partitioning ignores synaptic lookahead delays and hardware distance weights; jointly optimizing partitioning across synaptic delays, dynamic workload, and hardware topology remains open.

Primary source open-problem statement: "Future work will examine networks with more local connectivity and partitioning methods that jointly account for synaptic delays, workload and hardware topology."

## Sources

- [Fully asynchronous simulation of sparse spiking networks (arXiv:2612.48624)](https://arxiv.org/abs/2612.48624)
