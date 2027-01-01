# Sub-Quadratic State-Space Fidelity and Exact Long-Range Teardown-Sequence Convergence Bounds for Autoregressive Network Flow Synthesis

## Question

Let $\Sigma$ be a finite alphabet of quantized packet-attribute tuples (inter-arrival time, packet length, TCP flags, direction) with $|\Sigma| \ge 2$, and let $\mathcal{M} = (Q, \Sigma, \delta, q_0, F)$ be a finite protocol state machine (e.g., TCP handshake, data transfer, and teardown automata with $|Q| = S \ge 2$ states). Let $P$ be a true network-flow distribution supported on valid protocol sequences of length $L \in [2, L_{\max}]$ accepted by $\mathcal{M}$, where teardown transitions at positions $t \in [L - k, L]$ depend on handshake and window-state bits established at $t \le c$.

Consider an autoregressive generative model $G_d$ with fixed recurrent hidden-state dimension $d \in \mathbb{N}_{\ge 1}$ (such as a linear-time selective SSM with $O(d L)$ time and $O(d)$ memory per sequence) versus a hybrid sparse-attention / SSM model $G_{d, w}$ with attention window $w = o(L)$.

**Open Problem.**
1. **State-Dimension Lower Bound for Teardown Fidelity:** Prove tight lower and upper bounds on the minimum hidden-state dimension $d^*(L, \varepsilon; \mathcal{M})$ required by any $O(d L)$-time recurrent/SSM packet-flow generator to achieve simultaneously (i) total-variation or Wasserstein-1 distance $\le \varepsilon$ to $P$ on full-flow marginals and (ii) protocol teardown-validity violation probability $\Pr_{x \sim G_d}(x \notin L(\mathcal{M})) \le \varepsilon$ as $L \to \infty$.
2. **Sub-Quadratic Hybrid Complexity Frontier:** Determine whether augmenting an $O(d L)$-time SSM with $o(L)$ sparse attention hops (total generation time $O(L \log L)$ or $O(L^{1+\gamma})$ for $\gamma < 1$) strictly reduces the required state dimension $d^*$ to $O(\log |Q|)$ while eliminating long-range teardown drift across both TCP and non-TCP (UDP/ICMP) flow distributions.

## Known

Synthetic network packet-flow generation is essential for privacy-preserving traffic replay, intrusion-detection benchmarking, and capacity planning. Because real TCP/UDP/ICMP flows can span thousands of packets with strict protocol state-machine invariants (e.g., SYN/SYN-ACK handshake coupled with delayed FIN/RST teardown sequences separated by $L \gg 100$ packets), standard quadratic-time self-attention models incur $O(L^2)$ generation complexity. Falk and Schwanzer (2026) introduce FlowMamba, an $O(L)$ linear-time selective state-space model (SSM) for packet attribute synthesis. While FlowMamba scales linearly in flow length $L$, it exhibits measurable fidelity degradation on long-range TCP teardown sequences (failing to preserve exact end-of-flow state transitions), leaving open the fundamental trade-off between sub-quadratic sequence complexity and exact long-range protocol-state fidelity.

- **Fixed-Memory State Decay:** In selective SSMs with contractive state-transition matrices $\bar{A}_t$, early handshake and flow-identity state information decays exponentially over long data-transfer bursts unless the gating mechanism explicitly allocates persistent memory slots, causing teardown-sequence errors.
- **Degenerate Guards:** Require $|\Sigma| \ge 2$, $|Q| \ge 2$, $L_{\max} \ge 2$, $d \ge 1$, and $\varepsilon \in (0, 1)$ so the protocol language and approximation error thresholds are non-trivial.

Primary source open-problem statement: "Future work could address this by exploring alternative decoding strategies or experimenting with attention, though the latter introduces time complexity challenges for longer sequences."

## Sources

- [FlowMamba: Efficient and High-Fidelity Packet Attribute Generation for Network Flow Synthesis (arXiv:2612.18308)](https://arxiv.org/abs/2612.18308)
