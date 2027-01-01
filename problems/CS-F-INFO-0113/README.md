# Optimal Multi-Bit Information Velocity over a Tandem of Binary Erasure Channels in the Large-Message Regime

## Question

Consider a $k$-hop tandem network of independent memoryless binary erasure channels $\mathrm{BEC}(\epsilon)$ without feedback, where a source disseminates $m = m(k)$ message bits across $k$ hops within $t$ channel uses with vanishing block error probability as $k \to \infty$, and define the information velocity $\mathrm{IV}(m(k), \epsilon) = \limsup_{k \to \infty} k / t^*(k, m(k), \epsilon)$ as the maximum asymptotic hop-per-time-step propagation speed. Chen and Wang (arXiv:2604.13588v1, ISIT 2026) characterize the exact optimal information velocity for $m = o(k^{1/2})$ without feedback via a bit-separation pipelining scheme and for $m = o(k)$ with strictly causal global state information (GSI), while noting that the general multi-bit optimal information velocity without feedback remains unknown beyond $m = o(k^{1/2})$. Determine: (1) the exact optimal information velocity $\mathrm{IV}(m(k), \epsilon)$ without feedback across the intermediate and linear regimes $m(k) = \Theta(k^{\gamma})$ for $\gamma \in [1/2, 1]$ (including $m(k) = \alpha k$); and (2) whether causal global state information (GSI) strictly increases $\mathrm{IV}(m(k), \epsilon)$ once $m(k) = \Omega(k^{1/2})$, or whether an uncoded or coded pipelining scheme matches the GSI velocity throughout $m = o(k)$.

## Known

Information velocity captures the fundamental speed-of-light limit for reliable multi-hop dissemination in large-scale communication and sensor networks, complementing classical Shannon capacity. Chen and Wang (arXiv:2604.13588v1, ISIT 2026) solve the $m = o(k^{1/2})$ non-feedback regime and the $m = o(k)$ GSI regime, leaving the optimal non-feedback multi-bit velocity for $m = \Omega(k^{1/2})$ open.

As stated in the primary source: "To date, even for a tandem of binary erasure channels without feedback, the optimal IV for disseminating multiple (say m) bits remains unknown."

## Sources

- [On the Information Velocity over a Tandem of Erasure Channels (arXiv:2604.13588)](https://arxiv.org/abs/2604.13588)
