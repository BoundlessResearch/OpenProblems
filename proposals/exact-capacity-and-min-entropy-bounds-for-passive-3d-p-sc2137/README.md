# Exact Capacity and Min-Entropy Bounds for Passive 3D-Printed Capacitive Spatiotemporal Authentication Tokens

## Question

1. **Exact Combinatorial Routing Entropy**: Given bounding volume $V$, anti-bridging clearance $d_{\mathrm{bridge}}$, touchscreen resolution $d_{\mathrm{res}}$, and maximum trace length $L_{\max}$, determine tight asymptotic upper and lower bounds on the log-cardinality $\log_2 |\Omega(V, d_{\mathrm{bridge}}, d_{\mathrm{res}}, L_{\max})|$ of distinguishable passive multi-point capacitive routings (including stacked multi-layer tangibles).
2. **Conditional Min-Entropy Under Side-Channel Leakage**: Characterize the maximum achievable conditional min-entropy
   $$H_{\infty}(\mathbf{Y} \mid \mathbf{S}) = -\log_2 \max_{\mathbf{s}, \mathbf{y}} \mathbb{P}_{\mathcal{W}}[\Phi_{\mathcal{W}}(\mathbf{s}) = \mathbf{y}]$$
   for multi-point simultaneous contact schemes with $f_{\max} \ge 2$ fingers, and determine the exact gain in bits per interaction step over single-point sequential CapTokens ($f_{\max} = 1$).
3. **Optimal Anti-Bridging Multi-Point Packing**: Determine whether there exists a polynomial-time routing algorithm that approximates the maximum-entropy simultaneous-contact wiring within a constant factor while guaranteeing zero capacitive bridging and bounded path resistance across stacked 3D-printed layers.

## Known

Multi-factor authentication (MFA) frequently forces users to carry active electronic hardware tokens or switch across devices. Mai and Goetzelmann (2026) introduced CapTokens, a battery-free, passive 3D-printed tangible authentication mechanism operating on unmodified commodity capacitive touchscreens. Internal conductive traces, algorithmically synthesized via $A^*$ routing inside an opaque non-conductive 3D-printed shell, map surface touch pads to underside capacitive contact points, translating a user's spatiotemporal interaction into a sequence of touchscreen events. In a user study with $15$ participants performing four-digit PIN-like entries across $540$ digit inputs and $135$ complete codes, participants achieved $99.44\%$ digit accuracy and $98.52\%$ full-code accuracy.

However, commodity capacitive sensors impose severe physical constraints: adjacent conductive traces must satisfy minimum 3D spatial clearance rules to prevent parasitic capacitive bridging, and touchscreen controllers can only resolve contact centroids separated by a hardware-dependent minimum pitch. While single-point sequential interaction is feasible, Mai and Goetzelmann highlight that extending passive 3D-printed tokens to stacked tangibles, multi-point detection, or simultaneous contact strategies to achieve higher cryptographic entropy under physical routing and sensing constraints remains an open design and security problem.

Primary source open-problem statement: "Future work could revisit the stacked tangible approach with multi-point detection or simultaneous contact strategies to enable richer interaction patterns and higher entropy."

## Sources

- [Secure Spatiotemporal Authentication Through 3D-Printed Tangibles (arXiv:2612.17580)](https://arxiv.org/abs/2612.17580)
