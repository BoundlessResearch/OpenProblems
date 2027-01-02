# Richer Fusible Transformations and Hardware-Aware Precision Selection for Prefix-Preserving Low-Bit Speculative Decoding

## Question

Let $p_V(\cdot \mid x_{<t})$ denote the deployed quantized verifier's next-token distribution and $q_D(\cdot \mid x_{<t}; \Theta, b)$ denote the $L$-layer draft model parameterized by layer-wise fusible transformations $\Theta = (T_1, \dots, T_L) \in \mathcal{G}_{\text{fuse}}^L$ (invertible matrices that fold into adjacent RMSNorm/linear weights with zero runtime FLOP overhead) and layer-wise weight/activation precision assignments $b = ((b_w^{(\ell)}, b_a^{(\ell)}))_{\ell=1}^L \in \mathcal{B}^L$ (e.g., $\mathcal{B} = \{(4,4), (4,8), (4,16), (8,8), (16,16)\}$).

For a speculative draft of length $\gamma \ge 1$ under standard Leviathan-Kalman-Matias rejection sampling, the conditional acceptance probability at step $j \in \{1, \dots, \gamma\}$ is
$$\alpha_j(\Theta, b) = \mathbb{E}_{x_{<t+j}}\!\left[1 - \text{TV}\!\left(p_V(\cdot \mid x_{<t+j}),\, q_D(\cdot \mid x_{<t+j}; \Theta, b)\right)\right],$$
yielding expected accepted prefix length (including the bonus token):
$$\text{AL}(\Theta, b) = 1 + \sum_{j=1}^{\gamma} \prod_{i=1}^{j} \alpha_i(\Theta, b).$$
On a hardware accelerator $\mathcal{H}$ with batch size $B$, roofline peak throughput $F_{\mathcal{H}}(b_w, b_a)$, memory bandwidth $M_{\mathcal{H}}$, and dequantization/format-conversion overhead $\tau_{\text{conv}}(b^{(\ell-1)}, b^{(\ell)})$, the per-step speculative decoding latency is
$$T_{\text{step}}(B, \gamma, b; \mathcal{H}) = \sum_{\ell=1}^{L} \left(\tau_{\text{layer}}(B, \gamma, b^{(\ell)}; \mathcal{H}) + \tau_{\text{conv}}(b^{(\ell-1)}, b^{(\ell)})\right) + T_{\text{verify}}(B, \gamma; \mathcal{H}),$$
and the end-to-end token throughput is $\text{TPS}(\Theta, b; B, \mathcal{H}) = \frac{B \cdot \text{AL}(\Theta, b)}{T_{\text{step}}(B, \gamma, b; \mathcal{H})}$.

**Open Problem (`AR1733`)**:
1. **Maximal Fusible Transformation Group**: Characterize the largest matrix subgroup $\mathcal{G}_{\text{fuse}} \subseteq \text{GL}(d, \mathbb{R})$ (strictly generalizing diagonal scaling + orthogonal rotations, e.g., block-invertible / Kronecker-structured / low-rank-plus-orthogonal transforms) that remains algebraically fusible across RMSNorm and SwiGLU layers without runtime overhead, and prove tight upper bounds on the resulting reduction in suffix-decay rate $\max_j (1 - \alpha_j(\Theta, b))$.
2. **Hardware-Aware Mixed-Precision Throughput Optimization**: Given a frozen verifier $p_V$, batch size $B$, and hardware roofline model $\mathcal{H}$, determine the computational complexity and design a provably $(1 - \varepsilon)$-approximate algorithm (e.g., dynamic programming with convexified prefix-product bounds) for jointly optimizing $(\Theta, b) \in \mathcal{G}_{\text{fuse}}^L \times \mathcal{B}^L$ to maximize $\text{TPS}(\Theta, b; B, \mathcal{H})$.
3. **Tree-Structured Verification Generalization**: Extend the prefix-coupled overlap objective from linear chains to $k$-ary speculative verification trees, proving exact conditions under which mixed-precision W4A4/W4A16 draft schedules strictly dominate uniform W4A4 across both memory-bound ($B = 1$) and compute-bound ($B \gg 1$) regimes.

## Known

In speculative decoding with a quantized target model (e.g., W4A4), draft execution becomes a primary latency bottleneck. Quantizing the draft model to W4A4 lowers compute and memory traffic, yet An and Shin [arXiv:2612.46042] identify **quantization-induced suffix decay** on DFlash and DSpark: even under basis-consistent rotation-based post-training quantization (Aligned PTQ), the conditional acceptance gap between a low-bit draft and a 16-bit draft widens toward later draft positions. Their method FLASHLight calibrates the quantization-sensitive interface and selects an independent draft basis via verifier-guided prefix-coupled overlap, reaching 99.0%--100.2% of the 16-bit greedy acceptance length (AL) and 36.2%--36.7% higher mean throughput at batch size 1 on an RTX 4090.

However, FLASHLight restricts transformations to source scaling, clipping, and orthogonal rotations, and fixes uniform W4A4 precision -- where gains over W4A16 GPTQ vary with batch size, hardware backend, and speculative proposal topology (chain vs. tree). Extending this framework to richer zero-overhead fusible linear/block-diagonal transformations and hardware-aware mixed-precision bit-width selection remains explicitly open.

Primary source open-problem statement: "Future work includes richer fusible transformations and hardware-aware precision selection."

## Sources

- [FLASHLight: Preserving Accepted Prefixes in Low-Bit Speculative Decoding (arXiv:2612.46042)](https://arxiv.org/abs/2612.46042)
