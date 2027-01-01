# Query-Agnostic Corpus-Poisoning Lower Bounds and Adaptive Gray-Box Defense Limits Against Prefill-Induced Inference-Cost Attacks in Reasoning RAG

## Question

Let $\mathcal{Q}$ be a distribution over reasoning queries, $\mathcal{D}_0$ a clean retrieval corpus of $N \ge 1$ passages, $\mathcal{R}_k(q, \mathcal{D})$ a top-$k$ retriever ($k \ge 1$), and $\mathcal{T}$ a family of prompt-layout templates (mapping $(q, \mathcal{R}_k(q, \mathcal{D}))$ to a prefill token sequence $x$). Let $f_{\mathrm{pre}}(x) \in \mathbb{R}^d$ denote the reasoning model's prefill hidden representation and $L(x) \in \mathbb{N}_{\ge 1}$ denote the realized decoding token length.

An adversary may inject at most $m \in \{1, \dots, N\}$ query-agnostic poisoned passages $P_{\mathrm{adv}} = \{p_1, \dots, p_m\}$ into $\mathcal{D} = \mathcal{D}_0 \cup P_{\mathrm{adv}}$ (without knowing the future test query $q \sim \mathcal{Q}$ or the deployed layout $\tau \in \mathcal{T}$), subject to a stealth constraint $\mathrm{Perp}(p_j) \le \tau_{\mathrm{ppl}}$ and retrieval-rank condition. A prefill-only defense monitor $M : \mathbb{R}^d \to [0, 1]$ flags or attenuates inputs before decoding begins with benign false-positive rate $\mathrm{FPR}(M) \le \alpha \in (0, 1)$.

**Open Problem.**
1. **Query-Agnostic Prefill Amplification Scaling:** Characterize the maximum achievable expected decoding-length amplification ratio
   $$
   \Gamma^*(m; \mathcal{Q}, \mathcal{T}) := \sup_{|P_{\mathrm{adv}}| \le m} \inf_{\tau \in \mathcal{T}} \frac{\mathbb{E}_{q \sim \mathcal{Q}}[L(\tau(q, \mathcal{R}_k(q, \mathcal{D}_0 \cup P_{\mathrm{adv}})))]}{\mathbb{E}_{q \sim \mathcal{Q}}[L(\tau(q, \mathcal{R}_k(q, \mathcal{D}_0)))]}
   $$
   using strictly prefill-only activation objectives, and determine the exact threshold $m^*(\varepsilon)$ at which query-agnostic transfer across distinct prompt layouts $\mathcal{T}$ becomes provably bounded by $1 + o(1)$.
2. **Fundamental Limits of Prefill-Only Defenses Against Adaptive Gray-Box Attackers:** Prove or refute whether there exists a prefill-only monitor $M(f_{\mathrm{pre}}(x))$ (with $\mathrm{FPR}(M) \le \alpha$ and $O(1)$ prefill overhead) that caps the worst-case decoding amplification of any gray-box adaptive adversary (with query access to $M$) below a constant factor $C(\alpha)$, or establish an information-theoretic lower bound showing that hidden-state orthogonalization allows adaptive adversaries to evade any fixed linear/subspace CIH monitor.

## Known

Reasoning-enabled Retrieval-Augmented Generation (RAG) systems face an availability threat in which an adversary injects a single stealthy poisoned passage $p_{\mathrm{adv}}$ into the retrieval corpus to induce excessively long chains of thought (CoT) during decoding. Liu et al. (2026) show that two nearly orthogonal Conflict-Induced Hesitation (CIH) directions can be extracted directly from prefill activations of a proxy model, enabling prefill-only attack optimization (`HARP`) that accelerates covert attack training by $5.69\times$ over decode-in-the-loop RL, while their prefill-based defense (`CIH-SHIELD`) mitigates only $5.6\%$-$10.4\%$ of covert RL excess cost.

Critically, Liu et al. optimize poisoned passages per query under fixed numbered-passage prompt templates, leaving open both (i) the mathematical feasibility and minimum corpus-injection budget for **query-agnostic** prefill-optimized poisoning across arbitrary prompt layouts, and (ii) whether any prefill-only defense monitor $M(q, D)$ can guarantee bounded worst-case decoding-length amplification against an adaptive gray-box attacker optimizing directly against $M(q, D)$.

- **Offense-Defense Subspace Asymmetry:** Because reasoning-length hesitation can be triggered along multiple non-aligned internal directions beyond the top-2 CIH subspace, a fixed low-rank prefill filter leaves high-dimensional nullspace directions exploitable by adaptive attackers.
- **Degenerate Guards:** Require $N \ge 1$, $k \ge 1$, $m \ge 1$, $\mathbb{E}[L_{\mathrm{clean}}] \ge 1$, and $\alpha \in (0, 1)$ so amplification ratios and FPR constraints are strictly well-defined.

Primary source open-problem statement: "Extending prefill-reward optimization to query-agnostic corpus poisoning, and testing transfer across substantially different prompt layouts beyond standard numbered-passage templates, remain important directions for future work."

## Sources

- [Prefill-Only Inference-Cost Attacks and Defenses in Reasoning RAG via Conflict-Induced Hesitation (arXiv:2612.50090)](https://arxiv.org/abs/2612.50090)
