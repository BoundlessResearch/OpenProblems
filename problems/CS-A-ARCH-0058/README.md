# Formal Cross-Node Transferability and Pitch-Scaling Invariance Bounds for Program-Compiled Analog IC Layout Synthesis

## Question

Let $\mathcal{N}_s$ (source PDK, e.g., SKY130 planar CMOS) and $\mathcal{N}_t$ (target PDK, e.g., $16\text{-nm}$ FinFET) be two process technology nodes. Each node $\mathcal{N}$ defines a finite set of mask layers $L(\mathcal{N})$, a discrete manufacturing grid $g(\mathcal{N}) > 0$, a FinFET/poly pitch quantization lattice $\Lambda(\mathcal{N})$, and a finite constraint system $\mathcal{R}(\mathcal{N})$ of geometric Design Rule Checks (minimum width, spacing, enclosure, quantized fin count, metal-density window bounds $[\rho_{\min}, \rho_{\max}]$, and FinFET unidirectional routing rules).

Let $\mathcal{P}$ be a space of node-agnostic symbolic layout-intent programs (encoding relative placement graphs, symmetry involutions, and matched-device arrays), and let $C_{\mathcal{N}} : \mathcal{P} \times \mathbb{R}_{>0} \to \mathcal{G}(\mathcal{N})$ be a deterministic compiler mapping an intent program $p \in \mathcal{P}$ and pitch-rescaling factor $\alpha > 0$ to a mask layout $G \in \mathcal{G}(\mathcal{N})$. Let $\text{Pass}_{\mathcal{N}}(G) \in \{0, 1\}$ denote joint DRC + LVS + density + post-layout electrical specification satisfaction on node $\mathcal{N}$.

**Open Problem**:
1. **Zero-Shot Cross-Node Transferability Characterization**: Given a source-valid intent program $p \in \mathcal{P}$ satisfying $\text{Pass}_{\mathcal{N}_s}(C_{\mathcal{N}_s}(p, 1)) = 1$, determine necessary and sufficient structural conditions on the constraint-homomorphism distortion between $\mathcal{R}(\mathcal{N}_s)$ and $\mathcal{R}(\mathcal{N}_t)$ under which there exists a compiler pitch-scaling factor $\alpha > 0$ guaranteeing $\text{Pass}_{\mathcal{N}_t}(C_{\mathcal{N}_t}(p, \alpha)) = 1$, and quantify the irreducible zero-shot failure floor caused by non-uniform scaling (e.g., planar-to-FinFET quantization and local metal-density rules).
2. **Sample Complexity of On-Premise Commercial-Node Adaptation**: Let $\mathcal{F}$ be a class of verifier-guided intent-repair policies fine-tuned on $N_s$ open-node layouts plus $N_t$ confidential commercial-node layouts behind the foundry firewall. Prove tight upper and lower bounds on the minimum commercial-node sample count $N_t(\epsilon, \delta)$ required to raise target-node pass rate from the zero-shot pitch-scaled baseline to $1 - \epsilon$ with probability at least $1 - \delta$ within $k$ verifier-guided repair iterations.

## Known

Confidential foundry Process Design Kits (PDKs) prevent proprietary analog IC layout synthesis from relying on cloud-hosted LLMs, yet a local 27B open-weight model generating raw mask polygons passes $0$ of $20$ SKY130 circuits. Yoshioka (2026, arXiv:2612.03056) introduces `TSUMIKI`, in which an on-premise LLM writes a high-level Python program specifying analog layout intent (symmetry axes, common-centroid arrays, guard rings, relative placement), a deterministic compiler and router emit the GDSII mask layout, and an independent verifier grades DRC, LVS, analog constraints, and post-layout simulation. Fine-tuned on $3,428$ verified SKY130 layouts, a local 27B model solves $155$ of $164$ held-out leaf blocks within four verifier-guided runs (matching closed frontier models at $157$ and $154$) and $12$ of $16$ multi-device subsystems via hierarchical composition.

Remarkably, swapping only the compiler backend transfers the SKY130-trained checkpoint with zero retraining to confidential commercial $65\text{-nm}$ planar CMOS ($18/32 = 56\%$ Calibre DRC+LVS+density pass; $28/32$ LVS) and $16\text{-nm}$ FinFET ($11/32 = 34\%$ pass with $0.35\times$ compiler pitch rescaling). However, why high-level analog floorplanning intent transfers partially across planar-to-FinFET transitions under scalar pitch rescaling -- and what exact geometric/design-rule obstructions cause the remaining $44\%$ to $66\%$ DRC/density failures without commercial-node fine-tuning -- remains mathematically uncharacterized.

Primary source open-problem statement: "This shows that analog floorplanning knowledge transfers from open SKY130 down to 16-nm FinFET once spacing units match the node; dedicated on-premise commercial fine-tuning and controlled commercial-node baseline comparisons remain future work."

## Sources

- [TSUMIKI: Local Open-Weight LLMs for Analog IC Layout Behind the Foundry Firewall (arXiv:2612.03056)](https://arxiv.org/abs/2612.03056)
