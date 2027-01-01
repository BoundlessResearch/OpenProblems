# Minimax Multi-Subject Inference-Risk Auditing and Adaptive-Obfuscator Evasion Bounds for Sparse-Autoencoder Text Privacy Auditors

## Question

Let $x \in \Sigma^*$ be a document referencing $M \ge 2$ distinct individuals $\{1, \dots, M\}$ with ground-truth sensitive attribute vectors $(s_1, \dots, s_M) \in \mathcal{S}_1 \times \dots \times \mathcal{S}_M$, and let $\tilde{x} = \mathcal{O}(x)$ be an obfuscated release produced by a text obfuscator $\mathcal{O}$. Let $\Phi : \Sigma^* \to \mathbb{R}_{\ge 0}^D$ denote a sparse-autoencoder representation mapping text spans to sparse latent feature activations ($\|\Phi(x)\|_0 \le k \ll D$), and let an interpretable privacy auditor $\mathcal{A}(\tilde{x}; \Phi)$ output a vector of per-subject risk scores $\hat{r}(\tilde{x}) = (\hat{r}_1(\tilde{x}), \dots, \hat{r}_M(\tilde{x})) \in [0, 1]^M$ together with attributed span sets $\{U_i(\tilde{x})\}_{i=1}^M$.

Against an LLM attribute-inference adversary $\mathcal{B}$ achieving true per-subject inference advantage $R_i(\tilde{x}) = \Pr[\mathcal{B}(\tilde{x}, i) = s_i] - \max_{s \in \mathcal{S}_i} \Pr[s_i = s]$, define the worst-case multi-subject calibration and localization error
$$\mathcal{E}_{\max}(\mathcal{A}, \mathcal{O}) = \max_{i \in \{1, \dots, M\}} \left| \hat{r}_i(\tilde{x}) - R_i(\tilde{x}) \right|.$$

**Open Questions:**
1. **Minimax Multi-Subject Risk-Tracking Complexity Under Cross-Subject Entanglement:** When a document contains $M \ge 2$ interacting subjects whose sensitive attributes are correlated through shared relational spans (so masking subject $i$'s direct mentions leaves indirect relational leakage for subject $j$), characterize the tight sample complexity and SAE dictionary width $D^*(M, k, \varepsilon, \delta)$ required for an interpretable SAE auditor to simultaneously achieve $\mathcal{E}_{\max}(\mathcal{A}, \mathcal{O}) \le \varepsilon$ with probability at least $1 - \delta$ across *all* $M$ subjects (including worst-case minority/secondary subjects).
2. **Adaptive Feature-Suppression Evasion Bounds:** Suppose an adaptive obfuscator $\mathcal{O}_{\mathrm{adv}}$ knows the auditor's selected SAE feature subset $\mathcal{F}_{\mathrm{aud}} \subseteq \{1, \dots, D\}$ and optimizes $\tilde{x}$ to minimize $\max_{f \in \mathcal{F}_{\mathrm{aud}}} \Phi_f(\tilde{x})$ while keeping true LLM inference risk $R_i(\tilde{x}) \ge \tau$. Prove a tight lower bound on the evasion gap $R_i(\tilde{x}) - \hat{r}_i(\tilde{x})$ as a function of feature-dictionary redundancy (mutual coherence $\mu(\Phi)$) and determine whether randomized multi-SAE ensemble auditing provably closes this adaptive evasion gap.

## Known

Pre-release auditing of obfuscated unstructured text (such as clinical notes, industrial logs, or multi-party transcripts) aims to quantify residual inference-time privacy leakage against LLM adversaries before public release. In *PrivSpec* (arXiv:2612.48374), Zhang et al. use pretrained sparse autoencoders (SAEs) to localize semantic concepts and text spans driving residual leakage across open-vocabulary secrets and unseen obfuscators.

However, real documents routinely mention $M \ge 2$ distinct individuals (e.g., patients, family members, clinicians, or co-workers) whose attributes are entangled through relational context and cross-references: redacting or obfuscating spans associated with subject $i$ can preserve or inadvertently amplify relational inference clues about subject $j$. Furthermore, an adaptive obfuscator aware of the auditor's selected SAE feature set $\mathcal{F}_{\mathrm{aud}}$ can suppress those specific latent activations while leaving alternative semantic clues intact for a downstream LLM inference attacker. As the authors explicitly state in Section 6.2 (Future Work):
> "Multi-subject redaction also warrants tests that track inference risk for every person mentioned in a document."

- **Primary Source Confirmation**: arXiv:2612.48374 (2026-12-30) evaluates single-subject passive inference auditing on SynthPAI, TAB, and SPIA and explicitly identifies multi-subject per-person inference-risk tracking and adaptive feature-evasion robustness as open future work in Section 6.2.
- **Openness Check (through 2026-12-31)**: Prior text-anonymization and PII-redaction audits focus on single-entity token recall or black-box LLM judges without formal multi-subject entanglement bounds or SAE feature-coherence evasion guarantees.

## Sources

- [PrivSpec: Interpretable Privacy Auditing of Text Obfuscation via Sparse Autoencoders (arXiv:2612.48374)](https://arxiv.org/abs/2612.48374)
