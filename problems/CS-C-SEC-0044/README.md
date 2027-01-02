# Minimax Hypothesis-Testing Bounds for Auditor-Assisted Verification of Fine-Grained Hosted LLM Deployment Variants under Adaptive Spoofing

## Question

Let $\Theta = \{\theta_0, \theta_1, \dots, \theta_M\}$ be a family of hosted LLM deployment configurations, where $\theta_0$ is the claimed reference deployment and $\theta_j$ ($j \ge 1$) is a fine-grained substituted deployment variant whose next-token conditional distribution satisfies a bounded divergence constraint
$$\mathbb{E}_{x \sim \mathcal{D}} \bigl[ D_{\text{KL}}\bigl(P_{\theta_0}(\cdot \mid x) \,\|\, P_{\theta_j}(\cdot \mid x)\bigr) \bigr] \le \delta,$$
for small $\delta > 0$ (modeling silent weight quantization, KV-cache compression, or speculative decoding).

During enrollment, an auditor generates a secret verification key $k \in \mathcal{K}$ and embeds a quality-preserving audit mechanism (constraining task-facing utility degradation by $\eta \ge 0$). At audit time, the auditor issues $n$ black-box queries $x_1, \dots, x_n$ and observes paired multimodal audit channels:
1. Released text/summary tokens $Y_i \in V^{\star}$, possibly passed through an adaptive provider rewriting/spoofing channel $\mathcal{W}_i$ with distortion budget $d(Y_i, \tilde{Y}_i) \le \rho$, and
2. Auxiliary non-text side-channel signals $Z_i \in \mathbb{R}^d$ (such as per-token inter-arrival timing profiles, log-probability truncation patterns, or floating-point rounding residuals).

An audit test $\phi_n(k, \{(x_i, \tilde{Y}_i, Z_i)\}_{i=1}^n) \in \{0, 1\}$ achieves $(\alpha, \beta)$-verification against a family of adaptive spoofers $\mathcal{S}_{\rho}$ if its false-alarm rate under $\theta_0$ is at most $\alpha$ and its missed-detection rate under every fine-grained substitute $\theta_j$ and spoofer $\mathcal{W} \in \mathcal{S}_{\rho}$ is at most $\beta$.

**Open Problem (SC2174):**
1. **Minimax Sample Complexity for Fine-Grained Variants**: Establish tight minimax lower and upper bounds on the number of audit queries $n^{\star}(\delta, \eta, \rho, \alpha, \beta)$ required to distinguish $\theta_0$ from a $\delta$-close fine-grained deployment variant $\theta_j$ under quality budget $\eta$ and adaptive rewriting budget $\rho$, separating text-only summary channels from joint text-plus-timing/numerical audit channels.
2. **Adaptive-Spoofing Impossibility Threshold**: Characterize the exact critical rewriting/spoofing budget $\rho_{\text{crit}}(\delta, \eta)$ beyond which no keyed text-only summary-channel verifier can achieve non-trivial detection power ($\alpha + \beta < 1$), and determine what minimal verifiable non-text side-channel signal $Z_i$ breaks this impossibility barrier.

## Known

Hosted Large Language Model (LLM) APIs expose model identity (such as flagship model family, precision, or reasoning tier) as a commercial claim, yet external clients and auditors cannot inspect the server's runtime weights, routing decisions, or quantization settings. Zhang et al. (2026) introduce SUMMARK, an auditor-assisted verification regime in which a trusted auditor enrolls claimed model identities before deployment via keyed summary-channel watermarks (lightweight summary adapters and identity-specific vocabulary carriers) and verifies identity at audit time solely from released outputs.

While SUMMARK achieves high detection accuracy against coarse model-family substitution and tolerates bounded post-processing, Zhang et al. observe sharp fundamental boundaries: fine-grained deployment substitutions (such as silent quantization from FP16 to INT4, speculative-decoding draft substitution, or minor pruning) and adaptive providers that rewrite or spoof summary outputs remain difficult to distinguish from text alone. The authors explicitly leave richer non-text audit signals and stronger robustness for fine-grained deployment variants as open problems.

The exact verbatim quote appears in the Conclusion of Zhang et al. (arXiv:2610.25982, NeurIPS 2026, 2026-10-19) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper evaluates text-only summary watermarking and explicitly leaves richer non-text audit signals and robust verification of fine-grained deployment variants open.

Primary source open-problem statement: "Future work includes richer audit signals beyond text and stronger robustness for fine-grained deployment variants."

## Sources

- [Auditor-Assisted Summary-Channel Verification for Hosted LLM Identity Substitution (arXiv:2610.25982)](https://arxiv.org/abs/2610.25982)
