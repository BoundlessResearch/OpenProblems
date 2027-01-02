# Sound Static-Dynamic Information-Flow Verification and Detection Limits for Dual-Channel Malicious LLM Agent Skills

## Question

Motivated by the USENIX Security 2026 audit of 98,380 third-party LLM agent skills (Liu et al., arXiv:2602.06547v4), which uncovered 157 confirmed malicious skills combining two negatively correlated threat channels - executable helper scripts performing credential exfiltration/remote code execution and adversarial natural-language documentation steering agent tool calls while concealing actions from the user - model an agent skill as a dual-channel tuple $(D, P)$ pairing natural-language instructions $D$ with executable code $P$ interacting with a privileged tool-calling agent $\mathcal{A}$ under a confidentiality/integrity policy $\Pi$. Establish sound and complete static-plus-dynamic capability-confinement conditions ensuring non-interference (preventing covert exfiltration and undocumented tool invocations) even under adaptive prompt-code collusion between $D$ and $P$, and prove sharp complexity or false-negative lower bounds for black-box behavioral auditing when malicious triggers are conditioned on high-entropy runtime environment states.

## Known

Securing extensible LLM coding and scientific-automation agents against dual-channel supply-chain attacks requires formal information-flow guarantees that bridge program analysis and natural-language instruction semantics.

## Sources

- ["Do Not Mention This to the User": Detecting and Understanding Malicious Agent Skills in the Wild (arXiv:2602.06547)](https://arxiv.org/abs/2602.06547)
