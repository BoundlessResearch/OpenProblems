# Minimax Experimental Design and Identifiability Bounds for Separating Epistemic Transfer from Tool-Removal Cost in AI-Assisted Verification

## Question

In AI-assisted human verification protocols, Trattner (arXiv:2608.08882v5, Sep 2026) formalizes two distinct causal estimands comparing an AI interface condition $a \in \mathcal{A}$ (such as answer-first versus evidence-first) against a human-only baseline: the immediate Tool-Removal Cost (TRC, the contrast between assisted and unassisted verification accuracy during exposure) and the delayed Epistemic Transfer Effect (ETE, unassisted accuracy on novel claims after a retention interval $\Delta t$). A key failure mode is verification-on-loan, where an interface yields high immediate assisted performance and high TRC but zero or negative ETE, while participant attrition and repeated-testing learning effects confound naive longitudinal estimators. Derive sharp finite-sample minimax experimental-design and causal-identifiability bounds for jointly estimating $(\mathrm{ETE}, \mathrm{TRC})$ under non-ignorable dropout rate $\eta \in [0, 1)$ and assessment-induced learning drift $\delta$: determine the minimum total sample size $N(\varepsilon, \alpha, \eta, \delta)$ and optimal multi-arm randomization schedule (splitting immediate-removal versus delayed-only cohorts) required to distinguish genuine positive epistemic transfer ($\mathrm{ETE} \ge \tau > 0$) from verification-on-loan ($\mathrm{ETE} \le 0$) with minimax error at most $\alpha$, and characterize the exact identifiability threshold in $(\eta, \delta)$ beyond which point identification of $\mathrm{ETE}$ fails without auxiliary instrumental variables.

## Known

As AI verification assistants are deployed across journalism, medicine, and scientific peer review, measuring whether interfaces build lasting human judgment or induce cognitive deskilling requires statistically airtight longitudinal protocols. Sharp identifiability and sample-complexity limits turn conceptual HCI evaluation frameworks into rigorous experimental designs.

## Sources

- [Epistemic Transfer in AI-Assisted Verification: A Framework and Evaluation Protocol (arXiv:2608.08882)](https://arxiv.org/abs/2608.08882)
