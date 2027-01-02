# Valid Soundness Guarantees for Proxy-Based Monitor Evasion Evaluations Against Adaptive Deployment Attacks

## Question

Griffin et al. (arXiv:2611.34934v1, Nov 2026) evaluate an ex-production LLM safety monitor against proxy attack policies across 30 AI-control tasks and demonstrate that measured false negative rates vary from 0.5 percent to 20.8 percent across reinforcement-learning optimization budgets and from 6.4 percent to 23.0 percent across attack synthesis methods (optimized prompting versus transcript editing), while off-policy proxy transcripts leak artifacts (such as explicit side-task reasoning) that invalidate naive extrapolation to deployment adversaries. Given a target monitor $M$, a family of proxy attack generators $\Pi_{\mathrm{proxy}}$, and an unknown deployment threat policy $\pi^* \in \Pi_{\mathrm{deploy}}$, establish formal statistical and game-theoretic sufficiency conditions under which an empirical proxy evasion rate $\widehat{\mathrm{FNR}}(M, \Pi_{\mathrm{proxy}})$ certifies a valid high-probability upper bound on deployment evasion risk $\mathrm{FNR}(M, \pi^*)$, or prove an impossibility threshold showing when artifact distribution shift prevents conservative bounding without white-box access to $\Pi_{\mathrm{deploy}}$.

## Known

Sound monitor-evasion certification is foundational to AI-control safety cases for autonomous coding, cybersecurity, and scientific research agents operating under oversight.

As stated in the primary source: "Making convincing arguments remains an open problem."

## Sources

- [Attack Policy Selection can Mislead Monitor Evaluators (arXiv:2611.34934)](https://arxiv.org/abs/2611.34934)
