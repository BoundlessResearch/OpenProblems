# Fundamental Scaling and Alignment-Barrier Bounds for Closing the Functionality-Security Gap in Autoregressive Code Generation

## Question

Let $\mathcal{M}$ be an autoregressive code-generation model evaluated on a task distribution $\mathcal{D}$ paired with a functional test oracle $F(y) \in \{0,1\}$ and a security property oracle $S(y) \in \{0,1\}$ (such as absence of CWE-117 log injection, CWE-113 HTTP response splitting, or memory/integer safety violations), and define the functionality-security gap $\Delta_{\mathrm{FS}}(\mathcal{M}) = \Pr[F(y)=1] - \Pr[F(y)=1 \wedge S(y)=1]$. A longitudinal evaluation across 32 LLMs from 7 model families on 119 CWEval tasks across 5 languages and 31 CWEs (Santos de Moura et al., arXiv:2610.08240v1) shows that while newer releases improve absolute security, no family closes $\Delta_{\mathrm{FS}}$, and newer flagship releases can even regress on memory and integer weaknesses. Establish a formal theoretical framework answering: (1) under what training-distribution contamination and functional-RLHF reward conditions does $\Delta_{\mathrm{FS}}(\mathcal{M})$ remain bounded away from zero ($\ge c > 0$) even as functional accuracy $\Pr[F(y)=1] \to 1$ and parameter count $P \to \infty$; and (2) tight sample-complexity and static-verifier query bounds for constrained decoding or security-verifiable post-training that provably drive $\Delta_{\mathrm{FS}} \le \epsilon$ across multi-language CWE classes without degrading functional pass rate.

## Known

As LLM code generators are deployed into scientific software pipelines and production infrastructure, closing the gap between functionally passing code and vulnerability-free code is a primary software-engineering bottleneck. Santos de Moura et al. (arXiv:2610.08240v1, Oct 2026) document persistent CWE gaps and regressions across 32 models, leaving formal scaling barriers and provable gap-closing bounds open.

## Sources

- [Newer and Bigger, but Safer? A Longitudinal Study of the Functionality-Security Gap in LLM-Generated Code (arXiv:2610.08240)](https://arxiv.org/abs/2610.08240)
