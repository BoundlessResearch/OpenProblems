# FPTAS for Ferromagnetic Two-Spin Partition Functions up to the Critical Threshold lambda_c

## Question

For a simple undirected graph $G = (V, E)$ and positive parameters $\beta, \gamma, \lambda > 0$ with $\beta \ge \gamma$ and $\beta \gamma > 1$ (the ferromagnetic two-spin regime), the two-spin partition function is
$$Z_{\mathrm{spin}}(G; \beta, \gamma, \lambda) = \sum_{\sigma : V \to \{0, 1\}} \beta^{m_0(\sigma)} \gamma^{m_1(\sigma)} \lambda^{n_1(\sigma)},$$
where $m_0(\sigma)$ is the number of $(0, 0)$ edges, $m_1(\sigma)$ is the number of $(1, 1)$ edges, and $n_1(\sigma)$ is the number of vertices assigned spin $1$.

Conjecture 1 of Guo, Liu, and Lu (`arXiv:1907.06156v1`, citing `[GL18]`): Let $\beta, \gamma, \lambda > 0$ satisfy $\beta \ge \gamma$ and $\beta \gamma > 1$. If $\lambda \le \lambda_c := (\beta / \gamma)^{d_c}$ where $d_c := \sqrt{\beta\gamma} / (\sqrt{\beta\gamma} - 1)$, does there exist a fully polynomial-time approximation scheme (FPTAS) for $Z_{\mathrm{spin}}(G; \beta, \gamma, \lambda)$ on arbitrary graphs $G$?

## Known

- **Symmetric Ising model ($\beta = \gamma$)**: Jerrum and Sinclair (1993) gave an FPRAS for the ferromagnetic Ising partition function for all $\lambda > 0$; Goldberg, Jerrum, and Paterson (2003) and Liu, Lu, and Zhang (2014) extended MCMC-based efficient approximation to general asymmetric ferromagnetic two-spin systems when $0 < \lambda \le \beta / \gamma$.
- **Correlation decay and zero-free regimes**: Guo and Lu (2018) formulated Conjecture 1 and proved it for all cases with $\gamma \le 1$. In `arXiv:1907.06156v1` (July 2019), Guo, Liu, and Lu obtained an FPTAS via Barvinok's polynomial-interpolation method and Lee–Yang zero-free regions for $\lambda < \lambda_c'$ under relaxed parameter ranges beyond $\gamma \le 1$, though not reaching the full conjectured threshold $\lambda_c = (\beta/\gamma)^{d_c}$ for general $\gamma > 1$.
- **Recent progress (2024–2026)**: Shao and Ye (`arXiv:2401.09317v4`, updated July 2026) developed a unified zero-freeness framework establishing strong spatial mixing for general 2-spin systems, but a deterministic FPTAS across the full ferromagnetic parameter range $\beta \ge \gamma > 1$ up to $\lambda \le \lambda_c$ remains open through December 2026.

In the primary source ([arXiv:1907.06156](https://arxiv.org/abs/1907.06156)), the authors state verbatim: "We study zeros of the partition functions of ferromagnetic 2-state spin systems in terms of the external field, and obtain new zero-free regions of these systems via a refinement of Asano's and Ruelle's contraction method."

## Sources

- Heng Guo, Jingcheng Liu, and Pinyan Lu, *Zeros of ferromagnetic 2-spin systems*, [`arXiv:1907.06156v1`](https://arxiv.org/abs/1907.06156) (July 2019; Section 1, Conjecture 1).
- Shuai Shao and Xiaowei Ye, *Strong Spatial Mixing for General 2-Spin Systems: A Unified Approach from Zero-Freeness*, [`arXiv:2401.09317v4`](https://arxiv.org/abs/2401.09317) (July 2026).
