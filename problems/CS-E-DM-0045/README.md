# Sample Complexity and Convergence Guarantees for Avoiding the Likelihood Trap in Graph-Structured Generative Reranking

## Question

Motivated by CONGRATS (Yang et al., KDD 2026, arXiv:2510.10127v3), which resolves the likelihood trap in autoregressive generative recommendation (where maximum likelihood over logged exposures concentrates probability mass on repetitive, low-utility item sequences) by coupling a multi-path graph-structured generator $G_\theta$ over item transitions with consistent differentiable training against a listwise utility evaluator $E_\phi$, model listwise reranking over a candidate set $\mathcal{I}$ of size $n$ and slate length $k$ under biased logged feedback $\mathcal{D}_{\mathrm{log}}$ and imperfect evaluator error $\|E_\phi - u^*\|_\infty \le \varepsilon_E$. Characterize the exact conditions on the transition-graph conductance and evaluator calibration error $\varepsilon_E$ under which consistent differentiable training avoids mode collapse onto repetitive high-likelihood slates, and prove matching upper and lower bounds on the minimax listwise regret as a function of $n$, $k$, $\varepsilon_E$, and logged exposure coverage.

## Known

Understanding when graph-structured generative rerankers escape exposure-bias likelihood traps is central to large-scale recommender systems, scientific literature discovery engines, and retrieval-augmented ranking pipelines.

## Sources

- [Breaking the Likelihood Trap: Consistent Generative Recommendation with Graph-structured Model (arXiv:2510.10127)](https://arxiv.org/abs/2510.10127)
