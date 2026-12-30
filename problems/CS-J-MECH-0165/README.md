# Constant Average Distortion in Impartial Culture Electorates with Few Cardinal Queries per Agent

## Question
In the stochastic impartial-culture voting model where $n$ agents draw i.i.d. nonnegative real valuations for $m$ alternatives from a common probability distribution $F$ (and break ties among equal-value alternatives uniformly at random to form strict rankings), is constant average distortion achievable using a small number of cardinal value queries per agent for general probability distributions $F$?

## Known
Caragiannis and Fehrs (WINE 2024 / arXiv:2307.07350v4) show that without queries every (possibly randomized) voting rule has $\Omega(m)$ average distortion even for binary distributions, whereas a deterministic 1-query-per-agent mechanism (`Mean`) achieves constant average distortion (at most $27$) for all binary distributions. For general distributions $F$ on $\mathbb{R}_{\ge 0}$ with finite mean $\mu$ and variance $\sigma^2$ (given $F$ as part of the input), their randomized 1-query mechanism (`RtMean`) achieves average distortion $O(\log m + \log(\sigma^2 / \mu^2))$, leaving open whether constant average distortion can be obtained with a small number of queries per agent for general distributions—including heavy-tailed, Gamma, or Beta distributions where $\sigma/\mu$ is unbounded—and whether prior knowledge of $F$ can be eliminated (Section 7).

In the primary source ([arXiv:2307.07350](https://arxiv.org/abs/2307.07350)), the authors state verbatim: "{\em Distortion} is a well-established notion for quantifying the loss of social welfare that may occur in voting."

## Sources
- Ioannis Caragiannis and Karl Fehrs, *Beyond the worst case: Distortion in impartial culture electorates*, arXiv:2307.07350v4 / WINE 2024, Section 7 (`https://arxiv.org/abs/2307.07350`).
