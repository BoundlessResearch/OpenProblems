# Does n >= d(k - 1) + 1 Characterize Accuracy in the Discrete Multiple Caching Game?

## Question

In the discrete *Multiple Caching Game* with parameters $(n, d, k)$ (Jánosik, Miklós, Simon, and Zólomy `arXiv:2310.13777v2`), the hider initially distributes $d$ indistinguishable treasures among $n$ boxes (allowing multiple treasures in one box). In each of $d$ rounds, the searcher queries at most $k$ boxes; if any queried box holds a remaining treasure, the hider adversarially chooses one such treasure to reveal and remove, and otherwise the searcher loses immediately. The searcher wins if all $d$ treasures are found. Let $v_M(n, d, k)$ denote the minimax winning probability of the searcher, and $v_A(n, d, k)$ that of the continuous Alpern Caching Game.

A triplet $(n, d, k)$ is *accurate* if
$$v_M(n, d, k) = v_A(n, d, k) = \frac{k^d}{\binom{n + d - 1}{d}},$$
which for integers $n, d, k \ge 1$ is equivalent (via Theorems 2.5 and 2.7, $v_M \le v_A \le k^d/\binom{n+d-1}{d}$) to $v_M(n, d, k) = k^d / \binom{n + d - 1}{d}$.

Is every integer triplet $(n, d, k)$ with $n \ge d(k - 1) + 1$ accurate?

> "Conjecture 1.5. If $n, d, k$ are integers, and $n \ge d(k-1)+1$, then $(n, d, k)$ is accurate. In Remark 3.4, we show that this bound is the lowest possible."
> — Áron Jánosik, Csenge Miklós, Dániel G. Simon, and Kristóf Zólomy, *Caching and Accumulation Games* (`arXiv:2310.13777v2`, Section 1, Aug 2025).

The formalization in [DB983.lean](../../Boundless/Problems/Curated/DB983.lean) models queries [`Query`](../../Boundless/Problems/Curated/DB983.lean#L41) and treasure multisets [`BoxCounts`](../../Boundless/Problems/Curated/DB983.lean#L45), adaptive pure searcher trees [`PureSearcher`](../../Boundless/Problems/Curated/DB983.lean#L92) and adversary-revealer pure hider strategies [`PureHider`](../../Boundless/Problems/Curated/DB983.lean#L128), minimax game value [`multipleCachingValue`](../../Boundless/Problems/Curated/DB983.lean#L151), Conjecture 1.5 [`MultipleCachingAccuracyConjecture`](../../Boundless/Problems/Curated/DB983.lean#L162), and an exact equilibrium proof [`sanity_n2_d1_k1`](../../Boundless/Problems/Curated/DB983.lean#L184) confirming $v_M(2, 1, 1) = 1/2$.

## Known

From the source abstract (arXiv:2310.13777):

> "We investigate a discrete search game called the Multiple Caching Game where the searcher's aim is to find all of a set of $d$ treasures hidden in $n$ locations."


- Pálvölgyi established the upper bound $v_M(n, d, k) \le k^d / \binom{n+d-1}{d}$ and proved accuracy for sufficiently large $n$ relative to $(d, k)$, sharpening Csóka's conjecture threshold $n \ge dk$.
- Jánosik, Miklós, Simon, and Zólomy (`arXiv:2310.13777v2`) disproved Pálvölgyi's claim on $(4, 3, 2)$ by attaining $v_M(4, 3, 2) = 2/5$, proved Conjecture 1.5 for $d \in \{2, 3\}$ and all $n \ge d(k - 1) + 1$ (Theorems 3.5 and 3.6) plus $(5, 4, 2)$, $(9, 4, 3)$, $(13, 4, 4)$, and $(6, 5, 2)$, and showed in Remark 3.4 that $n \ge d(k - 1) + 1$ is tight whenever monotonicity in $d$ applies.
- Whether $(n, d, k)$ is accurate for all $d \ge 4$ and all $n \ge d(k - 1) + 1$ remains open.

## Sources

- Áron Jánosik, Csenge Miklós, Dániel G. Simon, and Kristóf Zólomy, *Caching and Accumulation Games*, `arXiv:2310.13777v2` [math.OC], Aug 2025, https://arxiv.org/abs/2310.13777.
