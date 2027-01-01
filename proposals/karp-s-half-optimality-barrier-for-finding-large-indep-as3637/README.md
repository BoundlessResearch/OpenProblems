# Karp's Half-Optimality Barrier for Finding Large Independent Sets in Erdos-Renyi Random Graphs

## Question

Let $G \sim G(n, p)$ be an Erdos-Renyi random graph on $n$ vertices with constant edge probability $p \in (0, 1)$, and set $b = 1/(1 - p)$. With high probability as $n \to \infty$, the independence number satisfies $\alpha(G) = (2 + o(1)) \log_b n$, whereas the sequential online greedy algorithm finds an independent set of size $(1 + o(1)) \log_b n$. In 1976, Richard Karp challenged whether there exists a polynomial-time algorithm that finds an independent set of size at least $(1 + \varepsilon) \log_b n$ with high probability for some fixed constant $\varepsilon > 0$. Gamarnik, Kizildag, and Warnke (arXiv:2504.11450v2) prove via a temporal Overlap Gap Property that a broad class of online algorithms (including Karp's greedy algorithm and bounded look-ahead extensions) fails to surpass $(1 + \varepsilon) \log_b n$ with high probability. Either construct a polynomial-time (deterministic or randomized) algorithm that finds an independent set of size at least $(1 + \varepsilon) \log_b n$ in $G(n, p)$ with high probability for some constant $\varepsilon > 0$, or establish rigorous average-case computational hardness (under standard complexity assumptions) showing no polynomial-time algorithm beats the half-optimality threshold $\log_b n$.

## Known

Karp's 1976 independent-set challenge is one of the central open problems in average-case complexity, random graph optimization, and statistical-to-computational gaps. Gamarnik, Kizildag, and Warnke (arXiv:2504.11450v2) confirm that decades later it remains open and establish tight online-algorithm hardness at the $(1 + \varepsilon) \log_b n$ barrier.

As stated in the primary source: "In his seminal 1976 paper, Karp challenged to either improve this guarantee or establish its hardness."

## Sources

- [Optimal Hardness of Online Algorithms for Large Independent Sets (arXiv:2504.11450)](https://arxiv.org/abs/2504.11450)
