# Minimax Regret of Exactly Truthful Incentive-Compatible Bandit Algorithms with Strategic Experts

## Question

Consider the strategic prediction-with-expert-advice game with $K$ reputation-seeking experts under bandit feedback over $T$ rounds with binary outcomes, where in each round $t$ each expert $i$ holds a private belief $p_{i,t} \\in [0,1]$, submits a report $r_{i,t} \\in [0,1]$ to maximize their expected future selection probability (reputation), and the learner selects one expert according to distribution $w_t$ and observes only the realized loss of the chosen expert. An algorithm is exactly incentive-compatible (IC) if truthful reporting $r_{i,t} = p_{i,t}$ is a dominant strategy for every expert in every round. Mortazavi, Lin, and Mehta (arXiv:2404.05155v1, AISTATS 2024) prove that the natural wagering-based bandit algorithm WSU-UX suffers a worst-case regret lower bound of $\\Omega(T^{2/3})$ against the best truthful expert, leaving open the fundamental minimax price of exact truthfulness. Either construct a new exactly IC bandit algorithm achieving $\tilde{O}(\\sqrt{KT})$ (or $O(\\sqrt{T})$) worst-case regret against the best expert, or prove an algorithm-independent information-theoretic lower bound $\\Omega(T^{2/3})$ showing that exact incentive compatibility strictly separates strategic bandit learning from the classical $O(\\sqrt{T})$ honest-bandit minimax rate.

## Known

Incentive-compatible online aggregation is central to scientific forecasting tournaments, decentralized peer prediction, and multi-agent AI evaluation where forecasters optimize reputation. Mortazavi et al. (arXiv:2404.05155v1, AISTATS 2024) establish an $\\Omega(T^{2/3})$ regret lower bound for WSU-UX, leaving open whether any alternative exactly IC bandit algorithm can achieve $O(\\sqrt{T})$ regret.

As stated in the primary source: "Left open is the possibility that a different IC algorithm obtains O(\sqrt{T}) regret."

## Sources

- [On the price of exact truthfulness in incentive-compatible online learning with bandit feedback: A regret lower bound for WSU-UX (arXiv:2404.05155)](https://arxiv.org/abs/2404.05155)
