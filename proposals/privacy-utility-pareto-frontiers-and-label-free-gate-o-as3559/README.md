# Privacy-Utility Pareto Frontiers and Label-Free Gate Optimality for Community-Grounded Cold-Start LLM Personalization

## Question

Consider a cold-start LLM personalization mechanism (such as Community-Grounded Memory, arXiv:2612.36431v1) that maps observable first-contact user attributes $a \in \mathcal{A}$ to a compressed natural-language prior memory $m(a)$ of at most $L$ tokens, learned from a decoupled reference community dataset $D_{\mathrm{comm}}$ subject to a formal group-privacy floor (such as minimum cohort size $k$ or $(\varepsilon, \delta)$-group differential privacy) and controlled by a label-free gating rule $g(a, q) \in \{0, 1\}$ deciding whether to inject $m(a)$ for first-turn query $q$. Establish: (1) tight privacy-utility-compression Pareto bounds quantifying the maximum achievable first-turn personalization gain as a function of the group-privacy parameter $(k, \varepsilon, \delta)$, attribute-opinion mutual information $I(A; Y)$, and token budget $L$; and (2) necessary and sufficient statistical conditions under which a label-free heuristic gate $g(a, q)$ provably avoids negative personalization transfer (stereotyping harm) on out-of-distribution cold-start subpopulations.

## Known

Personalizing LLM assistants on a user's first interaction without historical logs requires balancing population-level priors against group privacy and stereotyping risks. Liu et al. (arXiv:2612.36431v1, Dec 2026) show 93% offline judge preference for Community-Grounded Memory behind a group-privacy floor, leaving tight privacy-utility Pareto frontiers and label-free gating guarantees open.

## Sources

- [Community-Grounded Memory: Cold-Start Personalization for LLM Assistants from User Attributes (arXiv:2612.36431)](https://arxiv.org/abs/2612.36431)
