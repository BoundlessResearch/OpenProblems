# Strict 2n - 4 Length Lower Bound for Distributed Epistemic Gossip Protocols

## Question

Consider $n \ge 4$ agents, each initially knowing only its own secret. A **distributed epistemic gossip protocol** assigns to each agent $a$ a finite set of guarded rules $\psi \to ab$ ($b \neq a$), where each guard $\psi \in \mathcal{L}_a$ uses only atomic secret predicates $F_a b$ and non-nested epistemic modalities $K_a \varphi$ ($\varphi \in \mathcal{L}_p$, allowing $F_b c$ inside $K_a$) evaluated under asynchronous call-sequence indistinguishability $\sim_a$ (agents are unaware of calls not involving them). A protocol is **correct** if every execution terminates and every maximal (terminal) execution leaves all agents as experts (knowing all $n$ secrets).

Problem 6 of Apt and Wojtczak (`arXiv:1907.09097v1`, Section 7):

> **Prove that the lower bound $2n - 4$ cannot be achieved for the gossip protocols. In other words, prove that every correct gossip protocol for $n \ge 4$ agents generates computations of length $> 2n - 4$.**

## Known

- **Optimal centralized bound ($2n - 4$)**: For centralized gossiping (the classical telephone problem, $n \ge 4$), $2n - 4$ calls are both necessary and sufficient to distribute all secrets to every agent.
- **Solved case $n = 4$**: In `arXiv:1907.09097v1` (Section 7, Theorem `thm:priv3`), Apt and Wojtczak proved that for $n = 4$ agents, every correct distributed epistemic gossip protocol generates computations of length strictly greater than $2(4) - 4 = 4$.
- **Propositional vs. general epistemic protocols**: Livesey and Wojtczak (FCT 2021; Livesey PhD thesis 2023) resolved the propositional fragment (Problems 5 and 7 of Apt–Wojtczak), proving a tight $2n - 2$ bound when guards are purely propositional ($\mathcal{L}_p$), while the general epistemic lower bound $> 2n - 4$ for $n \ge 5$ (and related variants in van Ditmarsch, Gattinger, and Ramezanian `arXiv:2011.13203v3`, Williams `arXiv:2506.17804v1`, and Cignarale et al. `arXiv:2605.05801v1`) remains open through December 2026.

In the primary source ([arXiv:1907.09097](https://arxiv.org/abs/1907.09097)), the authors state verbatim: "However, several, often deceptively simple, questions about this logic and the corresponding gossip protocols remain open."

## Sources

- Krzysztof R. Apt and Dominik Wojtczak, *Open Problems in a Logic of Gossips*, TARK 2019 (EPTCS 297) / [`arXiv:1907.09097v1`](https://arxiv.org/abs/1907.09097) (July 2019; Section 7, Problem 6).
- Hans van Ditmarsch, Malvin Gattinger, and Rahim Ramezanian, *Everyone Knows that Everyone Knows: Gossip Protocols for Super Experts*, [`arXiv:2011.13203v3`](https://arxiv.org/abs/2011.13203) (December 2022).
- Kada Williams, *Greedy Gossiping*, [`arXiv:2506.17804v1`](https://arxiv.org/abs/2506.17804) (June 2025).
- Giorgio Cignarale, Hans van Ditmarsch, Stephan Felber, Malvin Gattinger, Hugo Rincon Galeana, and Vaishnavi Sundararajan, *Self-Correcting Gossip Protocols*, [`arXiv:2605.05801v1`](https://arxiv.org/abs/2605.05801) (May 2026).
