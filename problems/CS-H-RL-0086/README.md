# Minimax Sample Complexity of Online Episodic and Function-Approximation Multi-Objective Reinforcement Learning

## Question

Wang (arXiv:2611.05562v1, Nov 2026) establishes the constant-confidence minimax sample complexity $\widetilde{\Theta}\!\left(\frac{SAH^3}{\varepsilon^2} \min\{S, \log(em)\}\right)$ for multi-objective reinforcement learning in finite discounted MDPs ($S$ states, $A$ actions, $m$ known rewards in $[0,1]$, effective horizon $H = (1 - \gamma)^{-1}$) under a generative model for $\varepsilon$-optimal policies simultaneously across all convex combinations of the $m$ rewards. Extend this sharp minimax characterization beyond tabular generative models: (1) establish the minimax sample complexity for online episodic multi-objective RL without simulator resets (both known and unknown rewards) over the full preference simplex $\Delta_m$, determining whether the $\min\{S, \log(em)\}$ transition persists under exploration; and (2) determine the sharp minimax dependence on feature dimension $d$, horizon $H$, and objective count $m$ in linear MDPs with simultaneous Pareto-front guarantees.

## Known

Multi-objective reinforcement learning underpins scientific design tasks, such as molecular optimization, plasma control, and battery management, where agents must navigate competing physical objectives online without simulator resets.

## Sources

- [Near-Minimax Sample Complexity for Multi-Objective Reinforcement Learning under Generative Models (arXiv:2611.05562)](https://arxiv.org/abs/2611.05562)
