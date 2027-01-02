# Formal Finite-Sample and Minimax Guarantees for Robust State-Constraint Satisfaction in Model-Free Reinforcement Learning under Unknown Disturbances

## Question

Consider a constrained Markov decision process $(X, A, P, r, \gamma)$ with a designated failure set $X_F \subset X$, viable safe region $X_V \subseteq X \setminus X_F$, and unknown bounded test-time action or transition disturbances of magnitude $\eta > 0$. Massiani, von Rohr, Haverbeck, and Trimpe (arXiv:2506.10871v1, ECML-PKDD 2025) prove that penalized unconstrained entropy-regularized RL with temperature $\alpha > 0$ approximates constrained maximum-entropy RL arbitrarily closely and empirically biases policies toward states with more future viable actions, yet leave open general theoretical guarantees for learning robustly safe policies under unknown disturbances. Establish sharp necessary and sufficient conditions on $(\alpha, p, \eta)$ and sample complexity bounds under which a model-free RL algorithm learns a policy $\pi$ that (1) keeps trajectories inside $X_V$ with probability at least $1 - \delta$ (or zero constraint violation) under arbitrary unknown disturbances up to radius $\eta$, and (2) achieves near-optimal discounted return within $\epsilon$ of the best $\eta$-robustly safe policy.

## Known

Closing the gap between empirical reward-shaping heuristics (entropy regularization plus failure penalties) and provable disturbance-robust safety guarantees is central to deploying model-free RL in safety-critical control, robotics, and autonomous physical systems.

As stated in the primary source: "Despite the many recent advances in reinforcement learning (RL), the question of learning policies that robustly satisfy state constraints under unknown disturbances remains open."

## Sources

- [Viability of Future Actions: Robust Safety in Reinforcement Learning via Entropy Regularization (arXiv:2506.10871)](https://arxiv.org/abs/2506.10871)
