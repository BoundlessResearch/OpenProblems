# Constant-sparsity coarse correlated equilibria at inverse-polynomial accuracy in two-player games

## Question

In two-player normal-form (bimatrix) games, can an $\varepsilon$-approximate coarse correlated equilibrium ($\varepsilon$-CCE) of constant sparsity $T = O(1)$—i.e., a mixture $\sum_{t=1}^T w_t (p_1^{(t)} \otimes p_2^{(t)})$ of $T$ product distributions—be computed in polynomial time at inverse-polynomial accuracy $\varepsilon = 1/\mathrm{poly}(N)$, where $N$ is the game description length? (Relatedly, can the tower-type sparsity of the two-player $\varepsilon$-CE algorithm at constant $\varepsilon$ be significantly improved?)

## Known

From the source abstract (arXiv:2612.12219):

> "Correlated equilibria (CE) and coarse correlated equilibria (CCE) of a normal-form game can be computed in polynomial time via linear programming, but they may involve arbitrary correlation between the players."


- Chen, Daskalakis, Farina, Golowich, and Platanos (2026) showed that for $T$-sparse CCE with $T=1$ (approximate Nash equilibrium), inverse-polynomial accuracy is $\mathsf{PPAD}$-complete, while in two-player games they gave polynomial-time algorithms for $O(1/\varepsilon)$-sparse $\varepsilon$-CCE and tower($O(1/\varepsilon)$)-sparse $\varepsilon$-CE.
- For three or more players, they proved $\mathsf{PPAD}$-hardness even for constant sparsity $T$ and inverse-polynomial accuracy, leaving constant accuracy with constant sparsity open.
- For two-player games, computing $O(1)$-sparse $\varepsilon$-CCE at inverse-polynomial accuracy $\varepsilon = 1/\mathrm{poly}(N)$ remains open.

## Sources

- Fan Chen, Constantinos Daskalakis, Gabriele Farina, Noah Golowich, and Charalampos Platanos, "On the Computation of Sparse Equilibria in Normal-Form Games", [arXiv:2612.12219](https://arxiv.org/abs/2612.12219), Dec 2026, Section 7 (Conclusion).
