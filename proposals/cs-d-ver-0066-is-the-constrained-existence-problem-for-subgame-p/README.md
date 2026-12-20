# Is the constrained existence problem for subgame-perfect equilibria in multi-player Büchi games in P?

## Question

A multi-player Büchi game is a finite directed graph without deadlocks whose vertices are partitioned among players $1,\dots,p$, with an initial vertex $v_0$ and target sets $T_i$; player $i$ wins a play iff it visits $T_i$ infinitely often. A strategy profile (arbitrary history-dependent strategies) is a subgame-perfect equilibrium (SPE) if after every history from $v_0$ no player can turn a loss into a win by a unilateral deviation. Given such a game and thresholds $x_i\le y_i$ in $\{0,1\}$, the constrained existence problem asks whether some SPE has an outcome with $x_i\le\mathrm{payoff}_i\le y_i$ for all $i$. Is this problem solvable in polynomial time?

## Known

Brice (The Weak Negotiation Function, arXiv:2611.34442, Conjecture 5.11): "The constrained existence problem of SPEs in Büchi games is in P." In the same paper the constrained existence of weak SPEs in Büchi games is shown to be in P, and the author notes that SPEs and weak SPEs have had the same complexity in all previously studied classes (PSPACE-complete in quantitative reachability games, NP-complete in parity and mean-payoff games). For Büchi games constrained SPE existence is known to be in NP; parity and co-Büchi games are NP-complete (Brice, Raskin and van den Bogaard). Caveat: the record states the conjectured side (membership in P); the alternative outcome is NP-hardness. Bruyère, Grandmont, Meunier and Raskin (arXiv:2609.22906) treat omega-recognizable preference relations and do not settle the Büchi case. arXiv and web searches in December 2026 found no resolution. Related entries: non-cooperative rational synthesis with Nash responses (CS-D-VER-0062) and the sequential price of stability (CS-J-MECH-0090). Distinct from the randomized epsilon-SPE existence conjecture for mean-payoff games (CS-D-VER-0075), which this same paper also restates as open: that is a different open question (existence of randomised epsilon-SPEs in mean-payoff games, attributed to Flesch, Kuipers, Schoenmakers and Vrieze), not the Buchi SPE-in-P conjecture recorded here.

## Sources

- [The Weak Negotiation Function](https://arxiv.org/abs/2611.34442)
- [Subgame Perfection in Graph Games with $\omega$-Recognizable Preference Relations](https://arxiv.org/abs/2609.22906)
