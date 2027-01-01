# Degree, Expansion, and Convergence-Time Characterization of Non-Complete Automata Networks Solving Global Majority via Local Majority

## Question

An automata network on a finite graph $G = (V, E)$ with $|V| = n$ odd solves the global majority problem (Density Classification Task) under the pure local majority rule if, from every initial binary configuration $x^{(0)} \in \{0, 1\}^V$, synchronous (or specified asynchronous) local majority updates converge to the homogeneous fixed point equal to the initial global majority bit. Balbi, Perrot, Rolland, and Ruivo (arXiv:2603.19472v1, Mar 2026) prove that non-trivial (non-complete) automata networks solving global majority under the local majority rule do exist. Characterize the extremal graph-theoretic and spectral parameters of such non-complete global-majority-solving graphs as a function of $n$: specifically, (1) determine the minimum possible maximum degree $\Delta_{\min}(n)$ and minimum edge density $|E|/\binom{n}{2}$ of a non-complete graph $G$ on $n$ vertices that solves global majority exactly for all $2^n$ initial configurations under synchronous local majority; (2) establish sharp necessary and sufficient spectral expansion or vertex-isoperimetric conditions guaranteeing exact global majority convergence without oscillatory 2-cycles or frozen minority clusters; and (3) determine the optimal worst-case convergence time $T(n)$ achievable by non-complete exact majority networks.

## Known

Exact distributed consensus via deterministic local majority is a classic benchmark in distributed computing and cellular automata. Knowing that non-complete solutions exist opens the fundamental structural question of how sparse, low-diameter, and fast such exact majority topologies can be.

## Sources

- [Non-trivial automata networks do exist that solve the global majority problem with the local majority rule (arXiv:2603.19472)](https://arxiv.org/abs/2603.19472)
