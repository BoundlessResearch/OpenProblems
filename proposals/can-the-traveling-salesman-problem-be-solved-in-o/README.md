# Can the traveling salesman problem be solved in $O^*((4-\varepsilon)^n)$ time and polynomial space?

## Question

Is there a constant $\varepsilon>0$ and a deterministic algorithm that, given $n$ cities with nonnegative integer distances $d(i,j)$ (in binary, not necessarily symmetric), computes the length of a shortest Hamiltonian cycle in time $(4-\varepsilon)^n\cdot\mathrm{poly}(|I|)$ while using only $\mathrm{poly}(|I|)$ space?

## Known

Bellman and Held–Karp (1962) solve TSP in $O^*(2^n)$ time and space; Gurevich and Shelah (1987) in $4^{n+O(\log^2 n)}$ time and polynomial space. Dallant and Kozma (arXiv:2604.05645, Apr 2026) improve the space–time tradeoff for all $2<T<4$, reaching $ST<3.572$, and say that "improving on the decades-old bounds for solving TSP exactly remains elusive". Jabal Ameli, Nederlof and Wang (arXiv:2604.05661v2, Jul 2026) obtain $S\cdot T\le 3.1861^N$ and write that "it is a well-known open question whether this can be improved to even $O^*(3.99^N)$ time and polynomial space"; Woeginger's open problem asks for $O^*(2^N)$ time and polynomial space, so this is a weaker form of it. Andoni, Dallant, Kozma and Yu (arXiv:2607.11311) reach the essentially optimal space–time product $3.1819^n$ for Bellman–Held–Karp-style schemes and conclude that "the question of whether a polynomial-space algorithm exists with running time $c^n$ for $c<4$ remains unsolved". Distinct from CS-F-ALG-0003, which asks to beat $2^n$ time with no space restriction. arXiv and web searches in December 2026 found no polynomial-space improvement.

## Sources

- [Improved space-time tradeoff for TSP via extremal set systems](https://arxiv.org/abs/2604.05645)
- [Improved Space-Time Tradeoffs for Permutation Problems via Extremal Combinatorics](https://arxiv.org/abs/2604.05661)
- [Optimal chain density, entropy, and space-time tradeoffs for the TSP](https://arxiv.org/abs/2607.11311)
