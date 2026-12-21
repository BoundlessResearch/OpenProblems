# Is the Schubert vanishing problem ($c_{u,v}^w = 0$) in deterministic polynomial time?

## Question

Let $\mathfrak{S}_w\in\mathbb{Z}[x_1,\dots,x_n]$ be the Schubert polynomials, defined by the divided-difference recursion from the staircase $\mathfrak{S}_{w_0}$, and let the Schubert structure constants $c_{u,v}^w\in\mathbb{Z}_{\ge0}$ be given by $\mathfrak{S}_u\cdot\mathfrak{S}_v=\sum_w c_{u,v}^w\,\mathfrak{S}_w$. The Schubert vanishing problem asks, given permutations $u,v,w\in S_n$, whether $c_{u,v}^w=0$. Is this decision problem in deterministic polynomial time $\mathsf{P}$?

## Known

Pak and Robichaux, "Vanishing of Schubert coefficients in probabilistic polynomial time" (arXiv:2509.16467, FPSAC 2026), show that Schubert vanishing is in probabilistic polynomial time ($\mathsf{BPP}$) unconditionally; membership in deterministic $\mathsf{P}$ follows only under a derandomization hypothesis ($\mathsf{BPP}=\mathsf{P}$) and is left open ("It remains open whether our approach can be used to show that Schubert vanishing is in P"). The problem originates with Adve–Robichaux–Yong (Comput. Complexity 28, 2019). No 2025–2026 unconditional derandomization was found. This is distinct from the site entry CS-F-ALGC-0050 (are the structure constants $c_{u,v}^w$ in #P — Stanley's Problem 11), which is a counting / combinatorial-interpretation question rather than deterministic-time zero-testing; cross-reference CS-F-ALGC-0050. The problem also fits algebraic complexity (CS-F-ALGC).

## Sources

- [Vanishing of Schubert coefficients in probabilistic polynomial time](https://arxiv.org/abs/2509.16467)
