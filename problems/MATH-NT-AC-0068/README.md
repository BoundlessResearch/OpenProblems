# Sharp upper bound $(d-1)N/d$ for $d$-cube-free subsets of $\mathbb{Z}_N$ when $d\mid N$

## Question

Fix integers $d\ge2$ and $N$ with $d\mid N$. For a multiset $S=\{a_1,\dots,a_d\}$ of $d$ elements of $\mathbb{Z}_N$, its projective $d$-cube is $\Sigma^{*}S=\{\sum_{i\in I}a_i:\emptyset\ne I\subseteq\{1,\dots,d\}\}$, the set of sums over nonempty index subsets. A subset $A\subseteq\mathbb{Z}_N$ is $d$-cube-free if no multiset $S$ of size $d$ has $\Sigma^{*}S\subseteq A$. Does every $d$-cube-free $A\subseteq\mathbb{Z}_N$ satisfy $|A|\le\tfrac{(d-1)}{d}N$ whenever $d\mid N$?

## Known

Meng (arXiv:2311.12318, "A note on cube-free problems"; v2 April 2025, Electron. J. Combin. 33(1) (2026) #P1.16, Conjecture 4) conjectured that every $d$-cube-free subset of $\mathbb{Z}_N$ has size at most $(d-1)N/d$ whenever $d\mid N$. The conjecture was refuted by Ziyu Wang ("Counterexamples to Meng's Cube-Free-Set Conjecture", 20 September 2026, DOI 10.5281/zenodo.22852407). Further counterexamples and density bounds were given by Mira Cult (26 November 2026) and Kacper Ołówko ("On the Maximum Density of Projective Cube-Free Sets in Cyclic Groups", 7 December 2026, DOI 10.5281/zenodo.24917763), showing that the bound fails for $d=5$ and for all $d\ge 7$ (e.g. for $N=80, d=5$, the subset of residues not congruent to $0, 4, 12 \pmod{16}$ has size $65 > 64$). The conjecture holds for $d\le 4$, while $d=6$ remains open.

## Sources

- [Ziyu Wang, Counterexamples to Meng's Cube-Free-Set Conjecture (2026)](https://doi.org/10.5281/zenodo.22852407)
- [Kacper Ołówko, On the Maximum Density of Projective Cube-Free Sets in Cyclic Groups (2026)](https://doi.org/10.5281/zenodo.24917763)
- [Mira Cult, Mixed-prime examples and density bounds for cyclic projective cubes (2026)](https://github.com/Mira-Cult/math/blob/23cd638b0f39763e55b371b3dfa16bab79c75ef7/notes/combinatorics/projective-cube-counterexample/README.md)
- [A note on cube-free problems](https://arxiv.org/abs/2311.12318)
