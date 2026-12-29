# Elphick–Linz–Wocjan conjecture: is $\sum_{i=1}^{\ell}\lambda_i^2\le 2(1-1/\omega)m$ with $\ell=\min\{n^+,\omega\}$?

## Question

Let $G$ be a graph with $m$ edges and clique number $\omega(G)$, let $\lambda_1(G)\ge\lambda_2(G)\ge\cdots$ be the adjacency eigenvalues, let $n^+(G)$ be the number (with multiplicity) of positive eigenvalues of $A(G)$, and put $\ell=\min\{n^+(G),\omega(G)\}$. Is it true that $$\sum_{i=1}^{\ell}\lambda_i^2(G)\le 2\Bigl(1-\frac1{\omega(G)}\Bigr)m\,?$$

## Known

Liu and Ning (arXiv:2305.10290v3, Conjecture 4, attributed to Elphick–Linz–Wocjan, arXiv:2101.05229) state: "Conjecture 4 (Elphick-Linz-Wocjan). Let $G$ be a graph on $m$ edges. Then $\sum_{i=1}^{\ell}\lambda_{i}^{2}(G)\leq 2\big(1-\frac{1}{\omega(G)}\big)m$, where $\ell=\min\{n^{+}(G),\omega(G)\}$, and $n^{+}(G)$ is the number (counting multiplicities) of positive eigenvalues of $A(G)$." They record that it was confirmed by Elphick, Linz and Wocjan for weakly perfect graphs, Kneser graphs, Johnson graphs and two classes of strongly regular graphs, and that taking $\ell=n^+(G)$ alone fails (e.g. $C_7$). The two-eigenvalue case $\lambda_1^2+\lambda_2^2\le2(1-1/\omega)m$ is the Bollobás–Nikiforov conjecture. That case has a CLAIMED resolution by Coutinho, Liu, Spier, Tang and Zhang (September 2026): a preliminary research note with a Lean proof, NOT on arXiv and NOT peer reviewed (record PALOMAR-2026-09-07-000002), with an equality characterisation claimed in arXiv:2610.36912; this is unverified and unrefereed. Related: Giacomelli (arXiv:2603.26379), Liu–Bu (arXiv:2501.07137). That result concerns only the two-eigenvalue case, so the up-to-$\omega$ conjecture stays open; the authors' own code README says the up-to-$\omega$ bound "is not addressed". Exhaustive checks on all graphs with at most 7 vertices and about 7,500 random larger graphs found no counterexample. Distinct from CS-F-GRPH-0377 (positive square energy of planar graphs).

## Sources

- [Unsolved Problems in Spectral Graph Theory (Liu–Ning), Conjecture 4](https://arxiv.org/abs/2305.10290)
- [Elphick, Linz, Wocjan: sums of squares of eigenvalues and clique number](https://arxiv.org/abs/2101.05229)
- [Strengthening of the Bollobás–Nikiforov bound (Liu–Bu)](https://arxiv.org/abs/2501.07137)
