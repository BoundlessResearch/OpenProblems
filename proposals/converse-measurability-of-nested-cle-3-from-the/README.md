# Converse Measurability of Nested CLE_3 from the Critical Ising Magnetization Field

## Question

Consider the critical planar Ising model on a lattice approximation $D_a$ of a planar Jordan domain $D \subset \mathbb{C}$ with $+$ boundary conditions. As the mesh size $a \to 0$, the joint scaling limit yields a coupled pair $(\mathrm{CLE}_3^n, \Phi)$, where $\mathrm{CLE}_3^n$ is the nested Conformal Loop Ensemble at $\kappa = 3$ formed by the scaling limit of $+/-$ spin cluster interfaces and $\Phi \in H^{-2}(D)$ is the critical Ising magnetization field (IMF), obtained as the limit of $a^{15/8} \sum_{x \in D_a} \sigma_x \delta_x$.

Given that $\Phi = \Phi(\mathrm{CLE}_3^n)$ is measurably determined by the nested $\mathrm{CLE}_3$, does the converse measurability also hold—namely, is the full nested $\mathrm{CLE}_3^n$ loop ensemble almost surely a measurable function of the continuum magnetization field $\Phi$?

## Known

In *The critical Ising magnetization field can be reconstructed from its $+/-$ interfaces* (arXiv:2610.02064v2, Nov 2026, Abstract, Figure 1, and Section 1.4, Open Problem 1), Paul Cahen, Christophe Garban, and Avelio Sepúlveda prove Theorem 1.1 showing that the joint discrete coupling $(\mathrm{CLE}_3^{n,a}, \Phi_a)$ converges in law in $\mathcal{X}_D \times H^{-2}(D)$ to $(\mathrm{CLE}_3^n, \Phi)$ with $\Phi$ an explicit measurable function of $\mathrm{CLE}_3^n$. This complements Camia, Garban, and Newman (2015, `[CGN15]`), who constructed $\Phi$ measurably from the colored FK–Ising scaling limit $\mathrm{CLE}_{16/3}$, and implies via CLE percolation (`[MSW17]`, `[KSL24]`) that passing from $\mathrm{CLE}_3^n$ to colored $\mathrm{CLE}_{16/3}$ yields the same field $\Phi$.

Because the renormalization exponent $15/8$ of $\Phi$ is strictly smaller than the Hausdorff dimension $187/96$ of the $\mathrm{CLE}_3$ carpet, $\Phi$ cannot be recovered by a naive Minkowski-content formula on the carpet. Cahen, Garban, and Sepúlveda ask whether the reverse reconstruction $\mathrm{CLE}_3^n = \mathrm{CLE}_3^n(\Phi)$ holds (Open Problem 1): *"We conjecture that the converse measurability also holds, namely that the nested $\mathrm{CLE}_3$ can itself be reconstructed from the IMF."* As noted in Section 1.4, this would complete the Ising analogue of the mutual measurability between the Gaussian Free Field (GFF) $\Gamma$ and the nested labelled $\mathrm{CLE}_4$ (`[Dub09]`, `[SS13]`, `[ASW19]`, `[Lup18]`, `[QW19]`, `[ALS20]`, `[ALS23]`), where recovering the interfaces from the continuum field is the hard direction.
## Sources

- [The critical Ising magnetization field can be reconstructed from its +/- interfaces (Cahen, Garban, and Sepúlveda, 2026)](https://arxiv.org/abs/2610.02064)
