# Global Decentralized Stabilization of General Rigid-Graph Formations

## Question

Consider $n$ autonomous mobile agents in $\mathbb{R}^2$ (or $\mathbb{R}^d$) with configuration vector $p = (x_1, \dots, x_n)$ and an undirected rigid graph $G = (V, E)$ specifying prescribed target inter-agent distances $\bar{d}_{ij} > 0$ for each edge $(i,j) \in E$. Because $G$ is rigid, the squared-distance map $\rho_G(p) = (\dots, \|x_i - x_j\|^2, \dots)_{(i,j) \in E}$ has finitely many $\mathrm{SE}(2)$-orbits $O_p = \{\gamma \cdot p \mid \gamma \in \mathrm{SE}(2)\}$ satisfying $\|x_i - x_j\| = \bar{d}_{ij}$ for all $(i,j) \in E$; these desired orbits are the *target configurations*.

Consider decentralized distance-based single-integrator control laws of the form
$$\dot{x}_i = \sum_{j \in \mathcal{N}_i} u_{ij}(\|x_j - x_i\|, \bar{d}_{ij})(x_j - x_i), \qquad i \in V,$$
where $\mathcal{N}_i$ denotes the neighbors of agent $i$ in $G$, typically arising as the negative gradient flow $\dot{p} = -\nabla \Phi(p)$ of an $\mathrm{SE}(2)$-invariant potential function $\Phi$ built solely from pairwise edge-distance terms. Any equilibrium orbit $O_p$ ($\nabla \Phi(p) = 0$) that violates the target distance constraints is an *undesirable equilibrium*; it obstructs global (or almost-global) stabilization whenever it is locally/exponentially stable (i.e., the Hessian $H_p = \partial^2 \Phi(p)/\partial p^2$ has three zero eigenvalues along the tangent space of $O_p$ and $2n - 3$ strictly positive eigenvalues).

**Open Problem (`arXiv:1412.6958v6`, Abstract & *SIAM J. Control Optim.* 2017):** For a general rigid graph $G$ (beyond restricted classes such as trees, complete graphs, triangulated Laman graphs, or universally rigid graphs), does there exist—and can one systematically design—a smooth decentralized distance-based control law whose stable equilibrium orbits are exclusively target configurations (with no stable undesirable equilibria)?

## Known

- Chen, Belabbas, and Başar (`arXiv:1412.6958v6` / *SIAM J. Control Optim.* 55(1):172–199, 2017) analyzed $\mathrm{SE}(2)$-equivariant Morse potential gradient flows $\dot{p} = -\nabla \Phi(p)$ and proved that **triangulated Laman graphs** (planar minimally rigid graphs constructed from an edge solely by Henneberg vertex-additions attaching each new vertex to an existing edge) admit monotone distance-based feedback laws for which every non-target critical orbit has at least one negative Hessian eigenvalue under generic target distances, rendering all undesirable equilibria unstable.
- For general rigid graphs requiring Henneberg edge-splitting (such as general Laman graphs without a triangle-addition sequence) or more complex cyclic topologies, standard quadratic distance potentials generically suffer from spurious locally stable equilibria.
- Subsequent partial results relax the pure smooth distance-only model in different ways: Anderson, Sun, Sugie, Azuma, and Sakurama (IEEE CDC 2017) stabilized triangles and double-triangle formations by augmenting distance potentials with signed-area constraints; weak-rigidity and angle-rigidity controllers (e.g., *SIAM J. Control Optim.* 2018; *IEEE Trans. Cybern.* 55(2):500–511, 2025; *SIAM J. Control Optim.* 64(4), 2026) substitute bearing or inter-edge angle measurements; and Lin, Lin, Sun, and Anderson (*IEEE Trans. Autom. Control* 67(4):1869–1881, 2022) solved almost-global finite-time stabilization for **universally rigid** graphs via affine stress matrices and discontinuous sliding-mode control. Smooth decentralized distance-based stabilization eliminating stable undesirable equilibria for general rigid graphs remains open.

In the primary source ([arXiv:1412.6958](https://arxiv.org/abs/1412.6958)), the authors state verbatim: "Designing decentralized control laws whose stable equilibria are all target configurations in the case of a general rigid graph is still an open problem."

## Sources

- Xudong Chen, Mohamed-Ali Belabbas, and Tamer Başar, "Global Stabilization of Triangulated Formations," *SIAM Journal on Control and Optimization* 55(1):172–199 (2017), DOI: `10.1137/15M105094X`, [arXiv:1412.6958](https://arxiv.org/abs/1412.6958).
- Y. Lin, Z. Lin, Z. Sun, and B. D. O. Anderson, "A Unified Approach for Finite-Time Global Stabilization of Affine, Rigid and Translational Formation," *IEEE Transactions on Automatic Control* 67(4):1869–1881 (2022), DOI: `10.1109/TAC.2021.3084247`.
- B. D. O. Anderson, Z. Sun, T. Sugie, S. Azuma, and K. Sakurama, "Distance-based rigid formation control with signed area constraints," *Proc. 56th IEEE Conference on Decision and Control (CDC)*, pp. 2830–2835 (2017).
