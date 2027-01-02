# Rate-Distortion and Active-Query Complexity Bounds for Quantities-of-Interest-Aware Scientific Lossy Compression

## Question

FZ-VIS (Liu et al., arXiv:2608.08386v1, IEEE VIS 2026) introduces a human-in-the-loop visual analytics framework for navigating the trade-off between lossy compression ratio and preservation of domain-specific Quantities of Interest (QoIs), such as isosurface topology, critical points, and derived physical invariants, across large-scale scientific simulation datasets. Establish a formal mathematical foundation for QoI-preserving scientific compression and interactive configuration search: given a smooth $d$-dimensional simulation field $u \in H^s(\Omega)$ and a family of nonlinear derived QoI functionals $\{Q_1, \dots, Q_m\}$ (including topological persistence diagrams and integral conservation laws), (1) characterize the sharp multi-QoI rate-distortion function $R(\varepsilon_1, \dots, \varepsilon_m)$ determining the minimum bit-rate required to guarantee $|Q_j(\hat{u}) - Q_j(u)| \le \varepsilon_j$ for all $j$; and (2) prove tight active-query complexity bounds on the minimum number of human-in-the-loop visual evaluations needed to identify a Pareto-optimal compressor configuration within $\delta$ of the true QoI-rate frontier.

## Known

Exascale climate, astrophysics, and fusion simulations require aggressive lossy compression to fit storage and visualization budgets; tight multi-QoI rate-distortion and active-exploration bounds guarantee scientific fidelity without exhaustive search.

## Sources

- [FZ-VIS: A Visual Analytics Framework for Quantities-of-Interest-Aware Scientific Lossy Compression (arXiv:2608.08386)](https://arxiv.org/abs/2608.08386)
