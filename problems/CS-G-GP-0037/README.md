# Optimality Certificates and Approximation Bounds for Nonconvex Defect-Evidence Mesh Watertightization

## Question

Design polynomial-time move-making proposals, convex or semidefinite relaxations, or branch-and-bound schemes for minimizing the Defect Evidence Energy $E_{\mathrm{DE}}(\mathbf{x})$ on volumetric cell complexes $\mathcal{T}$ that provide provable approximation ratios or tight dual lower-bound optimality certificates (or establish NP-hardness and inapproximability thresholds for minimizing $E_{\mathrm{DE}}$ under dynamic single-cross correspondences).

## Known

Let $\mathcal{S}$ be a defective triangle surface in $\mathbb{R}^{3}$ (possibly containing open holes, gaps, self-intersections, and inconsistent face orientations) embedded inside a bounded volumetric cell complex $\mathcal{T} = (V, E, F, C)$ whose face set contains the input-supported faces $F_{\mathcal{S}} \subset F$. A binary volumetric labeling $\mathbf{x} = (x_{c})_{c \in C} \in \{\texttt{IN}, \texttt{OUT}\}^{C}$ induces an interface surface $\Gamma(\mathbf{x})$ and zero-offset half-face sets $W^{I}(\mathbf{x}), W^{O}(\mathbf{x})$. To recover a watertight surface without relying on input face normals or winding numbers, Xiong et al. define the orientation-independent **Defect Evidence Energy** (eq. (15)):
$$E_{\mathrm{DE}}(\mathbf{x}) = \sum_{h \in H_{\mathcal{S}}} A_{h} \phi(h \mid \mathbf{x}) + 2 \sum_{f \in F \setminus F_{\mathcal{S}}} \mathrm{Area}(f) [x_{c} \ne x_{c'}],$$
where for each input-supported half-face $h \in H_{\mathcal{S}}$ of area $A_{h}$ paired with its nearest opposite-offset correspondence $t(h)$ via test segment $r_{h} = [q_{h}, q_{t(h)}]$ having $k_{h}$ intersections with $\mathcal{S}$ and offset gap $\ell_{h}$, the penalty $\phi(h \mid \mathbf{x})$ equals $1$ if $k_{h} \ne 1$, equals $\lambda_{h} = 1 - \exp(-\ell_{h} / \max(\sqrt{A_{h}}, \epsilon_{A}))$ if $k_{h} = 1$ and $\ell_{h} > 0$, and equals $0$ otherwise.

Because the correspondence map $h \mapsto t(h)$ depends dynamically on the current labeling $\mathbf{x}$, $E_{\mathrm{DE}}(\mathbf{x})$ is a nonconvex discrete optimization objective. In `arXiv:2612.34364v1`, the authors optimize $E_{\mathrm{DE}}$ by alternating frozen-correspondence submodular $s$-$t$ graph-cut proposals $\widetilde{E}_{q}(\mathbf{y})$ (eq. (17)) with Kernighan-Lin-style variable-depth group flips, followed by conforming stellar subdivisions and cell relabeling that provably extract a closed embedded piecewise-linear 2-manifold without self-intersections in a single traversal of non-manifold vertices $V_{\mathrm{nm}}$ (Theorem 3.1, Appendix A). However, Section 5.1 notes that the optimization stage returns only an approximate local solution with no certificate of local or global optimality.

Primary source open-problem quote: > "Better proposals and tighter optimality bounds remain open research directions."

## Sources

- [Watertightization of Defective Mesh via Single-Cross Consistency (arXiv:2612.34364)](https://arxiv.org/abs/2612.34364)
