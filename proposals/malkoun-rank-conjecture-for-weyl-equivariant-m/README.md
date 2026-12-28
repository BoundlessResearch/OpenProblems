# Malkoun Rank Conjecture for Weyl-Equivariant Maps on Configurations in R^3

## Question

Let $\mathfrak{g}$ be a complex semisimple Lie algebra of rank $r = \dim \mathfrak{h}$, where $\mathfrak{h} \subset \mathfrak{g}$ is the real span of the coroots inside a fixed Cartan subalgebra $\mathfrak{h} \otimes \mathbb{C}$, identified with $\mathfrak{h}^*$ via the restricted Killing inner product $(-,-)$. Let $R \subset \mathfrak{h}^*$ be the root system, $R^+ \subset R$ a choice of positive roots, $W$ the Weyl group, and $\lambda \in \mathfrak{h}^*$ a dominant integral weight, so that $m_\alpha = 2(\alpha, \lambda)/(\alpha, \alpha) \in \mathbb{N}$ for every $\alpha \in R^+$.

Consider the regular configuration space
$$X = \bigl\{\mathbf{x} \in \mathfrak{h} \otimes \mathbb{R}^3 \;\big|\; (\alpha \otimes 1)(\mathbf{x}) \neq \mathbf{0} \text{ for all } \alpha \in R^+\bigr\}.$$
For $\mathbf{x} \in X$ and each $\alpha \in R$, let $(u_\alpha, v_\alpha) \in S^3 \subset \mathbb{C}^2$ be a Hopf lift of the unit vector $(\alpha \otimes 1)(\mathbf{x})/\|(\alpha \otimes 1)(\mathbf{x})\| \in S^2$ under $h(u, v) = (2u\bar{v}, |u|^2 - |v|^2)$, and form $p_\alpha(t) = u_\alpha t - v_\alpha$. Enumerate the Weyl orbit $W \cdot \lambda = \{\lambda_1, \dots, \lambda_n\}$ ($n = [W : W_\lambda]$) with $g_k \in W$ satisfying $g_k(\lambda) = \lambda_k$, and set
$$p_k(t) = \prod_{\alpha \in R^+} \bigl(p_{g_k \cdot \alpha}(t)\bigr)^{m_\alpha}, \qquad m = \sum_{\alpha \in R^+} m_\alpha.$$
The coefficients of $p_1, \dots, p_n$ form an $(m+1) \times n$ complex matrix representing an $\mathrm{SU}(2)$- and $W$-equivariant smooth map $f : X \to (\mathbb{P}^m(\mathbb{C}))^n$, whose matrix rank $\operatorname{rank}(f(\mathbf{x}))$ is independent of the $U(1)$ Hopf-lift phases and coset representatives $g_k \in g_k W_\lambda$.

For every $\mathbf{x} \in X$, is it always true that
$$\operatorname{rank}(f(\mathbf{x})) \ge r_{col},$$
where $r_{col} = \operatorname{rank}(f(\mathbf{x}_{col}))$ is the common rank attained at collinear configurations $\mathbf{x}_{col} = h \otimes d \in X$ ($h \in \mathfrak{h}$, $d \in \mathbb{R}^3 \setminus \{\mathbf{0}\}$)?

## Known

Joseph Malkoun (*Weights, Weyl-equivariant maps and a rank conjecture*, arXiv:1904.06426v1, *Experimental Mathematics* 31 (2022), no. 4, 1301–1306) introduced this construction in answer to Michael Atiyah's question on whether there exists a Lie-theoretic generalization of the Atiyah–Sutcliffe problem, posing **Generalized Conjecture 1** (Section 2): *"Given any $\mathbf{x} \in X$, $\operatorname{rank}(f(\mathbf{x})) \ge r_{col}$."*

When $\mathfrak{g} = \mathfrak{sl}(n)$ and $\lambda = \frac{1}{n}(e^1 + \dots + e^{n-1} - (n-1)e^n)$, $f$ specializes to the Atiyah–Sutcliffe map and Generalized Conjecture 1 specializes to Atiyah–Sutcliffe Conjecture 1 (linear independence of the $n$ polynomials, still open for general $n$). For $\mathfrak{g} = \mathfrak{sp}(2m, \mathbb{C})$, it recovers Malkoun's symplectic Atiyah–Sutcliffe problem. Malkoun also formulated a quantitative singular-value refinement (Generalized Conjecture 2, $\Delta(\mathbf{x}) \ge \Delta(\mathbf{x}_{col})$) and tested it numerically on $\mathfrak{sl}(4)$ across 26 dominant weights $\lambda$ (Table 1).

## Lean statement

Re-formalized faithfully from the primary source in `FM562.lean` as `DriveCurated.Batch183.FM562.MalkounRankConjecture` (replacing the free-field `WeylEquivariantMap` in the batch submission). Defines constructive `RootDatum` (root system, positive system, reflection-generated orthogonal Weyl group, coroot multiplicities `m_α`, and Weyl-orbit bijection), `evalRoot`, `InConfigSpace`, rank-1 tensor collinearity `IsCollinearConfig`, the Hopf map `hopfMap`, `IsValidHopfLift`, `malkounPoly`, and `malkounMatrix`, with proved sanity theorems (`hopf_sphere_identity`, `hopf_antipodal`, `hopfMap_phase_invariant`, `exists_hopfLift_of_sphere`, `isCollinearConfig_smul`, `evalRoot_neg`, `inConfigSpace_evalRoot_ne_zero`, `evalRoot_collinear`, `malkounPoly_natDegree_le`, and `malkounMatrix_rank_le_orbitLen`).

## Sources

- [Weights, Weyl-equivariant maps and a rank conjecture (Malkoun, 2019/2022)](https://arxiv.org/abs/1904.06426)
