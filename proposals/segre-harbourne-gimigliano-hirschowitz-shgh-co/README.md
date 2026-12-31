# Segre-Harbourne-Gimigliano-Hirschowitz (SHGH) Conjecture for Fat Points in the Projective Plane

## Question

Let $P_1, \dots, P_r \in \mathbb{P}^2(\mathbb{C})$ be distinct points with homogeneous ideals $I_1, \dots, I_r \subset \mathbb{C}[x, y, z]$, and let $X = m_1 P_1 + \dots + m_r P_r$ ($m_i \in \mathbb{N}$) be the associated fat point subscheme with saturated ideal $I(X) = I_1^{m_1} \cap \dots \cap I_r^{m_r}$. For any degree $d \in \mathbb{N}$, let $I(X)_d$ denote the degree-$d$ homogeneous component of $I(X)$, with virtual and expected vector-space dimensions
$$
\operatorname{vdim} I(X)_d = \binom{d+2}{2} - \sum_{i=1}^r \binom{m_i + 1}{2}, \qquad \operatorname{edim} I(X)_d = \max\{\operatorname{vdim} I(X)_d, 0\}.
$$
The linear system $I(X)_d$ is called *special* if $\dim_{\mathbb{C}} I(X)_d > \operatorname{edim} I(X)_d$, and *nonspecial* otherwise.

Segre–Harbourne–Gimigliano–Hirschowitz (SHGH) Conjecture (Farnik, Galuppi, Sodomaco, and Trok, `arXiv:1804.03590v3`, Section 1, Conjecture 1.2; originally Segre 1962, Harbourne 1986, Gimigliano 1987, Hirschowitz 1989):
Assume $P_1, \dots, P_r \in \mathbb{P}^2(\mathbb{C})$ are in general position. If the linear system $I(X)_d$ is special, must its general element be non-reduced—equivalently, must the linear system $I(X)_d$ admit a multiple fixed component?

## Known

From the source abstract (arXiv:1804.03590):

> "The computation of the dimension of linear systems of plane curves through a bunch of given multiple points is one of the most classic issues in Algebraic Geometry."


- **Equivalent formulations via $(-1)$-curves and Cremona reduction**: On the blow-up $X_r = \operatorname{Bl}_{P_1,\dots,P_r} \mathbb{P}^2$, Hirschowitz's and Harbourne's formulations conjecture that every special linear system $L = dH - \sum_{i=1}^r m_i E_i$ is $(-1)$-special (i.e., reducing along negative intersections with $(-1)$-curves increases the virtual dimension, and equivalently every integral curve of negative self-intersection is a $(-1)$-curve). Segre's non-reducedness formulation and the $(-1)$-curve / cohomology formulations are equivalent.
- **Resolved regimes**: By classical results of Nagata (1961), SHGH holds for $r \le 9$ general points. It also holds for bounded homogeneous multiplicities ($m_i = m \le 8$ by Dumnicki 2006/2010), for sufficiently small multiplicities or bounded numbers of points in specific ranges, and for low degrees.
- **Relation to Nagata's conjecture and Seshadri constants**: SHGH implies Nagata's conjecture for $r \ge 10$ very general points ($d > \frac{1}{\sqrt{r}}\sum m_i$ whenever $I(X)_d$ is nonempty for general points) and implies rationality of one-point Seshadri constants on $\operatorname{Bl}_r \mathbb{P}^2$.
- **Status through December 2026**: Completely open in full generality. Recent work continues to explore conditional consequences assuming SHGH (e.g., Ciliberto, Miranda, and Roé, `arXiv:2508.01462v1`, August 2025) and partial analogues on blow-ups of Hirzebruch surfaces $\mathbb{F}_e$ at $r \le e + 5$ very general points (Jacob and Sebastian, `arXiv:2601.21958v1`, January 2026).

## Sources

- Łucja Farnik, Francesco Galuppi, Luca Sodomaco, and William Trok, *On the unique unexpected quartic in $\mathbb{P}^2$*, [`arXiv:1804.03590v3`](https://arxiv.org/abs/1804.03590) (October 2019; *Journal of Algebraic Combinatorics*, 2019; Abstract and Section 1, Conjecture 1.2).
- Ciro Ciliberto, Rick Miranda, and Joaquim Roé, *Boundedness Results for Planar Linear Systems Assuming The Segre-Harbourne-Gimigliano-Hirschowitz Conjecture*, [`arXiv:2508.01462v1`](https://arxiv.org/abs/2508.01462) (August 2025).
- Cyril J. Jacob and Ronnie Sebastian, *Linear systems on blow-ups of Hirzebruch surfaces*, [`arXiv:2601.21958v1`](https://arxiv.org/abs/2601.21958) (January 2026).
- Beniamino Segre (1962), Brian Harbourne (1986), Alessandro Gimigliano (1987), and André Hirschowitz (1989), foundational papers defining the SHGH Conjecture (cited as `[Se-SHGH]`, `[Ha-SHGH]`, `[G-SHGH]`, `[Hi-SHGH]` in `arXiv:1804.03590v3`).
