# Explicit Geometric Interpretation of the Exceptional alpha-Cosine Transform on Real Grassmannians

## Question

Let $V$ be an $n$-dimensional Euclidean real vector space, fix an integer $1 \le i \le n - 1$, and set $r := \min\{i, n - i\}$. For subspaces $E, F \in \mathrm{Gr}_i(V)$, let $|\cos(E, F)| := \operatorname{vol}_F(q(A)) / \operatorname{vol}_E(A)$ be the Jacobian measure-distortion factor of the orthogonal projection $q : E \to F$. For $\operatorname{Re}(\alpha) > -1$, the $\alpha$-cosine transform $T_\alpha : C^\infty(\mathrm{Gr}_i(V)) \to C^\infty(\mathrm{Gr}_i(V))$ is given by the convergent integral
$$(T_\alpha f)(E) = \int_{F \in \mathrm{Gr}_i(V)} |\cos(E, F)|^\alpha f(F)\,dF,$$
where $dF$ is the $O(n)$-invariant Haar probability measure. Passing to $GL(V)$-equivariant line bundles $L_\alpha|_{E^i} = |\det E^i|^{\otimes(n+\alpha)} \otimes |\det V|^{\otimes -(i+\alpha)}$ over $\mathrm{Gr}_i(V)$ and $M_\alpha|_{F^{n-i}} = |\det F^{n-i}|^{\otimes -\alpha}$ over $\mathrm{Gr}_{n-i}(V)$ (writing $|\det W|^{\otimes \gamma} := D^{-\gamma}(W)$ for $(-\gamma)$-densities), $T_\alpha : C^\infty(\mathrm{Gr}_i(V), L_\alpha) \to C^\infty(\mathrm{Gr}_{n-i}(V), M_\alpha)$ extends meromorphically to all $\alpha \in \mathbb{C}$. For every $\alpha_0 \in \mathbb{C}$, let
$$S_{\alpha_0} : C^\infty(\mathrm{Gr}_i(V), L_{\alpha_0}) \to C^\infty(\mathrm{Gr}_{n-i}(V), M_{\alpha_0})$$
denote the non-zero leading coefficient in the Laurent expansion $T_\alpha = (\alpha - \alpha_0)^k (S_{\alpha_0} + O(\alpha - \alpha_0))$ as $\alpha \to \alpha_0$.

What is an explicit geometric or analytic interpretation (for instance, an explicit integral-geometric transform, Radon-type operator, or composition of geometric and differential operators) of the critical exceptional transform $S_\alpha$ at the single unresolved value
$$\alpha = -(r + 1) = -(\min\{i, n - i\} + 1)$$
(and consequently of $S_\alpha = c_\alpha \cdot \hat{\mathcal{D}}_{\alpha/2} \circ \cdots \circ S_{-(r+1)}$ for all $\alpha \in -(r+1) - 2\mathbb{Z}_{\ge 0}$)?

In `arXiv:1409.4882v3` (Abstract, `A_Gour_Sahi_main_text8.tex` L150–151), Semyon Alesker, Dmitry Gourevitch, and Siddhartha Sahi write verbatim: *"For all exceptional values of $\alpha$ except one we interpret the $\alpha$-cosine transform explicitly as either the Radon transform or composition of two Radon transforms. Explicit interpretation of the transform corresponding to the last remaining value $\alpha$, which is $-(\min\{i,n-i\}+1)$, is still an open problem."* (Echoed in Introduction Remark 1.5, L267–269: *"It remains to consider $\alpha=-(r+1),-r,\dots,-1$. ... Our second main result below is an analytic interpretation of $S_\alpha$ in all these cases except $\alpha=-(r+1)$ for which we do not know a good interpretation."*)

## Known

From the source abstract (arXiv:1409.4882):

> "The goal of this paper is to describe the $\alpha$-cosine transform on functions on a Grassmannian of $i$-planes in an $n$-dimensional real vector space."


- **Differential recursion for non-exceptional shifts**: Alesker, Gourevitch, and Sahi (`arXiv:1409.4882v3` / *Commun. Contemp. Math.* 18, 1550025, 2016; Theorem 1.3) constructed an explicit family of $O(n)$-invariant differential operators $\hat{\mathcal{D}}_\nu = (-1/4)^r \sum_{k=0}^r c_k V_k$ on $C^\infty(\mathrm{Gr}_r(V))$ built from the Itoh–Umeda central Pfaffian elements $V_k \in U(\mathfrak{o}(n))^{O(n)}$ (generalizing the sphere case $r = 1$, where $\hat{\mathcal{D}}_\nu$ is a linear combination of the Laplace–Beltrami and identity operators), proving that
  $$S_\alpha = c_\alpha \cdot \hat{\mathcal{D}}_{\alpha/2} \circ S_{\alpha+2}$$
  for all $\alpha \notin [-(r+1), -2] \cap \mathbb{Z}$. This reduces every $\alpha \notin -\mathbb{N}$ with $\operatorname{Re}(\alpha) \le -1$ to an explicit differential operator composed with the convergent integral $T_\beta$ ($\operatorname{Re}(\beta) > -1$), every $\alpha \in -r - 2\mathbb{N}$ to $S_{-r}$, and every $\alpha \in -(r+1) - 2\mathbb{N}$ to $S_{-(r+1)}$ (while $S_{-1} = c_{-1} \cdot \hat{\mathcal{D}}_{-1/2} \circ S_1$).
- **Radon interpretation of all other exceptional values $\alpha \in \{-r, -(r-1), \dots, -1\}$**: By the $GL(V)$-intertwining uniqueness theorem of Gourevitch and Sahi (*J. Lie Theory* 23(4):1191–1200, 2013), Alesker, Gourevitch, and Sahi (Theorem 1.6) proved that $S_{-r}$ coincides (up to scalar normalization) with the $GL(V)$-equivariant Grassmannian Radon transform $R_{n-i,i}$ (or the identity operator when $i = n/2$), and that for each $\alpha = -(r-1), \dots, -1$, $S_\alpha$ (up to a determinantal character twist $|\det(\cdot)|^{\otimes (i - |\alpha|)}$) equals a composition of two Radon transforms factoring through either $\mathrm{Gr}_{|\alpha|}(V)$ or $\mathrm{Gr}_{n-|\alpha|}(V)$.
- **Support and quasianalyticity obstruction at $\alpha = -(r+1)$**: In Theorem 1.8 (`T:main3`), Alesker, Gourevitch, and Sahi completely determined the distributional kernel support of $S_\alpha$ across the $GL(V)$-orbit closures $\overline{\mathcal{O}}_l = \{(E^i, F^{n-i}) \mid \dim(E^i \cap F^{n-i}) \ge l\}$:
  - for $\alpha \notin -\mathbb{N}$, the support is maximal ($\overline{\mathcal{O}}_0$);
  - for $\alpha = -1, \dots, -r+1$, the support is $\overline{\mathcal{O}}_{|\alpha|}$;
  - for $\alpha \in -r - 2\mathbb{Z}_{\ge 0}$, the support is minimal ($\overline{\mathcal{O}}_r$, the incidence submanifold);
  - for $\alpha \in -(r+1) - 2\mathbb{Z}_{\ge 0}$, the support is next-to-minimal ($\overline{\mathcal{O}}_{r-1}$, corresponding to matrices of rank $\le 1$ in the local transversal $\mathbb{R}^{r \times r}$)—which for $r = 1$ (even functions on $S^{n-1}$) coincides with maximal support $\overline{\mathcal{O}}_0$.
  Moreover, Faifman (*Adv. Math.*, 2023 / `arXiv:2201.11734v5`, Theorem D) proved that for $2 \le i \le n-2$, $S_\alpha$ exhibits Bernstein $\Xi$-quasianalyticity (so $\operatorname{Supp}(S_\alpha h)$ cannot lie inside a single open Schubert cell $\Sigma^i$ unless $S_\alpha h = 0$) precisely when $\alpha \in \mathbb{Z}_{\ge -r+1}$, whereas for all other $\alpha \in \mathbb{C}$—including the critical value $\alpha = -(r+1)$—non-zero sections $S_\alpha h$ can be supported in any arbitrarily small open subset $U \subset \mathrm{Gr}_i(V)$, highlighting why $S_{-(r+1)}$ resists Radon-type interpretations.

## Sources

- Semyon Alesker, Dmitry Gourevitch, and Siddhartha Sahi (2016), *On an analytic description of the $\alpha$-cosine transform on real Grassmannians*, Commun. Contemp. Math. 18, 1550025, DOI: `10.1142/S021919971550025X` ([arXiv:1409.4882v3](https://arxiv.org/abs/1409.4882)), Abstract and Section 1.
- Dmitry Faifman (2023), *Quasianalyticity, uncertainty, and integral transforms on higher grassmannians*, Adv. Math. ([arXiv:2201.11734v5](https://arxiv.org/abs/2201.11734)).
- Dmitry Gourevitch and Siddhartha Sahi (2013), *Intertwining operators between line bundles on Grassmannians*, J. Lie Theory 23(4):1191–1200.
- Semyon Alesker (2012), *The $\alpha$-cosine transform and intertwining integrals on real Grassmannians*, Geometric Aspects of Functional Analysis, Lecture Notes in Math. 2050, Springer, pp. 1–21.
