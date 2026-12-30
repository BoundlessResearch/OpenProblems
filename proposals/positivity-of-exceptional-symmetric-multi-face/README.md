# Positivity of Exceptional Symmetric Multi-Faced Universal Products in Noncommutative Probability

## Question

In noncommutative probability, a symmetric two-faced universal product $\odot$ (with face set $\mathcal{F} = \{\circ, \bullet\}$) associates to linear functionals $\varphi_1, \varphi_2$ on two-faced associative $\mathbb{C}$-algebras $A_1 = A_1^\circ \sqcup A_1^\bullet$ and $A_2 = A_2^\circ \sqcup A_2^\bullet$ a symmetric, associative, restriction-preserving, universal product functional $\varphi_1 \odot \varphi_2$ on the free product $A_1 \sqcup A_2$. Such a product $\odot$ is **positive** if whenever $\varphi_1$ and $\varphi_2$ are *restricted states* on two-faced $*$-algebras (meaning their unital extensions $1\varphi_\kappa$ to the unitizations $\mathbb{C}\mathbf{1} \oplus A_\kappa$ are positive functionals, i.e., $1\varphi_\kappa(x^* x) \ge 0$), the product $\varphi_1 \odot \varphi_2$ is again a restricted state on $A_1 \sqcup A_2$.

Gerhold and Varšo (2024, Definition 6.9, Corollary 6.11, and Theorem 8.2) proved that the highest coefficients $(\alpha_\pi)$ of every positive symmetric two-faced universal product must come from one of 12 admissible partition classes $\Pi \subset \mathcal{P}$, and conversely constructed for each admissible class $\Pi$ the unique symmetric combinatorial universal product $\odot_\Pi$ via
$$
(\varphi_1 \odot_\Pi \varphi_2)(a_1 \cdots a_n) = \exp_\Pi\bigl(\log_\Pi(\hat{\varphi}_1) \oplus \log_\Pi(\hat{\varphi}_2)\bigr)(a_1 \otimes \cdots \otimes a_n),
$$
where $\exp_\Pi$ and $\log_\Pi$ denote the $\Pi$-weighted multivariate moment-cumulant bijection and its inverse. Excluding the 8 classes already known to be positive via tensor- or free-product Hilbert space representations (Gerhold–Hasebe–Ulrich 2023), exactly **four** (three up to trivial face-swapping $\circ \leftrightarrow \bullet$) *exceptional* symmetric universal products remain:
1. **Noncrossing-arbitrary** ($\mathrm{NC}_\circ \mathrm{A}_\bullet$): every block containing an inner $\circ$-leg is monochrome $\circ$ and crosses no other block, i.e., for all legs $i, j, k, \ell$ and distinct blocks $\beta \ne \gamma \in \pi$,
   $$
   j, k \in \beta,\; i, \ell \in \gamma,\; i < k < \ell,\; f(k) = \circ \implies i < j < \ell,\; f(j) = \circ.
   $$
2. **Arbitrary-noncrossing** ($\mathrm{A}_\circ \mathrm{NC}_\bullet$): obtained from $\mathrm{NC}_\circ \mathrm{A}_\bullet$ by swapping the faces $\circ \leftrightarrow \bullet$.
3. **Pure noncrossing** ($\mathrm{pNC}_{\circ\bullet}$): $\pi$ is noncrossing and every inner block (every block containing an inner leg) is monochrome.
4. **Pure crossing** ($\mathrm{pC}_{\circ\bullet}$): every two connected inner legs of $\pi$ (joined by a chain of blocks with pairwise crossings) share the same face.

Are each of the four (three up to face-swapping) exceptional symmetric universal products $\odot_{\mathrm{NC}_\circ \mathrm{A}_\bullet}$, $\odot_{\mathrm{A}_\circ \mathrm{NC}_\bullet}$, $\odot_{\mathrm{pNC}_{\circ\bullet}}$, and $\odot_{\mathrm{pC}_{\circ\bullet}}$ positive?

## Known

- **Classification to 12 admissible sets and continuous families:** Gerhold and Varšo (2024, Theorems 5.3, 6.10, 8.2, Corollary 6.11) classified all admissible families of highest coefficients for positive symmetric two-faced universal products. Eight of the twelve underlying partition classes—Boolean ($\mathrm{I}_{\circ\bullet}$), free ($\mathrm{NC}_{\circ\bullet}$), tensor ($\mathrm{A}_{\circ\bullet}$), bifree ($\mathrm{biNC}_{\circ\bullet}$), free-Boolean / Boolean-free ($\mathrm{NC}_\circ \mathrm{I}_\bullet$, $\mathrm{I}_\circ \mathrm{NC}_\bullet$), and tensor-Boolean / Boolean-tensor ($\mathrm{A}_\circ \mathrm{I}_\bullet$, $\mathrm{I}_\circ \mathrm{A}_\bullet$), together with the 1-parameter deformations of free, tensor, and bifree independence—coincide with the positive products constructed on GNS tensor/free products in Gerhold, Hasebe, and Ulrich (2023).
- **Algebraic reconstruction & unit preservation:** Theorem 8.2 establishes that every admissible family of weights reconstructs a unique symmetric universal product in the algebraic category, and Theorem 8.4 gives a finite inclusion-exclusion moment formula over coarsest refinements in $\Pi$. By Theorem 9.7 and Corollary 9.8, all four exceptional universal products are unit-preserving ($\nu_\circ = \nu_\bullet = 1$, since all four classes contain $\mathrm{pNC}_{\circ\bullet}$).
- **Obstruction to simple Hilbert space models & Hankel tests:** Corollary 6.11 proves that none of $\odot_{\mathrm{NC}_\circ \mathrm{A}_\bullet}$, $\odot_{\mathrm{A}_\circ \mathrm{NC}_\bullet}$, $\odot_{\mathrm{pNC}_{\circ\bullet}}$, or $\odot_{\mathrm{pC}_{\circ\bullet}}$ coincides with any universal product admitting a universal lift representation on the tensor or free product of GNS Hilbert spaces. As noted in Gerhold (2026, *J. Funct. Anal.* 290, 111212), Varšo (2021) checked Hankel determinants of associated one-parameter convolution semigroups without finding a positivity obstruction, while positivity of all exceptional cases remains open.

In the primary source ([arXiv:2301.01816](https://arxiv.org/abs/2301.01816)), the authors state verbatim: "We discover in this way four (three up to trivial face-swapping) previously unknown moment-cumulant relations that give rise to symmetric universal products; to decide whether they are positive, and thus give rise to independences which can be used in an operator algebraic framework, remains an open problem."

## Sources

- Malte Gerhold and Philipp Varšo, "Towards a classification of multi-faced independences: a combinatorial approach," *Algebraic Combinatorics* 7 (2024), no. 3, 679–711, DOI: 10.5802/alco.356 ([arXiv:2301.01816](https://arxiv.org/abs/2301.01816)).
- Malte Gerhold, "Schoenberg correspondence for multifaced independence," *Journal of Functional Analysis* 290 (2026), no. 1, 111212, DOI: 10.1016/j.jfa.2025.111212 ([arXiv:2104.02985](https://arxiv.org/abs/2104.02985)).
- Malte Gerhold, Takahiro Hasebe, and Michael Ulrich, "Towards a classification of multi-faced independence: A representation-theoretic approach," *Journal of Functional Analysis* 285 (2023), no. 3, 109907, DOI: 10.1016/j.jfa.2023.109907 ([arXiv:2111.07649](https://arxiv.org/abs/2111.07649)).
- Philipp Varšo, *Studies on Positive and Symmetric Two-Faced Universal Products*, PhD thesis, University of Greifswald, 2021.
