# Existence of Vogel's Universal Lie Algebra via the Diagrammatic Lambda-Algebra

## Question

Does Vogel's universal Lie algebra exist as a rigorous diagrammatic Lie-algebra object in a suitable symmetric monoidal category over Vogel's $\Lambda$-algebra (or universal parameter space in Vogel's $(\alpha, \beta, \gamma)$ coordinates) whose specializations recover the simple Lie algebras and simple Lie superalgebras and explain the structural origin of Vogel universality in the adjoint sector?

In `arXiv:2605.12911v2` (Abstract, `univ17.tex` L88–89; published *Eur. Phys. J. C*, Nov 2026), D. Khudoteplov and A. Sleptsov write: *"In his 1999 preprint 'Universal Lie Algebra', P. Vogel put forward a hypothesis on the existence of a universal Lie algebra. Although this hypothesis remains open, it is known that many quantities in Lie theory admit universal descriptions."* They follow immediately with: *"Remarkably, almost all such universal formulas have been obtained through the representation theory of simple Lie (super)algebras, whereas Vogel's original framework was based on a more abstract diagrammatic algebra."* Section 1 (`univ17.tex` L110) further notes that Vogel's 1999 preprint remains unfinished and contains conjectures that have since been disproven.

## Known

From the source abstract (arXiv:2605.12911):

> "In his 1999 preprint "Universal Lie Algebra", P."


- **Vogel's $\Lambda$-algebra and universal adjoint formulas**: Vogel (1999; *J. Pure Appl. Algebra* 215(6):1292–1339, 2011) introduced the graded commutative algebra $\Lambda$ of 3-legged trivalent diagrams modulo the antisymmetry (AS) and Jacobi (IHX) relations. Each simple Lie algebra $L$ yields a character $\chi_L : \Lambda \to \mathbb{Q}$ evaluated via three parameters $(t, \sigma, \omega)$ or projective coordinates $[\alpha : \beta : \gamma] \in \mathbb{P}^2 / S_3$ (Vogel's plane). Universal rational formulas in $(\alpha, \beta, \gamma)$ are known for the adjoint dimension, higher Casimir eigenvalues (Mkrtchyan–Sergeev–Veselov 2012; Isaev–Provorov 2022), quantum dimensions, Chern–Simons partition functions, group volumes, adjoint knot polynomials, and universal decompositions up to $\mathrm{ad}^{\otimes 4}$ (Avetisyan–Isaev–Krivonos–Mkrtchyan 2024) and $\Lambda^5 \mathrm{ad}$ (Isaev–Krivonos 2024).
- **Zero divisors and non-trivial weight-system kernels**: Vogel (2011, Theorem 8.4) proved that $\Lambda$ is not an integral domain because $\hat{t} \cdot \hat{P}_{15} = 0$ with $\hat{P}_{15} \neq 0$, where $\chi_L(\hat{P}_{15})$ vanishes on all simple Lie algebras and $D(2,1;\lambda)$ superalgebras. Consequently, semisimple Lie (super)algebra weight systems $\Phi_L$ vanish on diagrams such as Vogel's $D_{17}$ (`univ17.tex` Section 4), showing that simple Lie algebras do not detect all Jacobi diagrams; meanwhile, whether $\hat{t} \cdot \hat{P}_{22} = 0$ and whether $\hat{x}_n$ generate $\Lambda$ remain open (Morozov–Sleptsov `arXiv:2506.15280v2`, Section 4).
- **Projector localization and higher-leg obstructions**: Using the diagrammatic technique, Khudoteplov and Sleptsov (`arXiv:2605.12911v2`, Sections 5–6) derive universal formulas for dimensions, higher Casimirs, adjoint tensor squares, quantum dimensions, and torus-knot Kontsevich invariants, but pinpoint structural barriers blocking a full diagrammatic universal Lie algebra: true categorical projectors such as $P_{\mathrm{adj}}/(2\hat{t})$ require inverting $\hat{t}$, which is obstructed because $\hat{t}$ is a zero divisor in $\Lambda$, and spaces of trivalent diagrams with $\ge 4$ legs remain poorly understood and susceptible to kernel diagrams invisible to $\Phi_L$.
- **Scope limits in 2025–2026 literature**: Beyond the adjoint sector, Isaev (`arXiv:2601.01612v2`, Feb 2026) finds that universal projectors for $T \otimes Y_n$ (outside $\mathfrak{e}_8$) break $(\alpha,\beta,\gamma)$ permutation symmetry via a discrete parameter; Bishler (`arXiv:2507.11414v2`) and Bishler–Mironov–Morozov (*Phys. Lett. B*, 2025) show refined Chern–Simons and Macdonald dimensions lose universality outside simply laced ADE algebras; and Avetisyan and Mkrtchyan (`arXiv:2608.30012v2`, Dec 2026) prove uniqueness criteria for known universal quantum dimension formulas while leaving their general structural conjecture open.

## Sources

- D. Khudoteplov and A. Sleptsov (May/Nov 2026), *Diagrammatic technique for Vogel's universality*, Eur. Phys. J. C, DOI:10.1140/epjc/s10052-026-16353-0 ([arXiv:2605.12911v2](https://arxiv.org/abs/2605.12911)), Abstract, Sections 1, 3, 4, and 6.
- A. Morozov and A. Sleptsov (2025), *Vogel's universality and the classification problem for Jacobi identities*, Eur. Phys. J. C 85, 1233 ([arXiv:2506.15280v2](https://arxiv.org/abs/2506.15280)), Sections 4–7.
- A. P. Isaev (Feb 2026), *Vogel universality and beyond* ([arXiv:2601.01612v2](https://arxiv.org/abs/2601.01612)), Introduction and Conclusion.
- M. Y. Avetisyan and R. L. Mkrtchyan (Dec 2026), *Uniqueness of universal quantum dimensions* ([arXiv:2608.30012v2](https://arxiv.org/abs/2608.30012)).
- Pierre Vogel (2011), *Algebraic structures on modules of diagrams*, J. Pure Appl. Algebra 215(6):1292–1339, and *The universal Lie algebra* (1999 unpublished preprint).
