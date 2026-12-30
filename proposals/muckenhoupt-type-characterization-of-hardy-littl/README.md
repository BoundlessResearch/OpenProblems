# Muckenhoupt-Type Characterization of Hardy-Littlewood Maximal Operator on Global Weighted Morrey Spaces

## Question

Let $\mathcal{Q}$ denote the family of all cubes in $\mathbb{R}^n$ with sides parallel to the coordinate axes, and let $|Q|$ denote the Lebesgue measure of $Q \in \mathcal{Q}$. The Hardy–Littlewood maximal operator $M$ is defined for $f \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ by

$$Mf(x) := \sup_{Q \in \mathcal{Q} :\, x \in Q} \langle |f| \rangle_Q, \qquad \langle f \rangle_Q := \frac{1}{|Q|} \int_Q f(y)\,dy.$$

Given $1 < p < \infty$, $0 < \lambda < 1$, and a nonnegative locally integrable weight $w$ on $\mathbb{R}^n$, the Samko-type **global weighted Morrey space** $\mathcal{M}_\lambda^p(w)$ consists of measurable functions $f$ on $\mathbb{R}^n$ with finite norm

$$\|f\|_{\mathcal{M}_\lambda^p(w)} := \sup_{Q \in \mathcal{Q}} \left( \frac{1}{|Q|^\lambda} \int_Q |f(y)|^p w(y)\,dy \right)^{1/p}.$$

(Equivalently, in multiplier-weight notation $M_v^{p,q}(\mathbb{R}^n)$ for $1 < p < q < \infty$ with $\|f\|_{M_v^{p,q}} := \|fv\|_{M^{p,q}}$, this coincides with $\mathcal{M}_\lambda^p(w)$ under $w = v^p$ and $\lambda = 1 - p/q$.)

For any Banach function space $X$ over $\mathbb{R}^n$ with Köthe associate space $X'$, the abstract **Muckenhoupt-type condition** $A_X$ holds if there exists $C > 0$ such that

$$\frac{\|\chi_Q\|_X \|\chi_Q\|_{X'}}{|Q|} \le C \qquad \text{for all } Q \in \mathcal{Q},$$

or equivalently, $\langle |f| \rangle_Q \|\chi_Q\|_X \le C \|f \chi_Q\|_X$ for all $f \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ and all $Q \in \mathcal{Q}$. Because $\langle |f| \rangle_Q \chi_Q \le M(f\chi_Q)$, the condition $A_{\mathcal{M}_\lambda^p(w)}$ is automatically necessary for boundedness of $M$ on $\mathcal{M}_\lambda^p(w)$.

**Open Problem (`arXiv:2211.07974v1`, Abstract & Section 1; `arXiv:2405.20907v3`, Question 5.19):** Determine whether the Muckenhoupt-type condition $A_{\mathcal{M}_\lambda^p(w)}$ is sufficient for the Hardy–Littlewood maximal operator $M$ to be bounded on the global weighted Morrey space $\mathcal{M}_\lambda^p(w)$ for $1 < p < \infty$ and $0 < \lambda < 1$. As stated by Lerner (2022/2023): *"In the case of the global Morrey spaces (when $\mathcal{F}$ is the family of all cubes in $\mathbb{R}^n$) this question is still open."* / *"To the best of our knowledge, the question whether the $A_{\mathcal{M}_\lambda^p(w)}$ condition is sufficient for the boundedness of $M$ on $\mathcal{M}_\lambda^p(w)$ is still open."*

## Known

- **Necessity and contrast with general Banach function spaces:** $A_X$ is always necessary for boundedness of $M : X \to X$. In weighted Lebesgue spaces $X = L^p(w)$ ($p > 1$), $A_{L^p(w)}$ coincides with Muckenhoupt's $A_p$ condition and is both necessary and sufficient (Muckenhoupt, 1972). By contrast, sufficiency fails in general Banach function spaces: for variable-exponent Lebesgue spaces $X = L^{p(\cdot)}(\mathbb{R})$, there exist exponents $3/2 \le p(\cdot) \le 3$ satisfying $A_{L^{p(\cdot)}}$ for which $M$ is unbounded on $L^{p(\cdot)}$ (Diening et al., 2011, Theorem 5.3.4).
- **Local Morrey spaces settled:** When $\mathcal{F} = \mathcal{P}_0$ consists only of cubes centered at the origin (the local weighted Morrey space $\mathcal{LM}_\lambda^p(w)$), Nakamura, Sawano, and Tanaka (2020) characterized boundedness of $M$, and Duoandikoetxea and Rosenthal (*J. Fourier Anal. Appl.* **27**, 2021) simplified the characterization by proving that $A_{\mathcal{LM}_\lambda^p(w)}$ is necessary and sufficient for $M : \mathcal{LM}_\lambda^p(w) \to \mathcal{LM}_\lambda^p(w)$.
- **Lacunary-type and Whitney cube families settled:** Lerner (`arXiv:2211.07974v1`, Theorems 1.1–1.2 & Lemma 1.3) extended the Duoandikoetxea–Rosenthal characterization to spaces $\mathcal{M}_{\lambda, \mathcal{F}}^p(w)$ adapted to cubes centered at any sequence $\Lambda = \{x_j\} \subset \mathbb{R}^n$ satisfying the separation condition $\max(|x_i|, |x_j|) \le \nu |x_i - x_j|$ ($i \neq j$, $\nu > 1$), showing via a reduction to Whitney-type cube collections $\mathcal{W}_{r_1, r_2}$ and dyadic $A_p$ weights that $M$ is bounded on $\mathcal{M}_{\lambda, \mathcal{F}}^p(w)$ ($p > 1$) if and only if $A_{\mathcal{M}_{\lambda, \mathcal{F}}^p(w)}$ holds.
- **Partial global sufficiency and power weights:** For global spaces $M_v^{p,q}(\mathbb{R}^n)$ ($1 < p \le q < \infty$), Duoandikoetxea and Rosenthal (2021, Theorem 5.1) showed that $M_v^{p,q} \in A$ together with a local $A_p$ condition $v(\cdot + a) \in A_{p,\mathrm{loc}}$ for some $a \in \mathbb{R}^n$ implies $M : M_v^{p,q}(\mathbb{R}^n) \to M_v^{p,q}(\mathbb{R}^n)$. For power weights $v(x) = |x|^{\alpha n}$, Tanaka (2015) proved that $M : M_v^{p,q} \to M_v^{p,q}$ holds if and only if $-1/q \le \alpha < 1/q'$, coinciding exactly with the $A$-condition range.
- **2025–2026 duality and block-space advances:** Under Köthe duality $(M_v^{p,q})' = B_{v^{-1}}^{p',q'}$, the global weighted Morrey space $M_v^{p,q}$ ($1 < p < q < \infty$) is $p$-convex but **not** $s$-concave for any $s < \infty$, whereas its block associate $B_{v^{-1}}^{p',q'}$ is $p'$-concave. Lerner (`arXiv:2608.01140v1`, Aug 2026, Subsection 4.2) proved Nieraeth's Conjecture 5.17 (`arXiv:2405.20907v3` / *J. Funct. Anal.* **290**, 2026): $M : B_{v^{-1}}^{p',q'} \to B_{v^{-1}}^{p',q'}$ implies $M : M_v^{p,q} \to M_v^{p,q}$. However, the converse fails when $p < q$ by Nieraeth's Example 5.18 ($v(x) = |x|^{-n/q}$, where $M$ is bounded on $M_v^{p,q}$ and $M_v^{p,q} \in A$ holds while $M$ is unbounded on $B_{v^{-1}}^{p',q'}$), and Nieraeth explicitly reiterates in Question 5.19 that sufficiency of $M_v^{p,q} \in A$ for $M : M_v^{p,q} \to M_v^{p,q}$ remains open.

In the primary source ([arXiv:2211.07974](https://arxiv.org/abs/2211.07974)), the authors state verbatim: "In the case of the global Morrey spaces (when ${\mathcal F}$ is the family of all cubes in ${\mathbb R}^n$) this question is still open."

## Sources

- Andrei K. Lerner, "A note on the maximal operator on weighted Morrey spaces", *Analysis Mathematica* **49**(4):1073–1086 (2023), [arXiv:2211.07974v1](https://arxiv.org/abs/2211.07974), Nov 15, 2022.
- Zoe Nieraeth, "The Muckenhoupt condition", *Journal of Functional Analysis* **290**(1):111209 (2026), [arXiv:2405.20907v3](https://arxiv.org/abs/2405.20907), Sep 15, 2025, Subsection 5.4 (Question 5.19).
- Andrei K. Lerner, "Dual boundedness of the maximal operator on concave Banach function spaces", [arXiv:2608.01140v1](https://arxiv.org/abs/2608.01140), Aug 2, 2026, Subsection 4.2.
- Javier Duoandikoetxea and Marcel Rosenthal, "Muckenhoupt-type conditions on weighted Morrey spaces", *Journal of Fourier Analysis and Applications* **27**(2):32, 1–33 (2021) (cited in `arXiv:2211.07974v1` as `[DR21]` and `arXiv:2405.20907v3`).
- Shohei Nakamura, Yoshihiro Sawano, and Hitoshi Tanaka, "Weighted local Morrey spaces", *Annales Academiae Scientiarum Fennicae Mathematica* **45**:67–93 (2020) (cited in `arXiv:2211.07974v1` as `[NST20]`).
