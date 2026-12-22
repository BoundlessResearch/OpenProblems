# Does the arithmetic index equal the Newton-polytope index for almost all irreducible hypersurfaces with a fixed Newton polytope?

## Question

Let $m \ge 3$ and let $f \in \mathbb{Z}[x_1, \dots, x_m]$ be a **homogeneous** polynomial of degree $d$ cutting out an irreducible **projective** hypersurface $C = C_f \subset \mathbb{P}^{m-1}$ over $\mathbb{Q}$. Let $D(C)$ be the set of degrees $[L : \mathbb{Q}]$ of number fields $L$ over which $C$ has a new non-singular point, and let $D(C)_{\mathrm{inf}} \subseteq D(C)$ be the set of degrees $n$ for which there are infinitely many number fields $L$ of degree $n$ in $F(C)$. The *arithmetic index* is $G(C) = \gcd_{n \in D(C)} n$ (equivalently the least positive degree of a $\mathbb{Q}$-rational divisor on $C$). By Theorem 1.1 of Beneish and Granville (`arXiv:2510.16649v1`), $D(C)_{\mathrm{inf}} = G(C)\mathbb{Z}_{\ge 1} \setminus E(C)$ for a finite exceptional set $E(C) := \{n \ge 1 : G(C) \mid n,\; n \notin D(C)_{\mathrm{inf}}\}$.

Following Section 1.2 of `arXiv:2510.16649v1`, let $I_f \subset M_{m,d} = \{i \in \mathbb{Z}_{\ge 0}^m : \sum_{j=1}^m i_j = d\}$ be the support of $f$, and let the Newton polytope $H = H_f$ be the set of strict corners $h \in I_f$ (for which there exists $v \in \mathbb{Z}_{\ge 0}^m$ with $h \cdot v > i \cdot v$ for all $i \in I_f \setminus \{h\}$), assuming for each coordinate $j$ there exist $h, i \in H$ with $h_j = 0 < i_j$. Define the *Newton-polytope index* $G(H) = \gcd_{h \in H} \gcd(h_1, \dots, h_m)$, and let $D(H)_{\mathrm{inf}} = G(H)\mathbb{Z}_{\ge 1} \setminus E(H)$ be the companion combinatorial set defined iteratively from the faces of $H$ in Section 3.2. Fix $H$. Is it true that for "almost all" $f$ with $H_f = H$ (ordered by the size of their coefficients, which all vary), both $G(C_f) = G(H)$ and $E(C_f) = E(H)$ hold?

## Known

Lea Beneish and Andrew Granville ("Degrees of points on irreducible hypersurfaces", arXiv:2510.16649v1, 18 October 2025) prove Theorem 1.1 ($D(C)_{\mathrm{inf}} = G(C)\mathbb{Z}_{\ge 1} \setminus E(C)$ with finite $E(C)$, strengthening the earlier $D(C)$ result of Clark–Milosevic–Pollack) and state **Conjecture 1.6** verbatim in Section 1.3 (p. 3): *"For almost all $f$ with $H_f = H$ (where the $f$ are ordered by the size of their coefficients, which all vary) we have $G(C_f) = G(H)$ and $E(C_f) = E(H)$."* The immediately following sentence reads verbatim: *"In other words, $D(C_f)_{\mathrm{inf}}$ is typically entirely determined by $H_f$."*

Partial results proved in the paper:
- **Theorem 1.7(a)**: for almost all $g(x) \in \mathbb{Z}[x]$ of even degree $d \ge 2$ with $g(0) \neq 0$, the twisted hyperelliptic curves $b y^2 = g(x)$ satisfy both $G(C_{f_g}) = G(H) = 2$ and $D(C_f)_{\mathrm{inf}} = 2\mathbb{Z}_{\ge 1}$.
- **Theorem 1.8**: establishes the equality for a positive proportion of plane curves of degree $m \ge 1$ with support $\{(i, j, 0) : i + j = m\} \cup \{(0, 0, m)\} \subset I \subset M_{3, m}$ and corners $H(I) = \{(0, 0, m), (0, m, 0), (m, 0, 0)\}$.

No resolution has appeared: arXiv:2510.16649v1 remains the sole version and arXiv/web searches in December 2026 found no proof. Distinct from `MATH-NT-NUM-0121` (Friedberg–Jacquet period problem) and `MATH-NT-NUM-0028` (unitary perfect numbers).

## Sources

- [Degrees of points on irreducible hypersurfaces (arXiv:2510.16649v1)](https://arxiv.org/abs/2510.16649)
