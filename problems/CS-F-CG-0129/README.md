# Rational-Parameter ABCD Lens Systems for Arbitrary Rational Total Length

## Question

Given a fixed thin-lens focal length $f \in \mathbb{Q}_{>0}$ and an arbitrary rational unit-determinant matrix $M \in \mathrm{SL}(2, \mathbb{Q})$, does there exist a constant lens count $K$ and a threshold $L_0 > 0$ such that for **every** sufficiently large rational total length $L \in \mathbb{Q} \cap [L_0, \infty)$, $M$ can be realized as the ABCD ray transfer matrix of a sequence of at most $K$ thin lenses of focal length $f$ separated by strictly positive **rational** free-space distances $d_0, d_1, \dots, d_k \in \mathbb{Q}_{>0}$ summing to $L$?

## Known

From the source abstract (arXiv:2606.24218):

> "We establish that the two-dimensional ray tracing problem with thin lenses and plane mirrors is Turing-complete, thereby resolving an open question posed by Reif et al."


- **ABCD optical model and universality:** In paraxial 2D optics, free space of length $d > 0$ has transfer matrix $S_d = \begin{pmatrix} 1 & d \\ 0 & 1 \end{pmatrix}$ and a thin converging lens of focal length $f > 0$ has matrix $T_f = \begin{pmatrix} 1 & 0 \\ -1/f & 1 \end{pmatrix}$. Adejoh, Jakoby, Mohanty, and Schindelhauer (MFCS 2026, Theorems 7–8; `arXiv:2606.24218`) proved that every $M \in \mathrm{SL}(2, \mathbb{Q})$ can be realized with $3$ thin lenses of rational focal lengths and positive rational spacings (Theorem 7), and with at most $18$ thin lenses of a given rational focal length $f > 0$ and rational positive spacings (Theorem 8).
- **Exact length filling vs. rationality:** In Theorem 9 (MFCS 2026; Theorem 5 in `arXiv:2606.24218`), the authors showed that for any fixed $f > 0$ and $M \in \mathrm{SL}(2, \mathbb{R})$ there exists $d_0$ such that every real total length $d \ge d_0$ can be filled using a **constant** number of lenses by chaining $4$ copies of $M(x) = \begin{pmatrix} 0 & x \\ -1/x & 0 \end{pmatrix}$ ($M(x)^4 = I$), whose length satisfies $d = 8/x + 4f(4 + fx)$. Solving for $x$ introduces $\sqrt{d^2 - 32df + 128f^2}$, yielding generally **irrational** spacings. Section 7 explicitly notes this obstruction, and Section 8 leaves open whether rational-parameter constructions exist for all sufficiently large rational total lengths.
- **Why fixed $f$ and bounded lens count are essential:** If focal lengths are permitted to vary freely per lens or the lens count may grow with $L$, rational length filling holds unconditionally: (i) with variable focal lengths, appending the $4$-lens identity relay $(S_g T_g S_{2g} T_g S_g)^2 = +I$ with $g = (L - \ell_0)/8 \in \mathbb{Q}_{>0}$ (or applying Theorem 7's rational Equations (30)–(38) directly for large $L = d_1+d_2+d_3+d_4$) realizes any $M \in \mathrm{SL}(2, \mathbb{Q})$ for all rational $L > \ell_0$; (ii) even with fixed $f > 0$ if lens count is unbounded, Theorem 8's Eq. (42) constructs $T_{+u} T_{-u} = I$ ($u \in \mathbb{Q} \cap (f/2, \infty)$) of rational length $15f + f^2/u \in (15f, 17f)$, covering all rationals $> 120f$ via $\ge 8$ copies. The open question therefore specifically concerns fixed focal length $f > 0$ and a constant (bounded) number of lenses $K$, matching Theorem 9.

## Sources

- Rosemary U. Adejoh, Andreas Jakoby, Sneha Mohanty, and Christian Schindelhauer, *"The 2D Ray Tracing Problem Using ABCD Lenses and Mirrors Is Turing Complete"*, 51st International Symposium on Mathematical Foundations of Computer Science (MFCS 2026), LIPIcs Vol. 386, pp. 91:1–91:14 (`10.4230/LIPIcs.MFCS.2026.91`), Sections 6–8 (Theorem 9 and Open Problems). Full technical report: `arXiv:2606.24218v1`.
