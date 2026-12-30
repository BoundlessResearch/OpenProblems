# Decidability of Rounded Point-to-Point Reachability for 2D Rotations

## Question

Let $M \in \mathbb{Q}^{2 \times 2}$ be a rational $2\mathrm{D}$ rotation matrix (equivalently $M = \frac{1}{c}\begin{pmatrix} a & -b \\ b & a \end{pmatrix}$ with $a, b \in \mathbb{Z}$, $c \in \mathbb{Z}_{>0}$, and $a^2 + b^2 = c^2$), let $x, y \in \mathbb{Q}^2$ be initial and target vectors, and let $g \in \mathbb{Q}_{>0}$ be a fixed granularity. Under componentwise Argand minimal-error rounding $[q]_g := g \cdot \arg\min_{z \in \mathbb{Z}} |q/g - z|$ (with deterministic half-integer tie-breaking, e.g. $\lfloor q/g + 1/2 \rfloor$), the rounded orbit $\mathcal{O}$ is given by $x_0 = [x]_g$ and $x_{i+1} = [M x_i]_g$. The **Rounded Point-to-Point Reachability (Rounded P2P) Problem** asks whether $[y]_g \in \mathcal{O}$.

**Open Problem (`LIPIcs.FSTTCS.2020.36` / `arXiv:2009.13353`, Problem 1 & Section 5):** *"In particular we emphasize that even decidability of the Rounded P2P Problem in the case of a 2D rotation matrix remains open."*

## Known

- Without rounding, exact point-to-point reachability (the Kannan–Lipton orbit problem) is decidable in polynomial time in arbitrary dimension $d$. Under bounded-effect rounding, Karimov, Kelmendi, Ouaknine, and Worrell (`LIPIcs.FSTTCS.2020.36`) proved that Rounded P2P becomes $\mathsf{PSPACE}$-complete for hyperbolic linear maps (no eigenvalue of modulus $1$), and decidable in $\mathsf{EXPSPACE}$ in Jordan normal form under polar rounding or modulus-monotone Argand truncation/expansion.
- For Argand minimal-error rounding (rounding toward the nearest grid point, which can both increase and decrease the modulus), eigenvalues on the unit circle leave the orbit dynamics open even in dimension $2$, where it is conjectured—analogously to Vivaldi's conjecture on discretized rotations in $\mathbb{Z}^2$—that all rounded orbits eventually become periodic.
- Related subsequent work by Lefaucheux, Ouaknine, Purser, and Sharifi (`arXiv:2211.04301`, TACAS 2023) studies **floating-point** rounding ($m \cdot 10^\alpha$ with unbounded exponents), leaving fixed-granularity Argand minimal-error rounding for $2\mathrm{D}$ rotations unresolved.

In the primary source ([arXiv:2009.13353](https://arxiv.org/abs/2009.13353)), the authors state verbatim: "For arbitrary rounding functions with bounded effect, we show that the complexity of deciding point-to-point reachability---whether a given target $y \in\mathbb{Q}^{d}$ belongs to $\mathcal{O}$---is PSPACE-complete for hyperbolic systems (when no eigenvalue of $M$ has modulus one)."

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine, and James Worrell, "What's Decidable About Discrete Linear Dynamical Systems?", *40th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2020)*, LIPIcs Vol. 182, pp. 36:1–36:18, [doi:10.4230/LIPIcs.FSTTCS.2020.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2020.36); full version [arXiv:2009.13353](https://arxiv.org/abs/2009.13353), Problem 1 and Section 5.
- Engel Lefaucheux, Joël Ouaknine, David Purser, and Mohammadamin Sharifi, "Model Checking Linear Dynamical Systems under Floating-Point Rounding", [arXiv:2211.04301](https://arxiv.org/abs/2211.04301), Jan 2023.
