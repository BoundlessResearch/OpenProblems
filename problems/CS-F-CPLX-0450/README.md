# Strict Separation NC^2 o MONOTONE Strict Subset of P/poly

## Question

Let $\mathsf{P}/\mathrm{poly}$ be the class of binary languages recognized by families of polynomial-size Boolean circuits over binary $\land, \lor$, unary $\neg$, and Boolean constants, let $\mathsf{NC}^2$ be the subclass recognized by polynomial-size Boolean circuit families of depth $O(\log^2 n)$, and let $\mathsf{MONOTONE}$ be the class of polynomial-size monotone circuits built from $\land, \lor$ and Boolean constants. In the composed class $\mathsf{NC}^2 \circ \mathsf{MONOTONE}$, a language $L \subseteq \{0, 1\}^*$ is decided on inputs $x \in \{0, 1\}^n$ by first computing $m(n) = \mathrm{poly}(n)$ intermediate bits via a polynomial-size monotone circuit $M_n(x)$ and then feeding those bits into a polynomial-size, $O(\log^2 n)$-depth $\mathsf{NC}^2$ top circuit $C_n$.

**Open Problem (`LIPIcs.LICS.2026.61` / `arXiv:2604.21831v1`, Section 11, Open Problem 2):** *"Is $\mathsf{NC}^2 \circ \mathsf{MONOTONE} \subsetneq \mathsf{P}/\mathrm{poly}$?"*

## Known

From the source abstract (arXiv:2604.21831):

> "Most classical results in circuit complexity theory concern circuits over the Boolean domain."


- Kawałek and Krzaczkowski (`LIPIcs.LICS.2026.61` / `arXiv:2604.21831v1`, Apr/Jul 2026) proved a dichotomy for nonuniform circuit classes $\nu\mathsf{P}_{\mathbf{A}}$ over any finite algebra $\mathbf{A}$ from a congruence modular variety: either $\nu\mathsf{P}_{\mathbf{A}} = \mathsf{P}/\mathrm{poly}$, or $\nu\mathsf{P}_{\mathbf{A}} \subseteq \mathsf{NC}^2 \circ \mathsf{MONOTONE}$ (in fact, $\subseteq \mathsf{nuItDet} \circ \mathsf{MONOTONE}$).
- Superpolynomial and exponential monotone circuit lower bounds are classical (Razborov 1985, Alon–Boppana 1987, Tardos 1988, and bounded-negation top composition $\mathsf{BAR}_c \circ \mathsf{MONOTONE}$ via Amano–Maruoka 2005), whereas unconditional superpolynomial lower bounds separating $\mathsf{NC}^2 \circ \mathsf{MONOTONE}$ from $\mathsf{P}/\mathrm{poly}$ remain open.
- As noted by Kawałek and Krzaczkowski, proving $\mathsf{NC}^2 \circ \mathsf{MONOTONE} \subsetneq \mathsf{P}/\mathrm{poly}$ is crucial for understanding whether all non-$\mathsf{P}/\mathrm{poly}$ congruence-modular algebraic circuit classes are strictly weaker than $\mathsf{P}/\mathrm{poly}$, and appears out of reach of current circuit lower-bound techniques.

## Sources

- Piotr Kawałek and Jacek Krzaczkowski, "Complexity Classes Arising from Circuits over Finite Algebraic Structures", *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, LIPIcs Vol. 380, pp. 61:1–61:26, [doi:10.4230/LIPIcs.LICS.2026.61](https://doi.org/10.4230/LIPIcs.LICS.2026.61); preprint [arXiv:2604.21831](https://arxiv.org/abs/2604.21831), Section 3 and Section 11 (Open Problem 2).
