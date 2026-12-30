# Orbit-Closure Determination for Non-Commutative Algebraic Matrix Groups

## Question

Consider the **Orbit-Closure Determination** problem: given a positive integer $s \in \mathbb{N}$ and a finite family of $m$ polynomials $P_1, \dots, P_m \in \mathbb{Q}[x_1, \dots, x_d]$ of total degree at most $b$, determine whether their common zero locus $Z \subseteq \overline{\mathbb{Q}}^d$ arises as the Zariski closure $\overline{G \cdot \bm{v}}$ of the orbit of some point $\bm{v} \in \overline{\mathbb{Q}}^d$ under a topologically $s$-generated linear algebraic matrix group $G = \overline{\langle M_1, \dots, M_s \rangle} \le \mathrm{GL}_d(\overline{\mathbb{Q}})$ (i.e., generated topologically by $s$ invertible matrices $M_1, \dots, M_s \in \mathrm{GL}_d(\overline{\mathbb{Q}})$, without assuming commutativity).

Is this general (non-commutative) Orbit-Closure Determination problem decidable, and what is its computational complexity?

## Known

- Without a generator-count bound $s$, deciding whether $Z$ is an orbit closure under *some* finitely generated linear algebraic matrix group reduces to deciding whether $Z$ is the orbit closure of a point under its full symmetry group $\mathrm{Sym}(Z) = \{A \in \mathrm{GL}_d(\overline{\mathbb{Q}}) : A(Z) = Z\}$, which reduces to the first-order theory of real-closed fields over $\overline{\mathbb{Q}} \cap \mathbb{R}$ (Ait El Manssour et al., 2026, Section 1.1).
- For the inverse **implicit** problem (given explicit generators $M_1, \dots, M_s$ and a starting point $\bm{v}$, compute polynomials defining $\overline{\langle M_1, \dots, M_s \rangle \cdot \bm{v}}$), Derksen, Jeandel, and Koiran (2005) gave an algorithm over $\mathbb{Q}$, and Nosan et al. (2022) provided an elementary procedure.
- Ait El Manssour, Kenison, Shirmohammadi, Varonka, and Worrell (POPL 2026, `arXiv:2407.04626v3`, Theorem 1.4 / Theorem 2) solve both Group Determination and Orbit-Closure Determination for **commutative** $s$-generated algebraic matrix groups in $\mathbf{PSPACE}$ (space $(d \log b)^{O(1)}$ and time $(mb)^{\mathrm{poly}(d)}$) via semisimple–unipotent decomposition, lattice quotient bounds, and first-order quantifier elimination over real-closed/algebraically closed fields, while leaving the non-commutative case open.

In the primary source ([arXiv:2407.04626](https://arxiv.org/abs/2407.04626)), the authors state verbatim: "We leave open the question of determining whether a variety is an orbit closure of a point under an $s$-generated algebraic matrix group (without the requirement of commutativity)."

## Sources

- Rida Ait El Manssour, George Kenison, Mahsa Shirmohammadi, Anton Varonka, and James Worrell (2026), *Determination Problems for Orbit Closures and Matrix Groups*, *Proceedings of the ACM on Programming Languages* 10(POPL):1615–1640, Article 56 ([arXiv:2407.04626v3](https://arxiv.org/abs/2407.04626), [DOI: 10.1145/3776698](https://doi.org/10.1145/3776698)), Abstract, Section 1.1, and Section 4.
