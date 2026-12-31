# Density Version of the Pseudo-Euclidean Spacetime Chromatic Number Problem in Z^2

## Question

For a subset $I \subseteq \mathbb{Z}^d$, define its upper density by
$$\delta(I) = \limsup_{R \to \infty} \frac{|I \cap [-R, R]^d|}{(2R + 1)^d}.$$
Is it true that for every $\varepsilon > 0$, there exists a positive integer $d \ge 1$ (depending only on $\varepsilon$) such that every set $I \subseteq \mathbb{Z}^2$ with upper density $\delta(I) > \varepsilon$ contains a pair of points $(x, y), (x', y') \in I$ satisfying
$$(x - x')^2 - (y - y')^2 = d^2\,?$$

In `arXiv:2308.16885v3` (Abstract, `main.tex` L101), James Davies states verbatim: *"The density version in $\mathbb{Z}^2$ remains open."* The conjecture is posed formally in Section 1 as **Conjecture 6** (`main.tex` L190–193), immediately followed by the note that a discrete density version of Graham's right-triangle theorem would imply Conjecture 6, which also remains open.

## Known

From the source abstract (arXiv:2308.16885):

> "We observe that an old theorem of Graham implies that for any positive integer $s$, there exists some positive integer $T(s)$ such that every $s$-colouring of $\mathbb{Z}^2$ contains a monochromatic pair of points $(x,y),(x',y')$ with $(x-x')^2 - (y-y')^2 = (T(s))^2$."


- **Coloring version in $\mathbb{Z}^2$ (Graham's theorem)**: Using a theorem of Graham (1980) proved via iterated applications of van der Waerden's theorem, Davies (`arXiv:2308.16885v3`, Theorem 2) observed that for every integer $s \ge 1$, there exists a positive integer $T(s)$ such that every $s$-coloring of $\mathbb{Z}^2$ contains a monochromatic pair $(x, y), (x', y')$ with $(x - x')^2 - (y - y')^2 = (2T(s))^2$, and consequently any finite coloring of $\mathbb{Q}^2$ contains a monochromatic pair at squared pseudo-Euclidean interval $1$ (resolving Kosheleva and Kreinovich's spacetime chromatic-number problem). One cannot replace $d$ by $1$ uniformly in $\mathbb{Z}^2$, because the checkerboard set $\{(x, y) \in \mathbb{Z}^2 : x + y \text{ is even}\}$ has density $1/2$ yet avoids $(x - x')^2 - (y - y')^2 = 1$ modulo $4$.
- **Density version in $\mathbb{Z}^3$ (proved by Davies)**: Introducing an additional spatial coordinate, Davies (`arXiv:2308.16885v3`, Theorem 5; *Acta Arithmetica* 218(1):65–76, 2025) proved an explicit density strengthening in $\mathbb{Z}^3$ via an analogue of the Lovász theta bound on Cayley graphs: if $I \subseteq \mathbb{Z}^3$ has upper density $\delta(I) > (1 + |D_r|/2)^{-1}$, where $D_r = \{(x,y)\in\mathbb{Z}^2 : x^2+y^2=r^2\}$, then $I$ contains a pair with $(x-x')^2 + (y-y')^2 - (z-z')^2 = (r(8r^2)!)^2$. Both Conjecture 6 in $\mathbb{Z}^2$ and the weaker Conjecture 7 (asking only for *some* dimension $m \ge 2$ with $1$ spatial and $m-1$ temporal coordinates) remain open.
- **Measurable continuous analogues in $\mathbb{R}^2$ (2017–2026)**: Bardestani and Mallahi-Karai (2017) established a quantitative measurable density theorem in $\mathbb{R}^2$ showing that any measurable $A \subseteq [0, R]^2$ of density at least $C / \log R$ contains $(x, y), (x', y') \in A$ with $(x - x')^2 - (y - y')^2 = 1$. Vjekoslav Kovač (*Coloring and density theorems for configurations of a given volume*, *Proc. London Math. Soc.* 2026 / `arXiv:2309.09973v2`, Section 1.3, Theorem 4) extended this to measurable density versions of Graham's triangle theorem and multi-edge hyperbolic stars $z, z + a_1 v_1, \dots, z + a_n v_n$ with $v_i$ on $x^2 - y^2 = 1$, while leaving the discrete integer-lattice density question (Davies Conjecture 6 and the discrete density version of Graham's theorem) open.

## Sources

- James Davies (2023 / rev. Nov 2024; *Acta Arithmetica* 218(1):65–76, 2025), *Chromatic number of spacetime* ([arXiv:2308.16885v3](https://arxiv.org/abs/2308.16885)), Abstract and Section 1 (Theorems 2 and 5; Conjectures 6 and 7).
- Vjekoslav Kovač (2023 / rev. 2025; *Proc. London Math. Soc.* 2026), *Coloring and density theorems for configurations of a given volume* ([arXiv:2309.09973v2](https://arxiv.org/abs/2309.09973)), Section 1.3 ("Hyperbolic embeddings").
