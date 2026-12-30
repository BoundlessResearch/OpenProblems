# Uniqueness of Distance k-Sectors in Finite-Dimensional Euclidean Spaces

## Question

For every dimension $d \ge 1$, every integer $k \ge 2$, and every pair of disjoint, nonempty, closed subsets $P, Q \subset \mathbb{R}^d$ under the Euclidean distance $\mathrm{dist}(z, X) = \inf_{x \in X} \|z - x\|_2$, is the distance $k$-sector of $P$ and $Q$ unique? Equivalently, if $(C_1, \dots, C_{k-1})$ and $(C'_1, \dots, C'_{k-1})$ are tuples of nonempty subsets of $\mathbb{R}^d$ with $C_0 = C'_0 = P$, $C_k = C'_k = Q$, and $C_i = \mathrm{bisect}(C_{i-1}, C_{i+1})$ and $C'_i = \mathrm{bisect}(C'_{i-1}, C'_{i+1})$ for all $1 \le i \le k - 1$ (where $\mathrm{bisect}(X, Y) = \{z \in \mathbb{R}^d : \mathrm{dist}(z, X) = \mathrm{dist}(z, Y)\}$), must $C_i = C'_i$ for every $i$?

## Known

- In *Distance $k$-sectors exist* (`arXiv:0912.4164v1` / *Comput. Geom.* 43(9):713–720, 2010), Keiko Imai, Akitoshi Kawamura, Jiří Matoušek, Daniel Reem, and Takeshi Tokuyama prove existence of at least one distance $k$-sector for every $k \ge 2$ and every two disjoint, nonempty, closed sets $P$ and $Q$ in $\mathbb{R}^d$ (and more generally in proper geodesic metric spaces) via $k$-gradations and the Knaster–Tarski fixed-point theorem, while explicitly conjecturing uniqueness in Euclidean spaces (*Uniqueness remains open*).
- Special cases have been resolved: Asano, Matoušek, and Tokuyama (*Adv. Math.* 212:338–360, 2007) proved existence and uniqueness of the distance trisector ($k = 3$) for two points in $\mathbb{R}^2$ (later shown by Monterde and Ongay in `arXiv:1301.7322v1` / *Geom. Dedicata* 2014 to be transcendental); Kawamura, Matoušek, and Tokuyama proved uniqueness of zone diagrams (and hence trisectors) for finitely many closed positively separated sites in Euclidean spaces; and Fraser, He, Kawamura, López-Ortiz, Munro, and Nicholson (ISAAC 2013, LNCS 8283:612–622) proved uniqueness of the distance $4$-sector of two point sites.
- By contrast, uniqueness fails in general non-Euclidean metrics such as the planar $\ell_1$ metric (where "fat" and asymmetric trisectors exist), and general Euclidean uniqueness for $k \ge 5$ or arbitrary disjoint nonempty closed sets $P, Q \subset \mathbb{R}^d$ remains open.

In the primary source ([arXiv:0912.4164](https://arxiv.org/abs/0912.4164)), the authors state verbatim: "We prove the existence of a distance k-sector for all k and for every two disjoint, nonempty, closed sets P and Q in Euclidean spaces of any (finite) dimension, or more generally, in proper geodesic spaces (uniqueness remains open)."

## Sources

- Keiko Imai, Akitoshi Kawamura, Jiří Matoušek, Daniel Reem, and Takeshi Tokuyama (2009/2010), *Distance $k$-sectors exist*, *Computational Geometry* 43(9):713–720 ([arXiv:0912.4164v1](https://arxiv.org/abs/0912.4164)), Abstract and Section "Uniqueness" (Conjecture).
- Robert Fraser, Meng He, Akitoshi Kawamura, Alejandro López-Ortiz, J. Ian Munro, and Patrick K. Nicholson (2013), *The distance 4-sector of two points is unique*, ISAAC 2013, LNCS 8283:612–622.
