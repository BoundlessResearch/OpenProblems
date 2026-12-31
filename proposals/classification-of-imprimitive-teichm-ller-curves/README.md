# Classification of Imprimitive Teichmüller Curves and Irreducible Components of W_{d^2}[n] in Genus Two

## Question

Let $\mathcal{M}_2$ denote the moduli space of compact Riemann surfaces of genus $2$. An **elliptic cover** is a ramified holomorphic cover $\pi : X \to E$ from $X \in \mathcal{M}_2$ to an elliptic curve $E \in \mathcal{M}_1$; it is called **primitive** if the induced map on first homology $\pi_* : H_1(X, \mathbb{Z}) \to H_1(E, \mathbb{Z})$ is surjective. For integers $d > 1$ and $n \ge 1$, define the $1$-dimensional algebraic locus $W_{d^2}[n] \subset \mathcal{M}_2$ by
$$W_{d^2}[n] = \left\{ X \in \mathcal{M}_2 \;\middle|\; \begin{array}{l} \exists \text{ a primitive degree } d \text{ elliptic cover } \pi : X \to E \text{ with critical points} \\ x_1 \neq x_2 \in X \text{ such that } \pi(x_1) - \pi(x_2) \text{ has order } n \text{ in } \mathrm{Jac}(E) \end{array} \right\}.$$
Every imprimitive Teichmüller curve in $\mathcal{M}_2$ (not equal to the Weierstrass loci $W_{d^2}$ arising from forms with a double zero) is an irreducible component of some $W_{d^2}[n]$. When $n$ is odd and $d \cdot n > 5$, $W_{d^2}[n]$ admits at least two irreducible components $W_{d^2}^0[n]$ and $W_{d^2}^1[n]$ distinguished by a generalized spin invariant $\epsilon \in \mathbb{Z}/2\mathbb{Z}$.

**Open Problem — Parity Conjecture (`arXiv:1905.09312v2` / *Geom. Topol.* 28, 2024, Conjecture 1.1 & Abstract):**
- *Conjecture 1.1 (Parity conjecture):* *"Provided $(d, n) \neq (2, 1), (3, 1), (4, 1)$ and $(5, 1)$: $W_{d^2}[n]$ is irreducible when $n$ is even, and consists of two irreducible components when $n$ is odd."*
- *Abstract:* *"While the classification of primitive Teichmüller curves in $\mathcal{M}_2$ is complete, the classification of the imprimitive curves, which is related to branched torus covers and square-tiled surfaces, remains open."*

By Theorem 2.1 of Duryev, determining the number of irreducible components of $W_{d^2}[n]$ is equivalent to classifying:
1. $\mathrm{SL}_2(\mathbb{Z})$-orbits in the primitive $n$-torsion locus $A_{d^2}[n]$ inside the square-tiled modular curve $X(d) = (\mathbb{H} \cup \mathbb{Q} \cup \{\infty\}) / \Gamma(d) \cong A_{d^2}$;
2. $\mathrm{SL}_2(\mathbb{Z})$-orbits of type $(d, n)$ square-tiled surfaces (origamis) of genus $2$ in the stratum $\Omega\mathcal{M}_2(1, 1)$;
3. topological equivalence classes of type $(d, n)$ branched torus covers $\pi : \Sigma_2 \to \Sigma_1$ factoring as $\Sigma_2 \xrightarrow{d} \Sigma_1 \xrightarrow{n} \Sigma_1$.

## Known

From the source abstract (arXiv:1905.09312):

> "This work is a contribution to the classification of Teichmüller curves in the moduli space $\M_2$ of Riemann surfaces of genus 2."


- **Complete classification of primitive Teichmüller curves and exceptional small $(d, n)$ cases (`[McM05a]`, `[McM06]`, Duryev `§1`–`§2`):** Primitive Teichmüller curves in $\mathcal{M}_2$ are completely classified by McMullen (the Weierstrass curves $W_D$ for non-square $D \ge 5$, split into $W_D^0, W_D^1$ when $D \equiv 1 \pmod 8$, plus the regular decagon curve in $\Omega\mathcal{M}_2(1,1)$). For forms with a single double zero and $D = d^2$, $W_{d^2}$ has two components for odd $d > 3$ and one for even $d$. For $n = 1$ and $d \le 5$, $W_4[1]$ and $W_9[1]$ are empty, while $W_{16}[1]$ and $W_{25}[1]$ are irreducible.
- **Infinitely many cases settled by Duryev (`Geom. Topol.` 28, 2024, Theorem 1.2, Theorem 1.6, Theorem 1.8 & Theorem A.2):** Extending Huang–Wu–Zhong (`Sci. China Math.` 2020, $d = 2$ and arbitrary $n$), Duryev establishes the Parity Conjecture for all $(d, n)$ satisfying:
  1. $d \in \{2, 3, 4, 5\}$ and arbitrary $n \ge 1$;
  2. $d$ and $n$ both prime with $n > (d^3 - d)/4$; or
  3. $d$ prime and $n > C_d$ for an implicit constant $C_d$ depending on $d$.
  Duryev also proves exact cardinality formulas for $t_{d,n,\epsilon}$ (for all $d$ and $n > 1$), shows the upper bound $|A_{d^2}[n] / \mathrm{SL}_2(\mathbb{Z})| \le \frac{2(d-1)}{3}|\mathrm{PSL}_2(\mathbb{Z}/d\mathbb{Z})|$, and proves (Theorem 1.6 / Theorem 10.2) that for any prime $d$, the **Illumination Conjecture** (cusps of $X(d)$ illuminate all of $X(d)$ except possibly vertices of the square-tiling, established by Duryev for $d \le 5$) implies the Parity Conjecture for all $n > 1$ (while the Parity Conjecture implies the Illumination Conjecture for all $d$ and $n > 1$).
- **2026 status confirmation (`arXiv:2602.21984v1` & related 2026 works):** In *Euler characteristics of $\mathrm{SL}(2, \mathbb{Z})$-orbit graphs of origamis* (February 25, 2026), Jeffreys and Matheus explicitly state Duryev's Parity Conjecture (`Conjecture 1.6`), note that fixed-$n$ / growing-$d$ families (as well as Zmiaikou's $n = 1$ conjecture for even $d$) remain open beyond Duryev's Theorem 1.2, and prove asymptotic growth of orbit-graph Euler characteristics and Teichmüller-curve genera (`Theorems 1.7` and `1.13`) conditionally on the Parity Conjecture. Recent 2026 Teichmüller-curve results — Su and Zhong (`arXiv:2608.01984v1`, Aug 2026, determining the minimal hyperbolic area $3\pi/5$ in genus $2$) and Lee (`arXiv:2609.24587v1`, `arXiv:2609.26903v1`, Sep 2026, classifying algebraically primitive curves in higher-genus hyperelliptic strata) — likewise leave the Parity Conjecture for imprimitive loci $W_{d^2}[n] \subset \mathcal{M}_2$ open.

## Sources

- Eduard Duryev, "Teichmüller curves in genus two: Square-tiled surfaces and modular curves", *Geometry & Topology* 28 (2024), no. 9, 3973–4056 ([doi:10.2140/gt.2024.28.3973](https://doi.org/10.2140/gt.2024.28.3973); [msp.org/gt/2024/28-9/p01.xhtml](https://msp.org/gt/2024/28-9/p01.xhtml)); [arXiv:1905.09312v2](https://arxiv.org/abs/1905.09312) [math.GT], Abstract, Section 1 (Conjecture 1.1, Theorems 1.2–1.3, 1.5–1.9), Section 2 (Theorem 2.1), Section 10, and Appendix A.
- Luke Jeffreys and Carlos Matheus, "Euler characteristics of $\mathrm{SL}(2, \mathbb{Z})$-orbit graphs of origamis", [arXiv:2602.21984v1](https://arxiv.org/abs/2602.21984) [math.GT], Feb 25, 2026, Section 1 (Conjecture 1.6, Theorem 1.7, Theorem 1.13) and Section 6.
- Curtis T. McMullen, "Teichmüller curves in genus two: torsion divisors and ratios of sines", *Inventiones Mathematicae* 165 (2006), no. 3, 651–672 ([doi:10.1007/s00222-006-0511-2](https://doi.org/10.1007/s00222-006-0511-2)).
