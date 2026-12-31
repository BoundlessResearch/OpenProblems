# Induction Criteria for Symmetric Quiver Orbit Closure Relations

## Question

Let $\mathcal{A} = \mathrm{k}\mathcal{Q}/I$ be a symmetric quiver algebra over $\mathrm{k} = \mathbb{C}$ equipped with an anti-involution $\sigma$ on vertices and arrows, and fix $\varepsilon \in \{+1, -1\}$ together with a $\sigma$-symmetric dimension vector $\mathbf{d}$ and a non-degenerate $\varepsilon$-quadratic space $(V, \langle -, - \rangle)$ (meaning $\langle -, - \rangle|_{V_i \times V_j} = 0$ if $j \neq \sigma(i)$ and $\langle v, w \rangle = \varepsilon \langle w, v \rangle$). Let $R(\mathcal{A}, V)$ be the representation variety with base-change action by $\mathrm{GL}^{\bullet}(V) = \prod_{i \in \mathcal{Q}_0} \mathrm{GL}(V_i)$, let $R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon} = \{M \in R(\mathcal{A}, V) \mid M^{\star} + M = 0\}$ be the subvariety of $\varepsilon$-representations (orthogonal for $\varepsilon = +1$, symplectic for $\varepsilon = -1$), and let $G^{\bullet}(V, \langle -, - \rangle) = G(V, \langle -, - \rangle) \cap \mathrm{GL}^{\bullet}(V)$ be the group of graded isometries.

Under what structural assumptions on $(\mathcal{A}, \sigma, \varepsilon, \mathbf{d})$ are symmetric orbit closures induced by non-symmetric orbit closures, i.e., when does
$$
\overline{G^{\bullet}(V, \langle -, - \rangle) \cdot M} = \overline{\mathrm{GL}^{\bullet}(V) \cdot M} \cap R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon}
$$
hold for every $M \in R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon}$, equivalently when does the symmetric degeneration order $\le_{\deg}^{\varepsilon}$ coincide with the restriction of the usual degeneration order $\le_{\deg}$ on $R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon}$?

More generally (in the Magyar–Weyman–Zelevinsky fixed-point setup of Remark 2.5, Eq. (2.1)), given a complex algebraic variety $X$ with an action of a group $G \le E^{\times}$ (for a finite-dimensional associative $\mathbb{C}$-algebra $E$ with anti-involution $f \mapsto f^{\ast}$) and compatible involutions $\rho : G \to G$, $\Delta : X \to X$ satisfying $\Delta(g \cdot \Delta x) = g^{\rho} \cdot x$ and $\mathrm{Stab}_G(x) = \mathrm{Span}_{\mathrm{k}}(\mathrm{Stab}_G(x))^{\times}$ for $x \in X^{\Delta}$, under what conditions does
$$
\overline{G \cdot x} \cap X^{\Delta} = \overline{G^{\rho} \cdot x} \quad \text{for all } x \in X^{\Delta}?
$$

In addition, two concrete sub-conjectures posed in Boos–Cerulli Irelli (2022, Section 6) remain open:
1. **Conjecture 6.1 (Seesaw irreducible components):** For the Seesaw algebra $\mathcal{A}_n$, does $\le_{\deg}^{\varepsilon} \iff \le_{\deg}$ hold whenever $M$ and $N$ lie in the same irreducible component $I$ of $R(\mathcal{A}_n, V)^{\langle -, - \rangle, \varepsilon}$?
2. **Conjecture 6.2 (Type $C$ Borel orbit closures):** For $\varepsilon = -1$ (type $C$), are $B(\varepsilon)$-orbit closures of $2$-nilpotent matrices $\mathcal{N}^{(2)}(\varepsilon) \subset \mathrm{Lie}(\mathrm{Sp}_n)$ always induced by type $A$ ($B$-orbit closures in $\mathcal{N}^{(2)}$)?

## Known

- **Orbits are always induced:** Derksen–Weyman and Boos–Cerulli Irelli showed that symmetric orbits themselves are obtained by restriction: $G^{\bullet}(V, \langle -, - \rangle) \cdot M = \mathrm{GL}^{\bullet}(V) \cdot M \cap R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon}$ for every $M \in R(\mathcal{A}, V)^{\langle -, - \rangle, \varepsilon}$, and more generally $G \cdot x \cap X^{\Delta} = G^{\rho} \cdot x$ under the Magyar–Weyman–Zelevinsky hypotheses.
- **Positive results for symmetric Dynkin type $A$ quivers (without relations):** Boos and Cerulli Irelli (2025, Theorem 7.1) proved that for symmetric quivers of finite type (symmetric type $A_n$ without relations), symmetric degenerations are induced by type $A$ degenerations and $\le_{\deg}^{\varepsilon}$ agrees with $\le_{\mathrm{Ext}}^{\varepsilon}$ and $\le_{\deg}$. Kinser, Lanini, and Rajchgot (2025) further linked the equivariant geometry and orbit closure containment of finite-type symmetric type $A$ quiver varieties to symmetric varieties $\mathrm{GL}(n)/K$ ($K = O_n, \mathrm{Sp}_n$).
- **Counterexample for representation-finite algebras with relations (Seesaw algebra):** In Boos–Cerulli Irelli (2022, Proposition 4.2, Corollary 4.3, Corollary 5.2), the representation-finite Seesaw algebra $\mathcal{A}_n = \mathrm{k}\mathcal{Q}/(\gamma^2, a_l^{\ast} a_l)$ ($n \in \{2l, 2l+1\}$) gives an explicit counterexample in type $D$ ($\varepsilon = +1$, $n = 2l$ even): explicit representations $M, N$ satisfy $M \le_{\deg} N$ while $G(1) \cdot M$ and $G(1) \cdot N$ have the same codimension in $R(1)$, so $M \not\le_{\deg}^{\varepsilon} N$. Consequently, $B(1)$-orbit closures of $2$-nilpotent matrices in type $D$ are not induced by type $A$.
- **Further open candidates:** In Boos–Cerulli Irelli (2025), it is conjectured that induction holds for representation-directed symmetric algebras, and asked whether it holds for representation-finite symmetric algebras whose indecomposable representations are all rigid.

In the primary source ([arXiv:2107.10559](https://arxiv.org/abs/2107.10559)), the authors state verbatim: "However, when it comes to orbit closure relations, it is so far an open question under which assumptions they are induced."

## Sources

- Magdalena Boos and Giovanni Cerulli Irelli, "Symmetric degenerations are not in general induced by type A degenerations," *Rendiconti di Matematica e delle sue Applicazioni* (7), Vol. 43 (2022), 133–149 ([arXiv:2107.10559](https://arxiv.org/abs/2107.10559)).
- Magdalena Boos and Giovanni Cerulli Irelli, "On degenerations and extensions of symplectic and orthogonal quiver representations," *Arkiv för Matematik* 63 (2025), 61–115, DOI: 10.4310/ARKIV.2025.v63.n1.a3 ([arXiv:2106.08666](https://arxiv.org/abs/2106.08666)).
- Ryan Kinser, Martina Lanini, and Jenna Rajchgot, "Equivariant geometry of symmetric quiver orbit closures," 2025 ([arXiv:2410.06929](https://arxiv.org/abs/2410.06929)).
