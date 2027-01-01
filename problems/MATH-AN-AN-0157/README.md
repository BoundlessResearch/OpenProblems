# Triangular-Plus-Strictly-Singular Decomposition of Bounded Operators on the Kalton-Peck Space

## Question

Determine whether every bounded linear operator $T \in L(Z_{2})$ can be written as $T = T_{0} + S$, where $T_{0} \in L(Z_{2})$ satisfies $T_{0}(\ell_{2}) \subseteq \ell_{2}$ and $S \in L(Z_{2})$ is strictly singular; or construct a bounded linear operator $T \in L(Z_{2})$ that is not a strictly singular perturbation of any triangular operator on $Z_{2}$.

## Known

Let $\mathrm{KP} : \ell_{2} \to c_{0}$ denote the homogeneous Kalton-Peck map defined coordinatewise by $(\mathrm{KP}\,x)_{n} = 2 x_{n} \log(|x_{n}| / \|x\|_{2})$ for $x_{n} \neq 0$ and $(\mathrm{KP}\,x)_{n} = 0$ for $x_{n} = 0$. The real Kalton-Peck space
$$Z_{2} = \{ (u, x) \in c_{0} \times \ell_{2} \mid u - \mathrm{KP}\,x \in \ell_{2} \}, \qquad \|(u, x)\| = \|u - \mathrm{KP}\,x\|_{2} + \|x\|_{2},$$
renormed with an equivalent complete norm, is the canonical non-trivial twisted Hilbert space fitting into the short exact sequence $0 \to \ell_{2} \to Z_{2} \to \ell_{2} \to 0$, where $\ell_{2}$ embeds as the canonical closed uncomplemented subspace $\{(a, 0) : a \in \ell_{2}\}$. In `arXiv:2608.02126v2`, Das, Ferenczi, and Rosendal prove that the real Kalton-Peck space $Z_{2}$ is even in the sense of Ferenczi-Galego (no hyperplane of $Z_{2}$ carries a complex structure) and therefore $Z_{2}$ is not linearly isomorphic to its hyperplanes, resolving the long-standing Kalton-Peck hyperplane conjecture via the Kalton-Swanson symplectic form, the Castillo-Gonzalez-Pino Fredholm theorem, and a bounded-operator mod-2 path lemma.

However, the structural classification of the full algebra $L(Z_{2})$ of bounded linear operators on $Z_{2}$ remains unresolved. Call a bounded linear operator $T \in L(Z_{2})$ **triangular** with respect to the twisted decomposition if it leaves the natural Hilbertian subspace invariant, i.e., $T(\ell_{2}) \subseteq \ell_{2}$. Recall that $S \in L(Z_{2})$ is **strictly singular** if no restriction of $S$ to an infinite-dimensional closed subspace of $Z_{2}$ is an isomorphic embedding. Johnson, Lindenstrauss, and Schechtman (1980) asked whether every bounded operator on $Z_{2}$ decomposes as a triangular operator plus a strictly singular perturbation; while that property would have implied that $Z_{2}$ is even, Das, Ferenczi, and Rosendal establish evenness by symplectic parity methods without resolving the operator decomposition question itself.

Primary source open-problem quote: > "Although we know now that $Z_{2}$ is indeed even, the original question in [20] remains open. Question 7.7 (Johnson-Lindenstrauss-Schechtman). Is every operator on $Z_{2}$ a strictly singular perturbation of a triangular operator on $Z_{2}$?"

## Sources

- [Kalton-Peck space is not isomorphic to its hyperplanes (arXiv:2608.02126)](https://arxiv.org/abs/2608.02126)
