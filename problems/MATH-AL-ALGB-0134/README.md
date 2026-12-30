# Dimension of Truncated Discrete Polyharmonic Functionals Commuting with Reparametrizations

## Question

Motivated by pushforwards of $k$-jet differentials in the Demailly–Semple tower, Chaput, Dos Santos Ferreira, and Féray (`arXiv:2611.30506v1`, 2026) study functionals $\varphi : E^n \to E$ commuting with right-composition (reparametrizations),
$$\varphi(f_1 \circ \gamma, \dots, f_n \circ \gamma) = \varphi(f_1, \dots, f_n) \circ \gamma \qquad (\forall f_1,\dots,f_n, \gamma \in E).$$
While they completely classify algebraic solutions when $E = \mathbb{C}[T]_0$ (polynomials vanishing at $0$) via iterated semi-products $[f_1 : f_2] = \int f_1' f_2$, the problem remains open in the truncated jet ring $E = \mathbb{C}[T]_0/(T^\ell)$ (as well as in $C^\infty(\mathbb{R})_0$).

Through polarization, classifying algebraic reparametrization-commuting functionals reduces to classifying multilinear solutions $\varphi(T^{x_1},\dots,T^{x_n}) = c(x_1,\dots,x_n) T^{x_1+\dots+x_n}$, whose coefficient function $c$ on the truncated positive discrete orthant
$$\Omega^n_\ell = \{(x_1,\dots,x_n) \in \mathbb{Z}_{>0}^n : x_1 + \dots + x_n \le \ell\}$$
must satisfy the truncated discrete polyharmonic recurrence
$$\left(\sum_{i=1}^n x_i\right) c(x_1,\dots,x_n) = \sum_{i=1}^n x_i\, c(x_1,\dots,x_i + k,\dots,x_n) \qquad \forall k \ge 1,\ x_1+\dots+x_n + k \le \ell.$$
Denoting the $\mathbb{C}$-vector space of such solutions by $\mathcal{S}^n_\ell$ (**Conjecture 5.1**, `conj:truncated_solutions`): is it true that for every integer $n \ge 1$ and every $\ell \ge \binom{n+1}{2}$,
$$\dim_{\mathbb{C}}(\mathcal{S}^n_\ell) = n!\, ?$$
(Note: Sections 1.4.2 and 5 print $< \ell$ in the set-builder display of $\Omega^n_\ell$, while footnote 2, the recurrence bound $x_1+\dots+x_n \le \ell - k$, Proposition 5.1 at $\ell = 3$, Proposition 5.2 at $\ell = 6$, Section 5.1.3 at $\ell = 10$, and the Corollary on p. 25 all use the closed simplex $x_1+\dots+x_n \le \ell$, corresponding to $\mathbb{C}[T]_0/(T^{\ell+1})$.)

## Known

- **Complete untruncated and formal-series characterization**: For $E = \mathbb{C}[T]_0$ (Section 3, Theorem 3.1; Section 4, Theorem 4.1) and for multilinear functionals on formal power series $\mathbb{C}[[T]]_0$ (Section 9.1.2, Proposition 9.4), the iterated semi-products $\varphi_\sigma(f_1,\dots,f_n) = [f_{\sigma(1)} : \dots : f_{\sigma(n)}]$ (and general maps $\sigma : \{1,\dots,m\} \to \{1,\dots,n\}$ in the algebraic case) form a basis of the invariant functionals, and the multilinear space has dimension $n!$. The $n!$ rational functions $c_\sigma(x_1,\dots,x_n) = \prod_{j=1}^n \frac{x_{\sigma(j)}}{\sum_{m=j}^n x_{\sigma(m)}}$ restrict to linearly independent elements of $\mathcal{S}^n_\ell$ for $\ell \ge \binom{n+1}{2}$, giving $\dim(\mathcal{S}^n_\ell) \ge n!$.
- **Small arities proved ($n = 2, 3$; degree $\le 3$)**: Chaput, Dos Santos Ferreira, and Féray prove Conjecture 5.1 for $n = 2$ and all $\ell \ge 3$ (Proposition 5.1, plus an independent Ore-algebra proof in Lemma 5.3 / Corollary 5.4) and for $n = 3$ and all $\ell \ge 6$ via a computer-assisted $16 \times 15$ minor factorization over $\mathbb{Z}[i_1,i_2,i_3]$ (Proposition 5.2). Consequently, all algebraic functionals on truncated jets of total degree $2$ or $3$ are linear combinations of iterated semi-products.
- **Evidence for $n = 4$**: In Section 5.1.3, they verify $\dim(\mathcal{S}^4_{10}) = 24$ (a $196$-equation system in $210$ variables) and check invertibility of a $120 \times 120$ extension minor for all $(i_1,i_2,i_3,i_4)$ summing to at most $17$ as well as random integer samples in $[1, 1000]$.
- **Open status (through December 2026)**: First posted on arXiv in November 2026 (`arXiv:2611.30506v1`). Searches across arXiv and mathematical literature through December 2026 find no proof of Conjecture 5.1 for $n \ge 4$ and no complete classification of algebraic functionals commuting with reparametrizations on $\mathbb{C}[T]_0/(T^\ell)$ or $C^\infty(\mathbb{R})_0$.

In the primary source ([arXiv:2611.30506](https://arxiv.org/abs/2611.30506)), the authors state verbatim: "Finding a complete description of algebraic solutions in these settings is still open."

## Sources

- Pierre-Emmanuel Chaput, David Dos Santos Ferreira, and Valentin Féray, *Functionals commuting with reparametrizations*, [`arXiv:2611.30506v1`](https://arxiv.org/abs/2611.30506) (November 2026; Abstract, Section 1.4.2, and Section 5, Conjecture 5.1).
