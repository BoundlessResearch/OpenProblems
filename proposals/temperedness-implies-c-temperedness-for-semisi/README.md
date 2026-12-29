# Temperedness Implies c-Temperedness for Semisimple Groups Over Local Fields

## Question

Let $G$ be a semisimple algebraic group over a local field $\Omega$ (with fixed Haar measure $dg$), let $\mathfrak{g} = \operatorname{Lie}(G)$ with an operator norm $\|\cdot\|$ on $\operatorname{End}(\mathfrak{g})$, and define the radius function $r(g) := \log \max\{\|\operatorname{Ad}(g)\|, \|\operatorname{Ad}(g^{-1})\|\}$ and balls $G_{<r} := \{g \in G : r(g) < r\}$.

If $V$ is a tempered irreducible unitary representation of $G$, is $V$ necessarily *$c$-tempered* (with respect to the Følner exhaustion $\{G_{<r}\}$), and in particular do there exist $d(V) \in \mathbb{Z}_{\ge 0}$ and $f(V) \in \mathbb{R}_{>0}$ such that for all vectors $v_1, v_2, v_3, v_4 \in V$ (not merely $K$-finite vectors), the asymptotic Schur orthogonality relation
$$\lim_{r \to +\infty} \frac{\int_{G_{<r}} \langle g v_1, v_2 \rangle \overline{\langle g v_3, v_4 \rangle}\, dg}{r^{d(V)}} = \frac{1}{f(V)} \langle v_1, v_3 \rangle \overline{\langle v_2, v_4 \rangle}$$
holds?

## Known

In *On tempered representations* (arXiv:2111.11970v5, 2021/2022, Abstract & Section 1.3, Conjecture 1.2), David Kazhdan and Alexander Yom Din introduce $c$-temperedness (Definition 2.1, formulated via $L^2$ matrix-coefficient averages $M_{v_1,v_2}(F_n) = \int_{F_n} |\langle gv_1, v_2 \rangle|^2\, dg$ rather than pointwise bounds against Harish-Chandra's $\Xi$-function $\Xi_G$, which fail for general non-$K$-finite vectors), show that $c$-temperedness implies temperedness (Section 3 / Remark 1.4), and state Yom Din's conjecture: *"We conjecture that for semisimple groups over local fields temperedness implies c-temperedness."*

Kazhdan and Yom Din prove the weaker $K$-finite version of asymptotic Schur orthogonality (Theorem 1.7), derive a conjugation-average character formula generalizing Harish-Chandra's discrete-series formula (Proposition 1.10), verify Conjecture 1.2 for the slowest-decrease principal series representation (Theorem 1.11), and prove the full conjecture for $G = \mathrm{SL}_2(\mathbb{R})$ and $G = \mathrm{PGL}_2(\Omega)$ for non-Archimedean local fields $\Omega$ of characteristic $0$ and residual characteristic $\neq 2$ (Theorem 1.12). Subsequent work continues this program, including asymptotic Schur orthogonality for Heisenberg groups over local fields (`arXiv:2506.18300`) and an effective explicit version of the Kazhdan–Yom Din character formula by Aizenbud, Gourevitch, Kazhdan, and Sayag (`arXiv:2611.22821`, Nov 2026), while the general conjecture for higher-rank semisimple groups over local fields remains open.
## Sources

- [On tempered representations (Kazhdan and Yom Din, 2021/2022)](https://arxiv.org/abs/2111.11970)
- [Effective and explicit version of the Kazhdan - Yom-Din formula for characters of tempered representations (Aizenbud, Gourevitch, Kazhdan, and Sayag, 2026)](https://arxiv.org/abs/2611.22821)
