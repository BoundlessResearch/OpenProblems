# Asymptotic Kissing Number Growth of Craig's Lattices $A_{p-1}^k$

## Question

For a prime $p$ and integer $k \ge 1$, let $A_{p-1}^k \subseteq \mathbb{Z}^p$ be Craig's lattice, defined as the coefficient embedding of the principal ideal $(X - 1)^k \subseteq \mathbb{Z}[X]/(X^p - 1)$ in $\mathbb{Z}^p$ (equivalently, the image of $\mathbb{Z}^p$ under $k$ applications of the cyclic difference operator $(u_i) \mapsto (u_{(i-1)\bmod p} - u_i)$), which lies in the $(p-1)$-dimensional zero-sum hyperplane $\langle v, \mathbf{1}_p \rangle = 0$.

Does the kissing number $\kappa(A_{p-1}^k)$ (the number of shortest nonzero vectors in $A_{p-1}^k$ under the Euclidean norm) grow subexponentially as $e^{\Theta(\sqrt{n})}$ in dimension $n = p - 1$ when $k \approx \sqrt{p}$ (for instance, at $k = \lfloor \sqrt{p} \rfloor$ or $k = \lfloor \sqrt{p/2} \rfloor$)?

> "Based on this data, we pose the open question whether the kissing number of $A_{p-1}^k$ with $k \approx \sqrt{p}$ grows like $e^{\Theta(\sqrt{n})}$ in dimension $n = p - 1$."
> — Léo Ducas, Julian Nowakowski, and Ailsa Robertson, *On the Kissing Number of Craig's Lattice and Spherical List Decoding* (`arXiv:2611.22441v1`, Abstract).

The formalization in [SC1365.lean](../../Boundless/Problems/Curated/SC1365.lean) defines [`cyclicMulXSubOne`](../../Boundless/Problems/Curated/SC1365.lean#L43), [`InCraigLattice`](../../Boundless/Problems/Curated/SC1365.lean#L47), [`normSq`](../../Boundless/Problems/Curated/SC1365.lean#L51), and [`IsCraigMinimalSet`](../../Boundless/Problems/Curated/SC1365.lean#L55), and states both [`CraigLatticeKissingSubexponential`](../../Boundless/Problems/Curated/SC1365.lean#L62) ($k = \lfloor \sqrt{p} \rfloor$) and [`CraigLatticeKissingHalfSqrt`](../../Boundless/Problems/Curated/SC1365.lean#L72) ($k = \lfloor \sqrt{p/2} \rfloor$), together with sanity proofs [`cyclicMulXSubOne_sum_zero`](../../Boundless/Problems/Curated/SC1365.lean#L81) and [`inCraigLattice_sum_zero`](../../Boundless/Problems/Curated/SC1365.lean#L124) verifying that every vector in $A_{p-1}^k$ ($k \ge 1$) has coordinate sum $0$.

## Known

From the source abstract (arXiv:2611.22441):

> "Craig's lattices $A_{p-1}^k$ are a family of lattices with large kissing numbers, i.e., relative to their dimension $n = p-1$, they contain a large number of shortest nonzero vectors."


- Craig's lattices $A_{p-1}^k$ (Craig, 1978) are among the densest known explicit lattice families in high dimensions; by Elkies' theorem and Bachoc's results, they achieve record asymptotic packing density among explicit algebraic constructions at $k \approx \frac{p}{2 \ln p}$, while spherical list-decoding applications study smaller $k$.
- Ducas, Nowakowski, and Robertson (`arXiv:2611.22441v1`, Nov 2026) compute exact and lower-bound kissing numbers of $A_{p-1}^k$ for primes up to $p \le 73$ and analyze the $k \approx \sqrt{p}$ and $k \approx \sqrt{p/2}$ regimes (Sections I.A, III.D–E, Figs. 3 and 5). Their numerical data suggest $\ln \kappa(A_{p-1}^k) = \Theta(\sqrt{n})$, motivating the open question above.
- Concurrent 2026 work by Laarhoven and Kominers (`arXiv:2609.13608v2`, Oct 2026) and by Bennett, Hhan, Li, and Stephens-Davidowitz (`arXiv:2610.14380v1`, Oct 2026) establishes $e^{\Theta(\sqrt{n})}$-scale kissing number bounds for modified superlattices / $K_f$-type constructions, leaving the exact asymptotic kissing number of Craig's original lattice family $A_{p-1}^k$ at $k \approx \sqrt{p}$ open.

## Sources

- Léo Ducas, Julian Nowakowski, and Ailsa Robertson, *On the Kissing Number of Craig's Lattice and Spherical List Decoding*, `arXiv:2611.22441v1` [cs.IT], 17 Nov 2026, Abstract & Sections I.A, II.3, III.D–E, https://arxiv.org/abs/2611.22441.
- Thijs Laarhoven and Scott Duke Kominers, *A lattice family with kissing numbers $\tau(\mathcal{L}_n) \ge e^{2 \sqrt{n}}$*, `arXiv:2609.13608v2`, Oct 2026, https://arxiv.org/abs/2609.13608.
- Huck Bennett, Minki Hhan, Zihan Li, and Noah Stephens-Davidowitz, *Lattices with Large Kissing Number from Local Density*, `arXiv:2610.14380v1`, Oct 2026, https://arxiv.org/abs/2610.14380.
