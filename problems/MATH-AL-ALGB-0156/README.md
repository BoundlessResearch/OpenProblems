# General Enumeration of Skew Morphisms of Finite Cyclic Groups of Composite Non-φ-Coprime Order

## Question

A *skew morphism* of a finite group $B$ is a permutation $\varphi : B \to B$ fixing the identity such that for every $x \in B$ there exists an integer $i_x$ satisfying $\varphi(xy) = \varphi(x)\varphi^{i_x}(y)$ for all $y \in B$. Let $\mathrm{Skew}(n)$ denote the number of skew morphisms of the finite cyclic group $\mathbb{Z}_n$.

Kovács and Nedela (2017, 2021) enumerated $\mathrm{Skew}(p^e)$ for all odd primes $p$ and proved that $\mathrm{Skew}(nm) = \mathrm{Skew}(n)\,\mathrm{Skew}(m)$ whenever $n$ and $m$ are *$\varphi$-coprime*, meaning $\gcd(n, m) = \gcd(n, \varphi(m)) = \gcd(\varphi(n), m) = 1$ (where $\varphi$ denotes Euler's totient function). Martin Bachratý (`arXiv:2604.20590v1`) completed the prime-power case by proving $\mathrm{Skew}(2^e) = (7 \cdot 4^{e-2} + 8)/6$ for all $e \ge 3$.

What is a general closed-form or recursive enumeration formula for $\mathrm{Skew}(nm)$ when $\gcd(n, m) = 1$ but $n$ and $m$ are **not** $\varphi$-coprime (for example, $n = p^a$ and $m = q^b$ with distinct primes $p < q$ dividing $q - 1$), completing the enumeration of skew morphisms for all finite cyclic groups $\mathbb{Z}_n$?

> "The remaining open question is to determine $\mathrm{Skew}(nm)$ when $n$ and $m$ are coprime but not $\phi$-coprime. The challenge here is twofold: not every direct product of a skew morphism of $\mathbb{Z}_n$ and a skew morphism of $\mathbb{Z}_m$ need be a skew morphism of $\mathbb{Z}_{nm}$, and conversely, there may exist skew morphisms of $\mathbb{Z}_{nm}$ that do not decompose as such a product. A resolution of this problem would complete the enumeration of skew morphisms for all finite cyclic groups."
> — Martin Bachratý, *Enumeration of skew morphisms of cyclic 2-groups* (`arXiv:2604.20590v1`, Section 7 Remarks).

*(Staged prose-only: asking for a structural closed-form/recursive enumeration formula governing non-decomposable skew morphisms of arbitrary coprime non-$\varphi$-coprime cyclic groups $\mathbb{Z}_{nm}$ is an open mathematical classification/enumeration program rather than a single fixed-quantifier predicate suitable for formalization as one theorem without inventing a target formula.)*

## Known

From the source abstract (arXiv:2604.20590):

> "A skew morphism of a finite group $B$ is a permutation of $B$ fixing the identity and satisfying $\varphi(xy) = \varphi(x)\varphi^{i_x}(y)$ for some integers $i_x$ indexed by $x \in B$."


- For odd prime powers $p^e$, Kovács and Nedela (2021) gave a complete enumeration of skew morphisms of $\mathbb{Z}_{p^e}$; Bachratý (`arXiv:2604.20590v1`, Apr 2026) resolved the remaining prime-power case $p = 2$ with $\mathrm{Skew}(2^e) = 4\,\mathrm{Skew}(2^{e-1}) - 4$ ($e \ge 4$) and $\mathrm{Skew}(2^e) = (7 \cdot 4^{e-2} + 8)/6$ ($e \ge 3$). Follow-up work `arXiv:2609.17199v1` (Sep 2026) classifies only skew morphisms of skew-type 4 on cyclic $2$-groups and does not address composite non-$\varphi$-coprime orders.
- When $n$ and $m$ are $\varphi$-coprime, $\mathrm{Skew}(nm) = \mathrm{Skew}(n)\,\mathrm{Skew}(m)$ (Kovács–Nedela). Computational census data for $nm \le 2000$ shows $\mathrm{Skew}(nm) = \mathrm{Skew}(n)\,\mathrm{Skew}(m)$ holds if and only if $n$ and $m$ are $\varphi$-coprime, with four exceptions for $nm \le 2000$ where $\mathrm{Skew}(nm) < \mathrm{Skew}(n)\,\mathrm{Skew}(m)$ ($11 \times 25$, $11 \times 75$, $25 \times 31$, $25 \times 33$) and strict excess in all other non-$\varphi$-coprime pairs up to $2000$.
- Only isolated non-$\varphi$-coprime families are solved: $\mathrm{Skew}(pq) = 2(p-1)(q-1)$ when primes $p \mid q - 1$, and $\mathrm{Skew}(4q) = 6q - 6$ ($q \equiv 1 \pmod 4$) or $4q - 4$ ($q \equiv 3 \pmod 4$) for odd primes $q$. General $n = p^a, m = q^b$ and general composite $nm$ remain open.

## Sources

- Martin Bachratý, *Enumeration of skew morphisms of cyclic 2-groups*, `arXiv:2604.20590v1` [math.GR], Apr 2026, https://arxiv.org/abs/2604.20590.
- *Skew morphisms of skew-type 4 on cyclic 2-groups*, `arXiv:2609.17199v1` [math.GR], Sep 2026, https://arxiv.org/abs/2609.17199.
