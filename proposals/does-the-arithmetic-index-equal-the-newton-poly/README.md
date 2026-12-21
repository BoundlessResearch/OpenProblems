# Does the arithmetic index equal the Newton-polytope index for density-one of the irreducible hypersurfaces with a fixed Newton polytope?

## Question

Let $f\in\mathbb{Z}[x_1,\dots,x_m]$ cut out an irreducible hypersurface $C=C_f$ over $\mathbb{Q}$. Its arithmetic index is $G(C)=\gcd_{n\in D(C)}n$, where $D(C)$ is the set of degrees $[L:\mathbb{Q}]$ of number fields $L$ over which $C$ has a new non-singular point (one not defined over any proper subfield of $L$); equivalently $G(C)$ is the least positive degree of a $\mathbb{Q}$-rational divisor on $C$. Let $I_f\subset\mathbb{Z}_{\ge0}^m$ be the support of $f$ and let the Newton polytope $H=H_f$ be its set of corners (vertices). Define the Newton-polytope index $G(H)=\gcd_{h\in H}\gcd(h_1,\dots,h_m)$, i.e. the gcd of all coordinates of all vertices of $H$. Fix a Newton polytope $H$. Is it true that, as $f$ ranges over the polynomials with $H_f=H$ ordered by the size of their coefficients, the equality $G(C_f)=G(H)$ (together with the companion invariant $\mathcal{E}(C_f)=\mathcal{E}(H)$) holds for a density-one (``almost all') subset of such $f$?

## Known

Beneish and Granville ("Degrees of points on irreducible hypersurfaces", arXiv:2510.16649, 18 Oct 2025) study the set $D(C)$ of degrees carrying new points on an irreducible hypersurface $C/\mathbb{Q}$ and give a new proof that $D(C)$ contains all sufficiently large positive multiples of the index $G(C)$. Because $G(C)$ is hard to compute, they introduce the combinatorial Newton-polytope index $G(H)=\gcd_{h\in H}\gcd(h)$ as a proxy. They prove the equality $G(C_f)=G(H)$ for even-degree hyperelliptic curves (Theorem 1.7(a)) and for a positive proportion of the $f$ with a given support (Theorem 1.8), and state the general density-one equality as Conjecture 1.6: "We conjecture that for almost all $C$ with a given Newton polytope $H$, the index of $H$ equals the index of $C$ and we prove this conjecture for a positive proportion of curves with $H(C)=H$." The paper describes the measure only informally ("ordered by the size of their coefficients, which all vary") and does not fix a precise height/density. No resolution has appeared: the preprint is the only version (October 2025), and arXiv and web searches in December 2026 found no proof, nor does the October 2026 OpenAI release or the Valency list mention it. Related but distinct site entry: MATH-NT-NUM-0028 (Friedberg--Jacquet period problem) concerns unrelated number-theoretic objects.

## Sources

- [Degrees of points on irreducible hypersurfaces](https://arxiv.org/abs/2510.16649)
