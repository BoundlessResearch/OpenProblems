# External-Memory I/O Lower Bounds for Constant-Factor Approximate k-Nearest Neighbor Search in Hamming Space

## Question

Can the unconditional external-memory I/O lower bounds of Goswami, Jacob, and Pagh for $k$-nearest neighbor ($k$-NN) search in high-dimensional Hamming space—currently proved only for approximation factor $c < 1 + \frac{1}{4k}$—be extended to a constant approximation factor $c = 1 + \Omega(1)$ independent of $k$, providing an unconditional I/O-model analogue of Rubinstein's conditional hardness theorem?

## Known

From Section 6 (Open Problems) of Goswami, Jacob, and Pagh (arXiv:2002.04870v2):

> "The main open problem that we leave is whether our hardness result for Hamming distance can be extended to approximation factor $c = 1 + \Omega(1)$, where the constant in $\Omega(1)$ is independent of $k$."


In the indexability model (with block size $B$), Goswami, Jacob, and Pagh (PODS 2020 / arXiv:2002.04870v2) prove that for $c < 1 + \frac{1}{4k}$ and dimension $d = \Omega(k \log(n/k))$, any indexing scheme for $(c,k)$-NN in Hamming space achieving $\lceil k/\alpha \rceil$ I/Os ($1 \le \alpha \le B$) requires $\Omega\!\left(\left(\frac{1}{2e}\sqrt{\frac{n\alpha}{kB}}\right)^{\alpha}\right)$ blocks of space—so any fixed polynomial space requires $\Omega(k)$ I/Os rather than $\lceil k/B \rceil$. In contrast, for the $\ell_\infty$ metric they obtain the tight threshold $c < 3$, matching a universal $3$-approximate indexing scheme using $n\lceil k/B \rceil$ blocks and $\lceil k/B \rceil$ I/Os.

Notably, Theorem 1.4 of the same paper shows that in the **indexability model**, for *every* fixed constant $c > 1$, applying Kushilevitz–Ostrovsky–Rabani dimension reduction yields a $c$-approximate indexing scheme using $O(n^{O(1/(c-1)^2)} d \lceil k/B \rceil)$ blocks of space and $\lceil k/B \rceil$ I/Os. Thus, an unconditional lower bound for $c = 1 + \Omega(1)$ independent of $k$ cannot hold against arbitrary $n^{O_c(1)}$ polynomial space in the oracle-assisted indexability model; rather, an unconditional analogue of Rubinstein (STOC 2018)—where for every fixed polynomial space/preprocessing exponent $C$ there exists a constant $\varepsilon(C) > 0$ making $(1+\varepsilon)$-NN hard—or lower bounds in the standard non-oracle external-memory I/O model (where Theorem 1.4 incurs an $O(d)$ query overhead) remains open.

## Sources

- Mayank Goswami, Riko Jacob, and Rasmus Pagh, *On the I/O complexity of the k-nearest neighbor problem*, PODS 2020 / arXiv:2002.04870v2 (Apr 2020), Section 1, Section 5, and Section 6, https://arxiv.org/abs/2002.04870
- Aviad Rubinstein, *Hardness of Approximate Nearest Neighbor Search*, STOC 2018 / arXiv:1803.00904, https://arxiv.org/abs/1803.00904
