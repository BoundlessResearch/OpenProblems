# Does the eigenvalue region of $n\times n$ standardized Laplacians converge to the Agaev–Chebotarev cycloidal region (Chebotarev)?

## Question

A standardized Laplacian of order $n$ is a real $n\times n$ matrix with zero row sums and off-diagonal entries in $[-1/n,0]$; let $\Lambda_n$ be the set of all their eigenvalues. With $\mu=e^{-2\pi i/n}$, $g_s=(1-\mu^s)/n$, $\lambda_k=g_1+\dots+g_k$ ($0\le k\le n-1$), let $S_n=\operatorname{conv}\{\lambda_k,\bar\lambda_k\}$. Does $\Lambda_n$ converge in the Hausdorff distance to the limit $C$ of $S_n$, equivalently does $\sup_{z\in\Lambda_n}\operatorname{dist}(z,S_n)\to0$?

## Known

Equivalently $\Lambda_n$ is the eigenvalue set of stochastic matrices with off-diagonal entries at most $1/n$ (shifted and scaled), a Karpelevich-type region. Agaev and Chebotarev (2005) proved $S_n\subseteq\Lambda_n$ and that $S_n$ converges in the Hausdorff distance to a cycloidal region $C$, and conjectured $\Lambda_n=S_n$; this holds for $n\le3$ and for $n=4$ (computer-assisted proofs of D. Z. Liu and L. Marshall) and fails for every $n\ge5$ (Chebotarev, arXiv:2610.14100). Chebotarev (arXiv:2611.02249, Section 8, problem (4)) asks: "Does $\Lambda_n$ converge to $C$ as well [4, Question 4]?" The height and the tangent directions at $0$ and $1$ of $C$ are inherited by $\Lambda_n$, but the known outer bounds only confine $\Lambda_n$ to a region converging to $[0,1]\times[-1/\pi,1/\pi]$; numerically the caps of $\Lambda_n$ outside $S_n$ have height of order $n^{-3}$, below $d_H(S_n,C)\approx\frac{\pi}{12}n^{-2}$. Related: CS-F-SCI-0017 (doubly stochastic eigenvalue region).

## Sources

- [How the eigenvalue region of standardized Laplacians leaves the 2005 polygon (Chebotarev)](https://arxiv.org/abs/2611.02249)
- [Digraph Laplacian spectra: the 2005 polygon conjecture fails for all orders above four (Chebotarev)](https://arxiv.org/abs/2610.14100)
- [On the spectra of nonsymmetric Laplacian matrices (Agaev, Chebotarev)](https://arxiv.org/abs/math/0508176)
