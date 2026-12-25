# Can a deterministic polynomial-time algorithm find points polynomially far from a dimension-$n/2$ binary linear code (XOR-Remote-Point)?

## Question

Work over $\mathbb{F}_2$. Given a generator matrix $G\in\mathbb{F}_2^{n\times(n/2)}$, let its column span $L=\{Gz:z\in\mathbb{F}_2^{n/2}\}$ be a linear code of dimension at most $n/2$, and define the remoteness of a point $y\in\mathbb{F}_2^n$ as $\min_{z}\operatorname{dist}(y,Gz)$. Is there a deterministic polynomial-time algorithm $A$ and a constant $\delta>0$ such that for all sufficiently large $n$ and every such $G$, $A$ outputs a point $y$ of remoteness at least $n^{\delta}$ (i.e. $\operatorname{dist}(y,Gz)\ge n^{\delta}$ for every $z$)?

## Known

Alon, Panigrahy and Yekhanin (APPROX-RANDOM 2009, ECCC TR08-065) introduced the Remote Point Problem and gave a deterministic polynomial-time algorithm achieving remoteness $\Omega(n\log k/k)$ for a dimension-$k$ code with $k\le n/2$; for $k=n/2$ this is only $\Omega(\log n)$. They write that they "are not aware of efficient algorithms to generate points ... further away from a given arbitrary linear space of dimension $n/2$", and motivate the problem by Valiant's matrix rigidity: a small explicit set far from every dimension-$n/2$ code gives explicit rigid matrices and hence circuit lower bounds. Li, Ren and Zhong (arXiv:2609.23228, September 2026, Sec. 1.2) record that, following Chen-Li, "the hardness of XOR-Remote-Point, i.e., the original Remote Point Problem considered in [APY09], remains open". The September-2026 paper "Improved Algorithms for the Remote Point Problem" (arXiv:2609.25765) improves the finite-field remoteness to $\Omega((n/\max\{k,\log n\})\log n)$, still only $\Omega(\log n)$ at $k=n/2$; its optimal $n-k$ remoteness is over the rationals, not $\mathbb{F}_2$. No deterministic polynomial-time algorithm is known that reaches remoteness $n^{\delta}$ for dimension $n/2$ over $\mathbb{F}_2$. arXiv and web searches in December 2026 found no resolution. Related site entry: explicit super-logarithmic spiky rank (CS-F-CPLX-0225).

## Sources

- [Deterministic Approximation Algorithms for the Nearest Codeword Problem](https://eccc.weizmann.ac.il/report/2008/065/)
- [Many Proof Complexity Generators Inside One Demi-Bits Generator](https://arxiv.org/abs/2609.23228)
