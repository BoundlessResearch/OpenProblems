# Sharp upper bound $(d-1)N/d$ for $d$-cube-free subsets of $\mathbb{Z}_N$ when $d\mid N$

## Question

Fix integers $d\ge2$ and $N$ with $d\mid N$. For a multiset $S=\{a_1,\dots,a_d\}$ of $d$ elements of $\mathbb{Z}_N$, its projective $d$-cube is $\Sigma^{*}S=\{\sum_{i\in I}a_i:\emptyset\ne I\subseteq\{1,\dots,d\}\}$, the set of sums over nonempty index subsets. A subset $A\subseteq\mathbb{Z}_N$ is $d$-cube-free if no multiset $S$ of size $d$ has $\Sigma^{*}S\subseteq A$. Does every $d$-cube-free $A\subseteq\mathbb{Z}_N$ satisfy $|A|\le\tfrac{(d-1)}{d}N$ whenever $d\mid N$?

## Known

Meng (arXiv:2311.12318, "A note on cube-free problems"; v2 April 2025, Electron. J. Combin. 33(1) (2026) #P1.16) conjectures the bound and writes verbatim: "Inspired by this observation we conjecture that every $d$-cube-free subset of $\mathbb{Z}_N$ has size less than $(d-1)N/d$ where $N$ is divisible by $d$, and we show the tightness of this bound by providing an example $B=\{b\in\mathbb{Z}_N:b\equiv 1,2,\ldots,d-1\pmod{d}\}$." The example $B$ is $d$-cube-free with $|B|=(d-1)N/d$, so the extremal bound is attained with equality (the relation is $\le$; the abstract's "less than" is loose). Meng proves the conjecture when $d$ is the smallest prime factor of $N$ and when $N$ is a prime power, and establishes the $d=3$ bound $2N/3$; the general case is open. A December 2026 arXiv and web search found no resolution (arXiv:2611.23559 treats the different 3-cube-free question). Related site entry: the Erdős–Ginzburg–Ziv zero-sum problem for $\mathbb{Z}_n^3$ (MATH-NT-AC-0019), whose Davenport-constant method underlies the tightness argument here.

## Sources

- [A note on cube-free problems](https://arxiv.org/abs/2311.12318)
