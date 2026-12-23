# Are there no $n^{d-1}$ conflict-free queens on $\mathbb{Z}_n^d$ when $n$ has a prime divisor below $2^d$?

## Question

A queen on the modular torus $\mathbb{Z}_n^d=(\mathbb{Z}/n\mathbb{Z})^d$ moves parallel to any nonzero direction $u\in\{-1,0,1\}^d$ at arbitrary length; two distinct positions $x,y$ are in conflict (attack each other) if $x-y=t\cdot u$ for some scalar $t\in\mathbb{Z}/n\mathbb{Z}$ and such a direction $u$. A placement of queens is conflict-free (independent) if no two of them attack each other. Is it true that for every dimension $d\ge2$ and every $n\ge2$ divisible by some prime $p<2^d$, there is no conflict-free placement of $n^{d-1}$ queens on $\mathbb{Z}_n^d$?

## Known

Kada Williams (arXiv:2404.18237, "Torus Queen Independence", 2024; v4 2026) studies the maximum number of conflict-free queens on $\mathbb{Z}_n^d$. From the abstract: "We conjecture and partially prove that no $n^{d-1}$ queens on $\mathbb{Z}_n^d$ are conflict-free if $n$ is divisible by a prime less than $2^d$." The case $d=2$ is Pólya's 1918 theorem (no $n$ conflict-free queens on $\mathbb{Z}_n^2$ when $n$ is a multiple of $2$ or $3$). In the other direction, extending Monsky (1989), the paper constructs $(n-c)n^{d-2}$ conflict-free queens on $\mathbb{Z}_n^d$ for a constant $c=c(d)$. The general prime-divisor obstruction is only partially proved. arXiv title and phrase searches and a web search in December 2026 found no full resolution. Related entry: Costas arrays whose dots are non-attacking queens (CS-B-WIRE-0027), a different queens problem.

## Sources

- [Torus Queen Independence](https://arxiv.org/abs/2404.18237)
