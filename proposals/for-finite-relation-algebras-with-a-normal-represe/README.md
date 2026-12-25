# For finite relation algebras with a normal representation, is it decidable whether the network satisfaction problem is solved by $k$-consistency?

## Question

Let $\mathbf A$ be a finite relation algebra. A representation $\mathfrak B$ of $\mathbf A$ is normal if it is square ($1^{\mathfrak B}=B^2$), fully universal (every atomic closed $\mathbf A$-network is satisfiable in $\mathfrak B$) and homogeneous (every isomorphism between finite substructures extends to an automorphism). For such a representation, $\mathrm{NSP}(\mathbf A)$ is the problem $\mathrm{CSP}(\mathfrak B)$ of deciding whether a finite $\mathbf A$-network is satisfiable, and $\mathrm{NSP}(\mathbf A)$ is solved by $k$-consistency if the $(k,k+1)$-consistency procedure accepts exactly the satisfiable networks. Is there an algorithm that, given a finite relation algebra $\mathbf A$ with a normal representation, decides whether $\mathrm{NSP}(\mathbf A)$ is solved by the $k$-consistency procedure for some $k\in\mathbb N$?

## Known

Bodirsky and Knäuer (Network Satisfaction Problems Solved by k-Consistency, arXiv:2304.12871v2, October 2025; short version at ICALP 2023; journal version in Int. J. Algebra Comput. 36(2), 2026) prove that it is undecidable whether $\mathrm{NSP}(\mathbf A)$ of a finite relation algebra can be solved by the $k$-consistency procedure for some $k$ (and for each fixed $k\ge3$), and state in the abstract: "For the important class of finite relation algebras A with a normal representation, however, the decidability of this problem remains open." They show that the question is decidable, even in polynomial time in the number of atoms, for symmetric relation algebras with a flexible atom. Related entry: CS-F-LOG-0049 (the Bodirsky–Pinsker conjecture on CSPs of reducts of finitely bounded homogeneous structures). arXiv searches (titles network satisfaction; abstracts relation algebra with consistency; abstracts normal representation with relation algebra) and a web search in December 2026 found no resolution.

## Sources

- [Network Satisfaction Problems Solved by k-Consistency](https://arxiv.org/abs/2304.12871)
