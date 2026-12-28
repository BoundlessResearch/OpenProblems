# Is counting $M$-partitions of graphs in FP or #P-complete for every symmetric matrix $M\in\{0,1,*\}^{D\times D}$ (Dyer–Goldberg–Richerby conjecture)?

## Question

Let $M\in\{0,1,*\}^{D\times D}$ be a symmetric matrix. An $M$-partition of a graph $G=(V,E)$ is a map $f\colon V\to D$ such that for distinct vertices $u,v$, if $uv\in E$ then $M_{f(u),f(v)}\neq0$, and if $uv\notin E$ then $M_{f(u),f(v)}\neq1$. The problem #$M$-partitions asks, given $G$, for the number of $M$-partitions of $G$. Is it true that for every finite $D$ and every symmetric $M$, #$M$-partitions is either computable in polynomial time or #P-complete (under polynomial-time Turing reductions)? More specifically, does #$M$-partitions always have the same complexity as #List-$M$-partitions, that is, is it #P-complete exactly when $M$ has a derectangularising sequence and in FP otherwise?

## Known

Dyer, Goldberg and Richerby (Discrete Applied Mathematics 213 (2016), arXiv:1407.7799) prove the dichotomy for $|D|=4$ by a computer-assisted case analysis and state: "We conjecture that the dichotomy also holds for |D|>4. More specifically, we conjecture that, for any symmetric matrix M in {0,1,*}^{D×D}, the complexity of counting M-partitions is the same as the related problem of counting list M-partitions" (their Conjectures 2 and 10). For $|D|\le3$ the dichotomy is due to Hell, Hermann and Nevisi; for pure matrices (only $0$ and $*$, or only $1$ and $*$) #$M$-partitions counts graph homomorphisms of $G$ or its complement and the Dyer–Greenhill dichotomy applies. For the list version Göbel, Goldberg, McQuillan, Richerby and Yamakami (CCC 2014, arXiv:1306.5176) prove that #List-$M$-partitions is #P-complete if $M$ has a derectangularising sequence and in FP otherwise, for every $D$. The authors note that the techniques behind the Dyer–Greenhill and Bulatov dichotomies do not seem to apply, since the input class (complete graphs with edges and non-edges as two relations) is restricted; the case analysis could in principle be extended to $5\times5$ matrices. $M$-partitions were introduced by Feder, Hell, Klein and Motwani; the decision version also lacks a full dichotomy. As for every dichotomy of this kind, the statement holds trivially if FP = #P. arXiv (title and abstract phrasings) and web searches in December 2026 found no resolution.

## Sources

- [Counting 4×4 Matrix Partitions of Graphs (Dyer, Goldberg, Richerby; arXiv:1407.7799)](https://arxiv.org/abs/1407.7799)
- [Counting list matrix partitions of graphs (Göbel, Goldberg, McQuillan, Richerby, Yamakami; arXiv:1306.5176)](https://arxiv.org/abs/1306.5176)
