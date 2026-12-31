# Is the family of $b$-monotone graphs $(\Gamma,b)$-bounded? (Zaker's conjecture on Grundy and $b$-chromatic numbers)

## Question

Let $\Gamma(G)$ be the Grundy number (the largest number of colours used by a First-Fit colouring) and $b(G)$ the $b$-chromatic number (the largest $k$ for which $G$ has a proper $k$-colouring in which every colour class contains a vertex with a neighbour in every other class). Call $G$ $b$-monotone if $b(H)\le b(G)$ for every induced subgraph $H$ of $G$. Is there a function $f$ such that $\Gamma(G)\le f(b(G))$ for every finite $b$-monotone graph $G$?

## Known

Zaker (arXiv:2003.14233) states this as a conjecture and notes that without $b$-monotonicity no such $f$ exists: his graphs $B_t$ have $\Gamma(B_t)=t+1$ but $b(B_t)=2$, and $B_t$ is not $b$-monotone for $t\ge4$. He proves the conjecture for $K_{t,t}$-free graphs, for every fixed $t$, using a result of Kierstead and Penrice on $(\chi_{FF},\omega)$-boundedness of graphs without the tree $R_k$ and without $K_{t,t}$. Masih and Zaker compare $\Gamma$ and $b$ for $K_{2,t}$-free graphs (Graphs and Combinatorics, 2023). The site entry CS-F-GRPH-0197 is a different problem, FPT algorithms for Grundy colouring. arXiv searches in December 2026 (title query on $b$-monotone, abstract queries on Grundy and $b$-chromatic number bounds) and a web search found no resolution of the general conjecture.

In the primary source ([arXiv:2003.14233](https://arxiv.org/abs/2003.14233)), the authors state verbatim: "We conjecture that the family of ${\rm b}$-monotone graphs is $(\Gamma,b)$-bounded and validate the conjecture for some families of graphs."

## Sources

- [A note concerning the Grundy and b-chromatic number of graphs](https://arxiv.org/abs/2003.14233)
