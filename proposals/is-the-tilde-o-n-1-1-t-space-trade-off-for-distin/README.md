# Is the $\tilde{O}(n^{1+1/t})$ space trade-off for distinguishing $q$-colorable from $q^t$-colorable graphs in random-order streams optimal?

## Question

For integers $q\ge 3$ and $t\ge 2$, Assadi, Sundaresan and Yazdanyar give a single-pass random-order streaming algorithm that uses $\tilde{O}(n^{1+1/t})$ bits of space and distinguishes graphs with $\chi(G)\le q$ from graphs with $\chi(G)>q^t$. Is this trade-off optimal? Formally, for every $q\ge 3$, $t\ge 2$ and $\varepsilon>0$, is it true that no family of single-pass randomized streaming algorithms that distinguishes $\chi(G)\le q$ from $\chi(G)>q^t$ on random-order streams (for all $n\ge q^t+1$, with success probability at least $2/3$) can use $O(n^{1+1/t-\varepsilon})$ bits of space?

## Known

Assadi, Sundaresan and Yazdanyar, "Coloring Graphs with Few Colors in the Streaming Model" (SODA 2026, arXiv:2510.18177), Section 1.2 Open Problem 3 asks whether the $n^{1+1/t}$-space trade-off is optimal; the abstract confirms the random-order $\tilde{O}(n^{1+1/t})$ upper bound ($q,t\ge 2$) and leaves optimality open, with no 2025–2026 resolution found. The site entry CS-E-STRM-0104 is single-pass semi-streaming coloring of 3-colorable graphs in the adversarial order (a different question), and CS-E-STRM-0073 concerns matching passes/accuracy. Caveat: the statement is restricted to $q\ge 3$ (the $q=2$ case is trivial), as in the source.

## Sources

- [Coloring Graphs with Few Colors in the Streaming Model](https://arxiv.org/abs/2510.18177)
