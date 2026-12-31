# Read-Only Depth-First Search on General Graphs Using cn Working Bits for c < 1

## Question

In the classical **read-only memory ($\mathrm{ROM}$)** model for graph algorithms, the input graph $G = (V, E)$ on $n = |V|$ vertices and $m = |E|$ edges is stored in read-only adjacency-list memory, the output traversal/tree is emitted to write-only output memory, and space complexity measures the number of bits of writable auxiliary working memory. Can depth-first search ($\mathrm{DFS}$) on general graphs $G$ be implemented in the $\mathrm{ROM}$ model (in linear or polynomial time) using only $c n$ bits of working space for some constant $c < 1$?

**Open Problem (`LIPIcs.ESA.2018.13`, Abstract & Section 1):** *"In sharp contrast, for BFS and DFS, to the best of our knowledge, there are no algorithms in ROM that use even $O(n^{1-\epsilon})$ bits of extra space; in fact, implementing DFS using $cn$ bits for $c<1$ has been mentioned as an open problem."*

## Known

From the source abstract (arXiv:2504.19547):

> "We call a graph $G$ separable if a balanced separator can be computed for $G$ of size $O(n^c)$ with $c<1$."


- Asano et al. (ISAAC 2014) and Elmasry, Hagerup, and Kammer (STACS 2015) gave polynomial-time / nearly linear-time $\mathrm{ROM}$ $\mathrm{DFS}$ algorithms using $O(n)$ bits ($c > 1$), later tightened to $n + o(n)$ working bits by Hagerup (2020) and via Reingold/Barnes reachability at higher polynomial runtime.
- Chakraborty, Mukherjee, Raman, and Satti (`LIPIcs.ESA.2018.13`) showed that relaxing $\mathrm{ROM}$ slightly to allow in-place permutation of adjacency lists yields $O(\lg n)$-bit $\mathrm{DFS}$ in $O(n^3 \lg n)$ time, and circular-list head updates yield linear-time $\mathrm{DFS}$ in $n + O(\lg n)$ bits.
- Recent 2025–2026 results address orthogonal models and do not break the $< n$ working-bit barrier for general graphs in $\mathrm{ROM}$: Elberfeld et al. (`arXiv:2504.19547`, ISAAC 2025) rely on constructing an augmented succinct encoding of separable graphs, Czumaj, Sohler, and Walzer (`arXiv:2509.05132`, ESA 2025) study sublinear property testing of $\mathrm{DFS}$ discovery numbers, and Cheung, Tsai et al. (`arXiv:2612.02143`, Dec 2026) establish an $O(n^{3/2} \log n)$ vs. $\Omega(n^2)$ single-pass streaming space separation.

## Sources

- Sankardeep Chakraborty, Anish Mukherjee, Venkatesh Raman, and Srinivasa Rao Satti, "A Framework for In-place Graph Algorithms", *26th Annual European Symposium on Algorithms (ESA 2018)*, LIPIcs Vol. 112, pp. 13:1–13:16, [doi:10.4230/LIPIcs.ESA.2018.13](https://doi.org/10.4230/LIPIcs.ESA.2018.13); extended version [arXiv:1711.09859](https://arxiv.org/abs/1711.09859), Abstract and Section 1.
