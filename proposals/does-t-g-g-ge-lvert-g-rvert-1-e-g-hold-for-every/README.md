# Does $t(G,g)\ge\lVert g\rVert_1^{|E(G)|}$ hold for every graph $G$ and every doubly nonnegative kernel $g$?

## Question

Let $g$ be a bounded symmetric measurable nonnegative function on $[0,1]^2$ (equivalently, in the finite case, a symmetric entrywise-nonnegative positive-semidefinite matrix) with $\lVert g\rVert_1=\int_{[0,1]^2}g(x,y)\,dx\,dy$. Such a $g$ is called doubly nonnegative: entrywise nonnegative and of nonnegative spectrum (positive semidefinite). For a graph $G$ with vertices $v_1,\dots,v_n$ and edge set $E(G)$, let $t(G,g)=\int_{[0,1]^n}\prod_{\{v_i,v_j\}\in E(G)}g(x_i,x_j)\,dx_1\cdots dx_n$ be the homomorphism density. Is it true that $t(G,g)\ge\lVert g\rVert_1^{|E(G)|}$ for every graph $G$ and every doubly nonnegative $g$?

## Known

Sidorenko (arXiv:1905.08210, "Inequalities for doubly nonnegative functions", EJC 2021) states the conjecture (abstract): "We conjecture that $t(G,g) \geq \left\lVert g \right\rVert^{|E(G)|}$ holds for any graph $G$ and any function $g$ with nonnegative spectrum." He proves it for complete graphs, unicyclic and bicyclic graphs, and graphs with $5$ vertices or fewer. Unlike the classical Sidorenko conjecture (which concerns bipartite $G$ and arbitrary nonnegative kernels), this variant allows ALL graphs $G$ but restricts $g$ to be doubly nonnegative. Important status note: the September-2026 counterexample to the CLASSICAL Sidorenko conjecture (OpenAI math release; Valency entry 10.83295/cky2-5cvk) uses a graph adjacency matrix, which is entrywise nonnegative but NOT positive semidefinite, hence not a doubly nonnegative kernel; it therefore does NOT disprove this doubly-nonnegative (PSD) version, which remains open. arXiv title and phrase searches and a web search in December 2026 found no proof or disproof (recent related work includes arXiv:2607.02260 on spectral transfer for Sidorenko-type inequalities, which does not settle it). Related entries: asymmetric vs classical Sidorenko property (CS-F-GRPH-0288) and the critical exponent of doubly nonnegative matrices (CS-F-SCI-0019).

## Sources

- [Inequalities for doubly nonnegative functions](https://arxiv.org/abs/1905.08210)
