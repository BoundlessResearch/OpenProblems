# What is the asymptotic number of labelled graphs of treewidth at most $k$ for $k\ge3$?

## Question

Let $T_{n,k}$ be the number of labelled simple graphs on the vertex set $\{1,\dots,n\}$ with treewidth at most $k$. For fixed $k\ge3$, determine the asymptotic behaviour of $T_{n,k}$ as $n\to\infty$. For $k\le2$ it has the form $T_{n,k}\sim c_k\,n^{-5/2}\gamma_k^n\,n!$. Is there a formula of the same shape $c_k\,n^{\alpha_k}\gamma_k^n\,n!$ for $k\ge3$, and with which constants?

## Known

Zou, Wang, Chang, Wang and Kuželka (arXiv:2612.00871v1, Section 1): "Our algorithm computes T_{n,k} exactly for each fixed k, whereas the asymptotic enumeration of graphs of treewidth at most k remains open for k >= 3". Castellví, Drmota, Noy and Requilé (arXiv:2301.00194, abstract): "The asymptotic enumeration of graphs of tree-width at most t is wide open for t≥3." Forests ($k=1$) were counted classically (Rényi: $T_{n,1}\sim e^{1/2}n^{n-2}$). Series-parallel graphs ($k=2$) were counted by Bodirsky, Giménez, Kang and Noy (2007): $T_{n,2}\sim g\,n^{-5/2}\gamma^n n!$ with $\gamma\approx9.07$. For general $k$, Castellví et al. quote the bounds $(2^k k n/\log k)^n\lesssim T_{n,k}\lesssim(2^k k n)^n$ up to lower-order terms, the lower bound being due to Baste, Noy and Sau. Castellví et al. prove that the number of labelled $j$-connected chordal graphs of treewidth at most $t$ is asymptotically $c\,n^{-5/2}\gamma^n n!$, the first non-trivial bounded-treewidth class with solved asymptotics. Zou et al. compute $T_{n,k}$ exactly in polynomial time for each fixed $k$. Neither source conjectures a specific asymptotic form for $k\ge3$, so this is a determine-the-asymptotics problem. Answering it requires at least the exponential growth rate $\gamma_k=\lim(T_{n,k}/n!)^{1/n}$ and the polynomial correction. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Exact Counting and Sampling of Labeled Graphs of Bounded Treewidth with MSO Properties](https://arxiv.org/abs/2612.00871)
- [Chordal graphs with bounded tree-width](https://arxiv.org/abs/2301.00194)
