# Log-Linearity of alpha-Weight-Balanced Binary Trees for Hypersuccinct Tree Compression

## Question

For rational balance parameter $\alpha \in (0, 1/3]$, is the class $\mathcal{T}(\mathcal{W}_\alpha)$ of $\alpha$-weight-balanced binary trees ($\mathrm{BB}[\alpha]$-trees) *log-linear*, meaning there exists a constant $c_\alpha > 0$ such that the number $|\mathcal{T}_n(\mathcal{W}_\alpha)|$ of $\alpha$-weight-balanced binary trees with $n$ internal nodes satisfies
$$\lg |\mathcal{T}_n(\mathcal{W}_\alpha)| = c_\alpha n + o(n)?$$

## Known

From the source abstract (arXiv:2104.13457):

> "We present a new universal source code for distributions of unlabeled binary and ordinal trees that achieves optimal compression to within lower order terms for all tree sources covered by existing universal codes."


A binary tree $t$ is $\alpha$-weight-balanced ($\mathrm{BB}[\alpha]$) if at every internal node $v$ with left and right subtrees $t_\ell[v]$ and $t_r[v]$, both $|t_\ell[v]| + 1 \ge \alpha (|t[v]| + 1)$ and $|t_r[v]| + 1 \ge \alpha (|t[v]| + 1)$ hold. For $\alpha \in (0, 1/3]$, balanced splits ensure $|\mathcal{T}_n(\mathcal{W}_\alpha)| \ge 1$ for every $n \ge 0$, whereas for $\alpha > 1/3$ already $n = 2$ has $|\mathcal{T}_2(\mathcal{W}_\alpha)| = 0$.

Munro, Nicholson, Seelbach Benkner, and Wild (ESA 2021 / arXiv:2104.13457v2, Appendix F, Example F.1) prove that $\mathcal{T}(\mathcal{W}_\alpha)$ is fringe-hereditary, heavy-twigged, and worst-case fringe-dominated. While they can model the uniform distribution over $\mathcal{T}_n(\mathcal{W}_\alpha)$ as a fringe-dominated fixed-size source to prove universality of the hypersuccinct code, showing that $\mathcal{T}(\mathcal{W}_\alpha)$ is directly a *tame uniform-subclass source* requires establishing log-linearity of $|\mathcal{T}_n(\mathcal{W}_\alpha)|$. Unlike unrestricted binary trees, the size-dependent split restriction $\min\{\ell + 1, n - \ell\} \ge \alpha(n + 1)$ obstructs direct supermultiplicativity ($c_{n+m}$ vs $c_n c_m$), leaving the asymptotic growth rate $c_\alpha$ open.

## Sources

- J. Ian Munro, Patrick K. Nicholson, Louisa Seelbach Benkner, and Sebastian Wild, *Hypersuccinct Trees -- New universal tree source codes for optimal compressed tree data structures and range minima*, ESA 2021 / arXiv:2104.13457v2 (Sep 2021), Appendix F (Example F.1), https://arxiv.org/abs/2104.13457
