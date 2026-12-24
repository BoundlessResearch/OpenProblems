# The complexity of the $k$-level in three dimensions: close the gap between $O(nk^{3/2})$ and $nk\cdot2^{\Omega(\sqrt{\log k})}$

## Question

In an arrangement of $n$ (non-vertical, general-position) planes in $\mathbb{R}^3$, a vertex lies on the $k$-level if exactly $k$ of the planes pass strictly below it. Let $f_k(n)$ be the maximum number of $k$-level vertices over all such arrangements of $n$ planes; by symmetry $f_k(n) = f_{n-3-k}(n)$ on $0 \le k \le n-3$ (with $f_0(n) = f_{n-3}(n) = O(n)$), so we restrict to $1 \le k \le \lfloor (n-3)/2 \rfloor$ for $n \ge 5$ (covering the asymptotic regime up to $k \le \lfloor n/2 \rfloor$ for $n \ge 6$). By point-plane duality this is the maximum number of $k$-sets of $n$ points in $\mathbb{R}^3$. Determine the asymptotic order of $f_k(n)$ for $1 \le k \le \lfloor (n-3)/2 \rfloor$: close the gap between the best known upper bound $O(nk^{3/2})$ and the best known lower bound $nk\cdot2^{\Omega(\sqrt{\log k})}$.

## Known

Sharir and Ziv ("On the Complexity of the $k$-Level in Arrangements of Pseudoplanes", `arXiv:1903.07196v2`, SoCG 2019) open with the verbatim framing: *"A classical open problem in combinatorial geometry is to obtain tight asymptotic bounds on the maximum number of $k$-level vertices in an arrangement of $n$ hyperplanes in $d$ dimensions (vertices with exactly $k$ of the hyperplanes passing below them)."* In three dimensions, the best known upper bound for planes is $O(nk^{3/2})$ (Sharir, Smorodinsky, and Tardos, *Discrete Comput. Geom.* 26(2):195–204, 2001), while the best known lower bound for $1 \le k \le \lfloor n/2 \rfloor$ is $nk\cdot 2^{\Omega(\sqrt{\log k})}$ (Tóth, *Discrete Comput. Geom.* 26(2):187–194, 2001; note that this lower bound is not stated in the `arXiv:1903.07196` abstract). Sharir and Ziv prove $O(nk^{5/3})$ for the more general case of pseudoplanes.

This two-parameter $f_k(n)$ problem is distinct from existing site entries: `CS-F-CG-0005` (*What is the tight maximum number of halving planes in three dimensions?*, $h_3(n)$ with bounds $O(n^{5/2})$ vs. $\Omega(n^2 e^{c\sqrt{\log n}})$) concerns only the fixed middle case $k = (n-3)/2$ (odd $n$). It is also distinct from the planar (2D) $k$-set / halving-lines problem (`CS-F-CG-0014`), where classically the gap was $O(nk^{1/3})$ vs. $ne^{\Omega(\sqrt{\log n})}$ and two unrefereed late-2026 non-arXiv AI-assisted/AI-generated claims have recently appeared — OpenAI (`https://doi.org/10.83295/4m9p-c3uy`, Sept 25, 2026, $h(n) = O(n^{4/3-\varepsilon_0})$) and Qiyuan Gu (`https://hexagonmath.org/2612.02442v1`, Dec 15, 2026; updated to `v2` Dec 18, 2026, `https://hexagonmath.org/2612.02442v2`, Lean 4 kernel-checked, declared primarily AI-generated, claiming $h(n) = n^{1+o(1)}$ and $O_\varepsilon(nk^\varepsilon)$ for $1 \le k \le n/2$) — while `hexagon:2612.02442v1` explicitly leaves 3D open (`Question 1.5`). arXiv and web searches in December 2026 found no improvement to either 3D bound.

## Sources

- [On the Complexity of the k-Level in Arrangements of Pseudoplanes (arXiv:1903.07196)](https://arxiv.org/abs/1903.07196)
- [Tóth, Point Sets with Many k-Sets (DCG 26(2):187–194, 2001)](https://doi.org/10.1007/s004540010022)
- [Sharir, Smorodinsky & Tardos, An Improved Bound for k-Sets in Three Dimensions (DCG 26(2):195–204, 2001)](https://doi.org/10.1007/s00454-001-0005-3)
