# Uniform Polynomial Kernel Conjecture for Pathwidth-eta Deletion

## Question

For each integer $\eta \ge 0$, the **Pathwidth-$\eta$ Deletion** problem takes an undirected graph $G$ and an integer $k \ge 0$, and asks whether there exists a vertex set $S \subseteq V(G)$ with $|S| \le k$ such that the pathwidth $\mathrm{pw}(G - S)$ is at most $\eta$.

Conjecture 1.2 of Ghazy, Greilhuber, Hartmann, and Sharma (`arXiv:2608.09800v1`, Abstract and Section 1):
Do there exist a universal constant $c \ge 1$ and a computable (or arbitrary) function $g : \mathbb{N} \to \mathbb{N}$ such that for every $\eta \ge 0$, **Pathwidth-$\eta$ Deletion** parameterized by the solution size $k$ admits a polynomial kernel of size $g(\eta) \cdot k^c$?

(In contrast to a *non-uniform* kernel of size $O(k^{c(\eta)})$, the polynomial exponent $c$ must be independent of $\eta$.)

## Known

- **Non-uniform polynomial kernels**: Fomin et al. (FOCS 2012) proved that for every fixed $\eta \ge 0$, $\text{Treewidth-}\eta$ Deletion, $\text{Pathwidth-}\eta$ Deletion, and $\text{Treedepth-}\eta$ Deletion all admit non-uniform polynomial kernels on $O(k^{c(\eta)})$ vertices.
- **Contrast between treewidth and treedepth**: Giannopoulou et al. (ACM TALG 2017) proved that $\text{Treewidth-}\eta$ Deletion does *not* admit a uniform polynomial kernel even when parameterized by the size of a vertex cover $M$ (no kernel of size $O(|M|^{(\eta+1)/2 - \varepsilon})$ for $\eta \ge 2$, under standard complexity assumptions), whereas $\text{Treedepth-}\eta$ Deletion *does* admit a uniform polynomial kernel of size $O(k^c)$ with $c$ independent of $\eta$.
- **Positive uniform-kernel results for pathwidth**: Ghazy, Greilhuber, Hartmann, and Sharma (ESA 2026 / `arXiv:2608.09800v1`, August 2026) proved that $\text{Pathwidth-}\eta$ Deletion admits a uniform polynomial kernel when parameterized by:
  1. the solution size $k$ plus the size of a modulator $M$ such that $G - M$ has bounded treedepth;
  2. the vertex-deletion distance to graphs of pathwidth at most $1$; or
  3. the vertex-deletion distance to graphs of treedepth at most $\eta + 1$.
- **Subsequent structural lower bound and open status (late 2026)**: Greilhuber, Gahlawat, and Hartmann (IPEC 2026 / `arXiv:2610.18719v1`, October 2026) proved that $\text{Pathwidth-}\eta$ Deletion does *not* admit a uniform polynomial kernel when parameterized by the vertex-deletion distance to pathwidth at most $\eta + 1$, ruling out one natural structural parameterization while leaving Conjecture 1.2 (parameterization by solution size $k$) open through December 2026.

In the primary source ([arXiv:2608.09800](https://arxiv.org/abs/2608.09800)), the authors state verbatim: "This leads us to conjecture that Pathwidth-$\eta$ Deletion admits a uniform kernel when parameterizing by the solution size $k$."

## Sources

- Ahmed Ghazy, Jakob Greilhuber, Tim A. Hartmann, and Roohani Sharma, *Where Treewidth and Pathwidth Diverge: Towards a Uniform Kernel for Pathwidth-$\eta$ Deletion*, [`arXiv:2608.09800v1`](https://arxiv.org/abs/2608.09800) (ESA 2026; August 2026; Abstract and Section 1, Conjecture 1.2).
- Jakob Greilhuber, Harmender Gahlawat, and Tim A. Hartmann, *Exploring Minimal Blocking Sets for Kernelization Lower Bounds for $\mathcal{F}$-Minor Deletion*, [`arXiv:2610.18719v1`](https://arxiv.org/abs/2610.18719) (IPEC 2026; October 2026).
