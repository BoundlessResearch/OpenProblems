# AW[*]-Hardness of Variable-Parameterized First-Order Model Checking on Hereditary Graph Classes of Unbounded Shrub-Depth

## Question
Let $\mathcal{C}$ be a hereditary class of graphs of unbounded shrub-depth. Must the first-order (FO) model-checking problem restricted to graphs in $\mathcal{C}$ and parameterized by the number of distinct variables in the input formula be $\mathrm{AW}[*]$-hard?

## Known
Jedelský (arXiv:2604.22493v2, 2026) resolves the analogous dichotomy for *monotone* graph classes (FPT iff bounded tree-depth, assuming $\mathrm{FPT} \neq \mathrm{AW}[*]$) and shows that for bounded shrub-depth classes, FO model checking is FPT when parameterized by the number of variables. On the hardness side, Theorem 4.8 establishes $\mathrm{AW}[*]$-hardness whenever $\mathcal{C}$ contains flipped half-graphs of every order or admits a polynomial-time algorithm generating layerwise flips of $tP_t$ in $\mathcal{C}$, leaving open whether the polynomial-time witness-generation hypothesis can be eliminated for arbitrary hereditary classes of unbounded shrub-depth (Conjecture 6.1). Recent progress by Dreier, Mählmann, and Toruńczyk (arXiv:2611.08143v1, November 2026) proves FPT FO model checking on all monadically dependent classes when parameterized by *quantifier rank*, which does not settle variable-count parameterization (since even paths have unbounded shrub-depth and make variable-parameterized FO model checking $\mathrm{AW}[*]$-hard).

In the primary source ([arXiv:2604.22493](https://arxiv.org/abs/2604.22493)), the authors state verbatim: "The first-order (FO) model checking problem asks, given an FO sentence $\phi$ and a graph $G$, whether $G$ is a model of $\phi$."

## Sources
- Jan Jedelský, *On first-order model checking parameterized by the number of variables*, arXiv:2604.22493v2 (April/October 2026), Section 6, Conjecture 6.1 (`https://arxiv.org/abs/2604.22493`).
