# Is the discrete subspace Orbit Problem decidable?

## Question

Given a square matrix $M\in\mathbb Q^{d\times d}$, a vector $x\in\mathbb Q^d$ and a subspace $V\subseteq\mathbb Q^d$ of arbitrary dimension (presented as $V=\ker B$ for a rational matrix $B$), is there a single algorithm that always halts and decides whether there exists $n\in\mathbb N$ with $M^nx\in V$? No bound on the dimension $d$, the target dimension, or the running time is imposed.

## Known

Samuel Everett ('Deciding subspace reachability problems with application to Skolem's Problem', arXiv:2410.06528, October 2024, revised August 2025) studies the discrete and continuous subspace reachability (Orbit) problems as higher-dimensional generalisations of Kannan and Lipton's Orbit Problem (which is the special case of a single target point and is decidable in polynomial time). He gives a geometric decision procedure for a restricted class of instances and states: "The decidability of both problems remains open, and in fact the problems generalize the discrete and continuous versions of Skolem's Problem." The frontier is well mapped: Chonev, Ouaknine and Worrell decide the case of target subspaces of dimension at most $3$ (in arbitrary ambient dimension), and Bacik and Varonka ('On the Subspace Orbit Problem and the Simultaneous Skolem Problem', arXiv:2601.18349, LICS 2026) decide the case of target dimension logarithmic in the inherent dimension of the orbit (with an $\mathrm{NP}^{\mathrm{RP}}$ bound over the rationals) and prove Skolem-hardness when the target dimension is linear; the smallest open target dimension is $4$, and reaching a $4$-dimensional subspace of $\mathbb Q^5$ is equivalent to the open order-$5$ rational Skolem Problem. The codimension-$1$ case is equivalent to the Skolem Problem for linear recurrences. Related site entries: the fixed dimension-$4$ target case is CS-D-VER-0010; the semialgebraic dimension-$4$ orbit problem is CS-F-CPLX-0058; the integer-recurrence Skolem problem is CS-F-CPLX-0031; the continuous Skolem problem is CS-D-VER-0004. Two arXiv title/abstract searches ('orbit problem' with 'decidable'; the MMDA/Skolem families) and a web search (December 2026) found no resolution of the general case; a 2026 decidability result of Holden and Renner concerns the point Orbit Problem over the function field $\mathbb Q(X)$, a different setting.

## Sources

- [Deciding subspace reachability problems with application to Skolem's Problem](https://arxiv.org/abs/2410.06528)
- [On the Subspace Orbit Problem and the Simultaneous Skolem Problem](https://arxiv.org/abs/2601.18349)
