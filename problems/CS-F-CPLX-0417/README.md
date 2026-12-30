# Distance-k Local Chopping Game Lower Bound for PARITY

## Question

In the $d$-round distance-$k$ (or $k$-local) Chopping Game introduced by Kardeş and Rossman (Conjecture 4.8 in Section 4.3 of *On Top-Down and Local Lower Bounds for $\mathrm{AC^0}$ Circuits*, `arXiv:2609.01759v1`), Spoiler and Duplicator play on pairs $(A, B)$ of subsets of $\{0,1\}^n$, terminating when every $x \in A$ admits a coordinate separating it from all $y \in B$ at Hamming distance $k$ (and symmetrically for $B$, capturing the parity partition for odd $k$). Each round allows Spoiler to chop the active set $A$ down to a subset of size at least $|A|/m$, after which Duplicator selects an arbitrary subset $B' \subseteq B$ and the roles swap.

Does the $d$-round $k$-local Chopping Game require superpolynomial $m = n^{\omega(1)}$ in the regime $d \ll k \ll n$? Specifically (Conjecture 4.8), for every $d \ge 1$ and $c \ge 1$, is there $k_0 \ge 1$ such that for every $k \ge k_0$ and sufficiently large $n$, $\mathrm{Chop}^{=k}_{d,m}(\{0,1\}^n, \{0,1\}^n) \implies m \ge n^c$?

## Known

- Kardeş and Rossman (`arXiv:2609.01759v1`, September 2026) define the $d$-round $k$-local Chopping Game to capture top-down and local lower-bound techniques for bounded-depth circuits ($\mathrm{AC^0}$).
- They prove the conjectured superpolynomial lower bound $m \ge n^{\Omega(k^{1/d}/d)}$ when Spoiler is restricted to *affine* strategies, a restricted class that already realizes the best known upper bounds.
- Extending this $n^{\omega(1)}$ lower bound from affine strategies to arbitrary Spoiler strategies remains open as of December 2026.

In the primary source ([arXiv:2609.01759](https://arxiv.org/abs/2609.01759)), the authors state verbatim: "We put forward a conjecture that the $d$-round $k$-local Chopping Game for $\mathrm{PARITY}$ requires $m = n^{\omega(1)}$ in the regime $d \ll k \ll n$."

## Sources

- [On Top-Down and Local Lower Bounds for AC^0 Circuits (Gülce Kardeş and Benjamin Rossman, arXiv:2609.01759v1, September 2026)](https://arxiv.org/abs/2609.01759)
