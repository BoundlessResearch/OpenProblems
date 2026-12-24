# Is the Coester–Tudose bound $D_k$ the exact deterministic competitive ratio for chasing sets of size at most $k$?

## Question

A player starts at a point $s_0$ of a metric space. At each time $t$ a set $S_t$ with $1\le|S_t|\le k$ is revealed and the player must move to a point of $S_t$, paying the distance moved. Let $D_1=1$ and $D_{k+1}=2D_k+\sqrt{8+8D_k}+3$. Is there, for every $k\ge1$, a deterministic online algorithm whose total cost on every request sequence is at most $D_k$ times the optimal offline cost (strict ratio, no additive constant)?

## Known

Coester and Tudose (arXiv:2605.10927v1, May 2026) give an $O(2^k)$-competitive deterministic algorithm, closing the old $\Omega(2^k)$ versus $O(k2^k)$ gap, prove that every deterministic algorithm has ratio at least $D_k$ (Theorem 3), and write: "We conjecture that D_k is exactly tight for all k >= 1. We prove that this indeed holds for k = 3." $D_2=9$ was known to be optimal (Chrobak and Larmore 1991); $k=1$ is trivial. Their bound also applies to $k$-taxi and collective tree exploration. Related entry: the $k$-server conjecture (CS-D-OS-0003). The Drive check's arXiv searches (title "chasing" with "small sets", "metrical service systems", "layered graph traversal") and a web search in December 2026 found no resolution.

## Sources

- [Chasing Small Sets Optimally Against Adaptive Adversaries](https://arxiv.org/abs/2605.10927)
