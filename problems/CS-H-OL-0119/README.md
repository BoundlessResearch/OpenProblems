# Is the Coester–Tudose bound $D_k$ the exact deterministic competitive ratio for chasing sets of size at most $k$?

## Question

A player starts at a point $s_0$ of a metric space. At each time $t$ a set $S_t$ with $1\le|S_t|\le k$ is revealed and the player must move to a point of $S_t$, paying the distance moved. Let $D_1=1$ and $D_{k+1}=2D_k+\sqrt{8+8D_k}+3$. Is there, for every $k\ge1$, a deterministic online algorithm whose total cost on every request sequence is at most $D_k$ times the optimal offline cost (strict ratio, no additive constant)?

## Known

Coester and Tudose (ICALP 2026, LIPIcs Vol. 374, Article 67, pp. 67:1–67:22, July 2026; arXiv:2605.10927v1, May 2026) give an $O(2^k)$-competitive deterministic algorithm, closing the old $\Omega(2^k)$ versus $O(k2^k)$ gap, prove that every deterministic algorithm has ratio at least $D_k$ (Theorem 3), and write: "We conjecture that D_k is exactly tight for all k >= 1. We prove that this indeed holds for k = 3." $D_2=9$ was known to be optimal (Chrobak and Larmore 1991); $k=1$ is trivial. Their results also imply a lower bound for $k$-taxi (Corollary 6) and an upper bound for distributed asynchronous collective tree exploration (Corollary 5). Modelling note: the Lean formalization (`Goal`) quantifies $\forall k\ge1,\,\exists A$ (allowing the algorithm to depend on $k$) over finite metric spaces with order-based deterministic tie-breaking, whereas the paper's general problem statement does not reveal $k$ in advance (Theorem 3 holds even for known $k$). Related entry: the $k$-server conjecture (CS-D-OS-0003). arXiv and web searches in December 2026 found no resolution for $k\ge4$.

## Sources

- [Chasing Small Sets Optimally Against Adaptive Adversaries](https://arxiv.org/abs/2605.10927)
- [Chasing Small Sets Optimally Against Adaptive Adversaries (ICALP 2026, LIPIcs 374)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.67)
