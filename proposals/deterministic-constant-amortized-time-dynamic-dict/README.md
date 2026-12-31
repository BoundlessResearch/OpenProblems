# Deterministic Constant-Amortized-Time Dynamic Dictionaries in Polynomial Space for Longer Keys (Sundar 1991)

## Question

Consider the deterministic dynamic dictionary problem in the cell-probe model of Yao (1981) with capacity $N \ge 2$ keys of length $w \ge \log_2 N$ bits and memory consisting of $S$ cells of $w$ bits each, supporting `insert`, `delete`, and `lookup` operations. When $w = O(\log N)$, a trie using $N^{1+\varepsilon}$ cells already achieves $O(1/\varepsilon)$ worst-case time per operation.

**Open Problem (`arXiv:2612.15100v1`, Section 7; Sundar 1991):** For longer keys (i.e., general word lengths $w \ge \log_2 N$ beyond $O(\log N)$ bits), does there exist a deterministic dynamic dictionary using $S \le N^k$ cells of space (polynomial in $N$, for some constant $k$) that achieves $O(1)$ amortized cell probes per operation?

## Known

From the source abstract (arXiv:2612.15100):

> "For a fixed set of keys, such a deterministic structure exists, by a classical theorem of Fredman, Komlós and Szemerédi."


- Yingchareonthawornchai and Zuzic (`arXiv:2612.15100v1`, Dec 2026) resolved the linear-space ($S = O(N)$) question of Sundar (1991) and Pătraşcu–Thorup (2013) negatively in the cell-probe model: for keys of $2\lceil\log_2 N\rceil$ bits in $O(N)$ cells, any deterministic membership structure incurs $\Omega(\log\log\log N)$ amortized cell probes per operation, and they classify all key lengths $w$ for which $O(1)$ amortized time is possible in $O(N)$ cells (namely $w \le \log_2 N + O(\log\log N)$ and $w = N^{\Omega(1)}$ via dynamic fusion trees).
- With mildly superlinear space $S = N^{1+\varepsilon}$ and $w = 2\lceil\log_2 N\rceil$, their lower bound yields $\Omega(\log\log(1/\varepsilon))$ amortized probes, whereas a trie achieves $O(1/\varepsilon)$ time for $w = O(\log N)$.
- Sundar (FOCS 1991) originally proved an $\Omega(\log(\log N / \log b))$ amortized lower bound under a restricted multilevel hashing / refresh-cost model and posed the existence of a constant-amortized-time polynomial-space deterministic dictionary in full generality. Whether polynomial space $N^k$ enables $O(1)$ amortized time for longer keys (such as $w = \omega(\log N)$ up to $N^{o(1)}$) remains open.

## Sources

- Sorrachai Yingchareonthawornchai and Goran Zuzic, "Constant-Time Dynamic Dictionaries Need Randomness", [arXiv:2612.15100v1](https://arxiv.org/abs/2612.15100), Dec 2026, Section 2 and Section 7.
- Rajamani Sundar, "A lower bound for the dictionary problem under a hashing model", *Proc. 32nd IEEE Symposium on Foundations of Computer Science (FOCS)*, 1991, pp. 612–621.
