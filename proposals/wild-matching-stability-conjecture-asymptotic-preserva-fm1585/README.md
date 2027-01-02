# Wild-Matching Stability Conjecture: Asymptotic Preservation of Multicolor Ramsey Growth Rates Under a Wild Maximum Matching

## Question

Let $G$ be a fixed connected graph with at least one edge and $G \notin \{P_{2}, P_{3}, P_{4}\}$. Prove or refute Conjecture 2.2: as $k \to \infty$,
$$r_{M}(G; k) = r(G; k)^{1 + o(1)}.$$
In particular, determine whether this asymptotic stability holds for super-polynomial multicolor Ramsey functions such as $G = K_{3}$ (where $r(K_{3}; k)$ grows exponentially in $k$), or construct a connected graph $G \notin \{P_{2}, P_{3}, P_{4}\}$ for which a wild maximum matching strictly changes the asymptotic growth rate.

## Known

For finite simple graphs $G_{1}, \dots, G_{k}$, the **wild-matching Ramsey number** $r_{M}(G_{1}, \dots, G_{k})$ (written $r_{M}(G; k)$ when all $G_{i} = G$) is the smallest integer $n$ such that in every $k$-edge-coloring of $K_{n} \setminus M$, where $M$ is a maximum matching of $K_{n}$ colored "wild" (usable as any color), there exists a color $i \in [k]$ and a copy of $G_{i}$ whose edges are all either wild or color $i$. Motivated by Angell's puzzle ($r_{M}(3,4) = 8 < 9 = r(3,4)$) and Lesgourgues, Liebenau, and Taylor (2025, `arXiv:2505.01034`, who showed $r_{M}(4,5) = r(4,5) = 25$), Crawford et al. establish exact values and bounds across cliques, cycles, stars, and matching-immune graphs:
- For small paths, a wild maximum matching collapses linear multicolor growth to a constant: $r_{M}(P_{3}; k) = 3$ and $r_{M}(P_{4}; k) = 4$, whereas $r(P_{3}; k) = k + O(1)$ and $r(P_{4}; k) = 2k + O(1)$.
- For every connected graph $G$ not contained in $P_{4}$, Lemma 2.1 rules out constant collapse ($r_{M}(G; k) > 2 \lfloor k/4 \rfloor$ for $k \ge 4$).
- Using 2-universal families (Lemma 2.3) and a leaf-pruning lift (Lemma 2.4), Theorem 2.5 proves that whenever a connected graph $G \not\subseteq P_{4}$ has polynomial multicolor Ramsey growth $r(G; k) = k^{\alpha + o(1)}$ for some $\alpha > 0$, the wild-matching Ramsey number preserves the exponent: $r_{M}(G; k) = k^{\alpha + o(1)}$.
- Exact values and sharp bounds include $r_{M}(4,4) = 15$ (Theorem 3.1), $r_{M}(3,3,3) = 15$ with a unique extremal coloring $C_{14}(1,4,7)$ (Theorem 3.2), $r_{M}(C_{3}, C_{t}) = t$ for $t \ge 4$ (Theorem 4.3), $k^{2} - k + 2 \le r_{M}(C_{4}; k) \le k^{2} - k + 4$ for prime powers $k - 1$ (Theorem 4.4), and $r_{M}(S_{t_{1}}, \dots, S_{t_{k}}) = \sum_{i=1}^{k}(t_{i} - 2) + 3$ (Theorem 5.1).

However, for connected graphs $G$ whose classical multicolor Ramsey number $r(G; k)$ grows super-polynomially in $k$ (such as complete graphs $K_{s}$ for $s \ge 3$ or general non-bipartite graphs), whether a wild maximum matching can alter the asymptotic growth rate remains completely open.

Primary source open-problem quote: > "Can a wild maximum matching change the asymptotic growth rate of the multicolor Ramsey number?"

## Sources

- [Wild-matching Ramsey numbers (arXiv:2612.40025)](https://arxiv.org/abs/2612.40025)
