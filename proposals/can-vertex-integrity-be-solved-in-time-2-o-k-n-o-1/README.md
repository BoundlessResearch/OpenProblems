# Can Vertex Integrity be solved in time $2^{O(k)}n^{O(1)}$, where $k$ is the vertex integrity?

## Question

The vertex integrity $\mathrm{vi}(G)$ of a graph $G$ is $\min_{S\subseteq V(G)}\big(|S|+\max_C|C|\big)$, where the maximum is taken over the connected components $C$ of $G-S$ (with $\max_C|C| = 0$ when $S = V(G)$). Is there an algorithm that, given $G$ on $n$ vertices and an integer $k$, decides whether $\mathrm{vi}(G)\le k$ in time $2^{O(k)}n^{O(1)}$?

## Known

Hanaka, Lampis, Vasilakis, and Yoshiwatari ("Parameterized Vertex Integrity Revisited", `arXiv:2402.09971v2`; MFCS 2024, `LIPIcs.MFCS.2024.58`), Section 8, state verbatim: *"The main question that remains open is whether the slightly super-exponential k^{O(k)} n^{O(1)} algorithm, where k is the vertex integrity itself, can be improved to single-exponential. Although we have given such an algorithm for the more restricted parameter vertex cover, we conjecture that for vertex integrity the answer is negative."* The $k^{O(k)}n$ algorithm is due to Drange, Dregi, and van 't Hof; Hanaka et al. give $2^{O(\mathrm{vc})}n^{O(1)}$ for the vertex cover number and $\mathrm{W}[1]$-hardness for treedepth. The question asks for the positive side (which the authors expect to be false); an ETH-based lower bound ruling out $k^{o(k)}n^{O(1)}$-time (equivalently $2^{o(k\log k)}n^{O(1)}$-time) algorithms would refute it.

Das et al. ("Solving Vertex Integrity Faster than $2^n$", `arXiv:2609.33779`, September 2026) rule out $2^{o(n)}$ algorithms under ETH and give an $O(1.9602^n)$ algorithm, which does not settle the parameterized complexity in terms of $k$. Related site entries: `CS-B-NET-0038` and `CS-F-ALG-0021` mention vertex integrity. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Parameterized Vertex Integrity Revisited (arXiv:2402.09971)](https://arxiv.org/abs/2402.09971)
- [Parameterized Vertex Integrity Revisited (MFCS 2024, LIPIcs.MFCS.2024.58)](https://doi.org/10.4230/LIPIcs.MFCS.2024.58)
- [Solving Vertex Integrity Faster than $2^n$ (arXiv:2609.33779)](https://arxiv.org/abs/2609.33779)
