# Can Vertex Integrity be solved in time $2^{O(k)}n^{O(1)}$, where $k$ is the vertex integrity?

## Question

The vertex integrity $\mathrm{vi}(G)$ of a graph $G$ is $\min_{S\subseteq V(G)}\big(|S|+\max_C|C|\big)$, the maximum over the connected components $C$ of $G-S$. Is there an algorithm that, given $G$ on $n$ vertices and $k$, decides whether $\mathrm{vi}(G)\le k$ in time $2^{O(k)}n^{O(1)}$?

## Known

Hanaka, Lampis, Vasilakis and Yoshiwatari, "Parameterized Vertex Integrity Revisited" (arXiv:2402.09971v2), Section 8, quoted verbatim: "The main question that remains open is whether the slightly super-exponential k^{O(k)} n^{O(1)} algorithm, where k is the vertex integrity itself, can be improved to single-exponential. Although we have given such an algorithm for the more restricted parameter vertex cover, we conjecture that for vertex integrity the answer is negative." The $k^{O(k)}n$ algorithm is due to Drange, Dregi and van 't Hof; Hanaka et al. give $2^{O(\mathrm{vc})}n^{O(1)}$ for the vertex cover number and W[1]-hardness for treedepth. The precise statement here (and the Lean `Goal`) is the positive side, which the authors expect to be false; a lower bound of the form $k^{o(k)}$ under ETH would refute it. Das et al., "Solving Vertex Integrity Faster than $2^n$" (arXiv:2609.33779, September 2026) rule out $2^{o(n)}$ algorithms under ETH and give an $O(1.9602^n)$ algorithm, which does not settle the question in terms of $k$. Related site entries: CS-B-NET-0038 and CS-F-ALG-0021 mention vertex integrity. arXiv queries (abs: and ti:"vertex integrity") and a web search in December 2026 found no resolution.

## Sources

- [Parameterized Vertex Integrity Revisited](https://arxiv.org/abs/2402.09971)
- [Solving Vertex Integrity Faster than $2^n$](https://arxiv.org/abs/2609.33779)
