# Existence of a Graph Class with Logarithmic Upper Directed Location-Domination Number

## Question

For a simple directed graph $D = (V, A)$, a vertex subset $S \subseteq V$ is a **locating-dominating set** if for every $u \in V \setminus S$, its in-neighborhood intersection $I_D(S; u) := N_D^-(u) \cap S$ is non-empty and pairwise distinct across all $u \in V \setminus S$. Let $\gamma_{LD}(D)$ denote the minimum size of a locating-dominating set in $D$.

For a finite simple undirected graph $G = (V, E)$ on $n$ vertices, the **upper directed location-domination number** is the worst-case orientation parameter
$$\overset{\rightarrow}{\Gamma}_{LD}(G) := \max \{ \gamma_{LD}(D) \mid D \text{ is an orientation of } G \}.$$

**Open Problem (`arXiv:2112.01910v2`, Section 5.1 Problem 1 & Abstract):** Does there exist a class of graphs $\mathcal{G}$ (containing graphs of arbitrarily large order $n$) such that for every $G \in \mathcal{G}$ on $n$ vertices, $\overset{\rightarrow}{\Gamma}_{LD}(G) = O(\log n)$?

## Known

- By contrast with the worst orientation, the *best* orientation parameter $\overset{\rightarrow}{\gamma}_{LD}(G) := \min_D \gamma_{LD}(D)$ easily achieves $\Theta(\log n)$ (for example, Skaggs 2007 proved $\overset{\rightarrow}{\gamma}_{LD}(K_n) = k$ where $k$ is smallest with $n \le k + 2^k - 1$), whereas $\overset{\rightarrow}{\Gamma}_{LD}(K_n) = \lceil n / 2 \rceil$ is linear (`arXiv:2112.01910v2`, Theorem 6 and Corollary 7).
- Bousquet, Deschamps, Lehtilä, and Parreau (`arXiv:2112.01910v2`, Section 5.1) proved polynomial lower bounds $\overset{\rightarrow}{\Gamma}_{LD}(G) \ge c_1 n^{c_2}$ across many natural classes: $\overset{\rightarrow}{\Gamma}_{LD}(G) \ge \alpha(G)$ gives linear lower bounds for bounded chromatic number; Theorem 21 proves $\overset{\rightarrow}{\Gamma}_{LD}(G) \ge 2^{-c/(c+1)} n^{1/(c+1)}$ for any class polynomially $\chi$-bounded by $x^c$ (yielding $\ge \sqrt{n/2}$ for perfect graphs and $\Omega(\sqrt{n})$ for claw-free graphs); and $\Omega(\sqrt{n \log n})$ holds for $C_3$-free graphs.
- The authors suggest Erdős–Rényi random graphs as a candidate positive class (since their undirected $\gamma_{LD}(G)$ is $\Theta(\log n)$), though analyzing their worst-case orientations remains open.

In the primary source ([arXiv:2112.01910](https://arxiv.org/abs/2112.01910)), the authors state verbatim: "Finally, we show that for many graph classes $\overset{\rightarrow}{\Gamma}_{LD}(G)$ is polynomial on $n$ but we leave open the question whether there exist graphs with $\overset{\rightarrow}{\Gamma}_{LD}(G)\in O(\log n)$."

## Sources

- Nicolas Bousquet, Quentin Deschamps, Tuomo Lehtilä, and Aline Parreau, "Locating-dominating sets: from graphs to oriented graphs", *Discrete Mathematics* 346(1), 2023 ([arXiv:2112.01910v2](https://arxiv.org/abs/2112.01910), Jun 2022), Abstract and Section 5.1 (Problem 1).
