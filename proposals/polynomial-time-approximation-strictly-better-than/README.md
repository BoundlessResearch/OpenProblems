# Polynomial-Time Approximation Strictly Better Than 1/2 for Multi-Team Formation

## Question

In the **Multi-Team Formation** problem, given $n$ candidates each with a $d$-dimensional attribute vector $\kappa(a) \in \mathbb{R}_{\ge 0}^d$, integers $\alpha, \beta \ge 1$ with $\alpha\beta \le n$, and per-attribute quotas $h_1, \dots, h_d \in \{1, \dots, \beta\}$, we seek $\alpha$ pairwise disjoint teams $T_1, \dots, T_\alpha$ each of size $\beta$ maximizing $\sum_{i=1}^{\alpha} \sum_{j=1}^{d} \mathrm{top}_{h_j}(\{\kappa_j(a) : a \in T_i\})$ (the sum of the $h_j$ largest $j$-th attribute values in each team). Does there exist a polynomial-time algorithm achieving an approximation ratio better than the $(0.5 - \varepsilon)$ barrier of general $2$-matroid submodular maximization?

In Lokshtanov, Saurabh, Suri, and Xue (*FSTTCS 2021*, `LIPIcs.FSTTCS.2021.28`, Section 3, p. 28:7), immediately after noting that *"Using the algorithm of Lee, Sviridenko, and Vondrák [13] for submodular maximization over 2 matroid constraints, one can easily obtain a $(0.5 - \varepsilon)$-approximation for Multi-team Formation in polynomial time"*, the authors ask:

> "Whether one can achieve a better approximation in polynomial time is an interesting open question to be studied."

(This sentence concludes Section 3 immediately before References.)

## Known

From the source abstract (arXiv:2609.21696):

> "Motivated by applications in fairness and foundational questions, we consider the problem of maximizing a monotone submodular function $f\colon 2^E \rightarrow \mathbb{R}_+$ over maximum cardinality sets in the intersection of two matroids on a common ground set $E$."


- **ETH-tight parameterized algorithm (`LIPIcs.FSTTCS.2021.28`)**: Lokshtanov, Saurabh, Suri, and Xue resolve the fixed-parameter tractability of Multi-Team Formation parameterized by $d$, giving a $2^{2^{O(d)}} n^{O(1)}$-time exact algorithm (via Graver bases) and proving a matching $2^{2^{\Omega(d)}} n^{O(1)}$ lower bound under ETH.
- **Approximation status (2021–2026)**: For arbitrary $d$, Multi-Team Formation reduces to non-negative monotone submodular maximization under the intersection of $2$ matroids (candidate capacity and team size), yielding a $(1/2 - \varepsilon)$-approximation in polynomial time via Lee, Sviridenko, and Vondrák (2010). Through December 2026, recent submodular-maximization works (`arXiv:2609.21696`, `arXiv:2602.08473`, `arXiv:2607.00843`, `arXiv:2612.07662v2`, `arXiv:2601.09860`) do not improve upon the $(1/2 - \varepsilon)$ polynomial-time ratio for $2$-matroid intersection or Multi-Team Formation, while `arXiv:2511.10926` investigates heuristic SAT/simulated-annealing approaches.

## Sources

- Daniel Lokshtanov, Saket Saurabh, Vaishali Suri, and Jie Xue, *"An ETH-Tight Algorithm for Multi-Team Formation"*, 41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021), LIPIcs Vol. 213, Article 28, pp. 28:1–28:9, Section 3 (p. 28:7). [DOI:10.4230/LIPIcs.FSTTCS.2021.28](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.28)
- Jon Lee, Maxim Sviridenko, and Jan Vondrák, *"Submodular Maximization over Multiple Matroids via Generalized Exchange Properties"*, Mathematics of Operations Research 35(4), 795–806 (2010). [DOI:10.1287/moor.1100.0463](https://doi.org/10.1287/moor.1100.0463)
- Moran Feldman, Yuval Efron, and Justin Ward, *"Non-monotone Submodular Maximization over a Matroid Constraint: Better Approximations and Fast Algorithms"*, [arXiv:2609.21696](https://arxiv.org/abs/2609.21696) (Sep 2026).
