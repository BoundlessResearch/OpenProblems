# Does minimizing a symmetric submodular function on $n$ elements from comparison queries require $\Omega(n^c)$ comparisons for some constant $c>1$?

## Question

Let $V$ be a ground set of $n$ elements and $f:2^V\to\mathbb R$ symmetric ($f(S)=f(V\setminus S)$) and submodular ($f(S\cup T)+f(S\cap T)\le f(S)+f(T)$). An algorithm may query any pair of nontrivial sets $S,T\subseteq V\setminus\{\emptyset,V\}$ (forbidding the trivial minimizers $\emptyset,V$, which leaves worst-case query complexity over all real-valued symmetric submodular functions unchanged since lowering $f(\emptyset)=f(V)$ by $1$ preserves symmetry, submodularity, and all comparisons among nontrivial sets) and learns only the outcome of comparing $f(S)$ with $f(T)$ ($<$, $=$ or $>$); it must output a nontrivial minimizer, i.e. a set $S\notin\{\emptyset,V\}$ minimizing $f$ among such sets. Is there a constant $c>1$ such that every (deterministic) comparison algorithm needs $\Omega(n^c)$ queries in the worst case?

## Known

Fox and Woodruff (Symmetric Submodular Minimization from Comparisons, arXiv:2610.10518v1, October 2026) give a deterministic polynomial-time algorithm that finds a nontrivial minimizer with $O(n^3)$ comparisons, matching Queyranne's deterministic value-oracle bound (Theorem 1.1), and show that every randomized algorithm finding a weighted minimum cut with probability at least $2/3$ needs $\Omega(n\log n)$ expected comparisons (Theorem 1.4, Corollary 4.2), hence the same for symmetric SFM. In Section 5 (Discussion) they write: "the comparison complexity of symmetric SFM lies between $\Omega(n\log n)$ and $O(n^3)$. Can this gap be reduced? [...] We therefore suspect that improving the lower bound might be more approachable. A comparison-query lower bound of $\Omega(n^c)$ for any constant $c>1$ would be very interesting; no such lower bound is known in the value-oracle model, but since comparison queries reveal less information, this may make lower bounds easier to prove." In the value-oracle model no $\omega(n)$ lower bound is known for symmetric SFM even for deterministic algorithms. Related site entry: CS-F-OPT-0021 asks for an $n^{1+c}$ deterministic value-query lower bound for general SFM, a different (value-oracle) question. arXiv searches (symmetric submodular in the title; submodular, comparison and queries in the abstract) and a web search in December 2026 found no such lower bound.

## Sources

- [Symmetric Submodular Minimization from Comparisons](https://arxiv.org/abs/2610.10518)
