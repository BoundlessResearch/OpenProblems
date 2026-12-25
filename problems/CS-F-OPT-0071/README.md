# Is Max-ILP (satisfy all but at most $k$ inequalities) fixed-parameter tractable in the number of variables?

## Question

Max-ILP is the following decision problem. Input: a multiset $C$ of linear inequalities with integer coefficients over a set $V$ of $p$ variables, together with positive integers $d$ and $k$ (encoded in unary). Question: is there an allocation $V\to\{0,1,\dots,d\}$ of the variables under which all but at most $k$ of the inequalities in $C$ are satisfied? (There is no objective function; the task is to minimize, below the threshold $k$, the number of violated inequalities over a bounded integer domain.) Is Max-ILP fixed-parameter tractable when parameterized by the number of variables $p$: is there a computable function $f$ and a constant $e$ such that every instance can be decided in time $f(p)\cdot |I|^{e}$, where $|I|$ is the input size?

## Known

Deligkas, Eiben, Ganian and Goldsmith (arXiv:2610.28213v1, 20 October 2026) introduce Max-ILP while studying the complexity of computing EF1 allocations to two groups of agents with subjective valuations (the EF1-Var problem). They prove that EF1-Var parameterized by the number of item types is fixed-parameter tractable if and only if Max-ILP is fixed-parameter tractable in the number of variables. They write (verbatim): "a fixed-parameter algorithm for Max-ILP under our parameterization would represent a substantial generalization of Lenstra's result and is left open in our work; we note that, to the best of our knowledge, there are no complexity-theoretic obstacles which prevent such an algorithm from existing." Lenstra's 1983 theorem gives fixed-parameter tractability of integer-programming feasibility in the number of variables and corresponds to the $k=0$ case (satisfy all inequalities), so FPT of Max-ILP in $p$ would strictly generalize it to the all-but-$k$ setting over a bounded domain. The parameter in the source is the number of variables; coefficients are arbitrary integers and the domain bound $d$ is part of the input. Related site entry: whether $n$-variable integer programming is solvable in single-exponential time $2^{O(n)}$ (CS-F-OPT-0030), a different (non-parameterized, feasibility) question. A December 2026 arXiv and web search found no resolution.

## Sources

- [Subjective Valuations Make It Hard to be Fair: The Complexity of Resource Allocation to Groups of Agents](https://arxiv.org/abs/2610.28213)
