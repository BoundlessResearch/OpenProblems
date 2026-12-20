# Does every graph admit a balanced 2-partition in the $(1,0)$-core?

## Question

Let $G$ be a simple graph on $n$ vertices (agents). A partition of the vertices into two parts is balanced if each part has size $\lfloor n/2\rfloor$ or $\lceil n/2\rceil$. For a partition $X$ let $u_i(X)$ be the number of neighbours of $i$ in its own part, and for a set $S\ni i$ let $u_i(S)$ be the number of neighbours of $i$ in $S$. A set $S$ is $(\alpha,\beta)$-blocking if $u_i(S)>\alpha\,u_i(X)+\beta$ for every $i\in S$, and a balanced partition is in the $(\alpha,\beta)$-core if no set of size $\lfloor n/2\rfloor$ or $\lceil n/2\rceil$ is $(\alpha,\beta)$-blocking. Does every graph admit a balanced 2-partition in the $(1,0)$-core, i.e. one for which no set $S$ of size $\lfloor n/2\rfloor$ or $\lceil n/2\rceil$ gives every member strictly more neighbours inside $S$ than in its own part?

## Known

This is Open Question 1 of Li, Micha, Nikolov and Shah (Partitioning Friends Fairly, AAAI 2023), restated by Shah and Viswanathan (Improved Fair Graph Partitions, arXiv:2605.03238v2, December 2026), Section 1: "When k=2, does every graph admit a balanced partition in the (1,0)-core?" Li et al. showed that a balanced partition in the $(2,0)$-core always exists. Shah and Viswanathan prove that every graph with at least 240 vertices admits a balanced partition in the $(38/25,0)$-core (Theorem 4.3; computer-assisted, the infeasibility of a mathematical program being checked by a certificate), show that a minimum bisection lies in the $((\sqrt{17}-1)/2+100/n,0)$-core for $n\ge50$ but in general not in the $((\sqrt{17}-1)/2-\varepsilon,0)$-core, and resolve Open Question 2 of Li et al. by computing a balanced partition in the $(2,0)$-core in polynomial time (Theorem 4.4). The first version (Viswanathan, Some Improved Results on Fair and Balanced Graph Partitions, arXiv:2605.03238v1) gave a $(1.618+o(1))$-core and notes that "the (1,0)-core is always non-empty when n≤6". The $(1,0)$ question remains open. arXiv searches (abstracts with balanced partition, core and envy; titles with partitioning friends) and a web search in December 2026 found no resolution. Related: CS-J-MECH-0118 (coalition partitions of social distance games).

## Sources

- [Improved Fair Graph Partitions](https://arxiv.org/abs/2605.03238)
