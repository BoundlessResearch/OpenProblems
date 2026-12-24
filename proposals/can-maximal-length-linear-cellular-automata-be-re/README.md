# Can maximal-length linear cellular automata be recognised in deterministic polynomial time?

## Question

Given an $n$-cell one-dimensional null-boundary linear cellular automaton over GF(2), where each cell applies one of the eight linear (XOR) rules on its left neighbour, itself and its right neighbour (for example a 90/150 hybrid CA), with the rule vector encoded by $3n$ bits, can one decide in deterministic polynomial time whether it has maximal length, i.e. whether all $2^n-1$ nonzero configurations lie on a single cycle?

## Known

Open Problem 1 in the survey of Adak and Das (arXiv:2410.05947v1, 2024): "Decide a given CA as maximal length in polynomial time." The survey also asks whether the problem is NP-hard (Open Problem 6) and attributes to Cattell and Muzio that deciding primitive polynomials and deciding maximal length CAs are equivalent problems. Observation (our reasoning, following the Drive check, not a theorem stated in the source): a linear CA has maximal length iff the characteristic polynomial of its tridiagonal transition matrix is primitive, and that polynomial is computable in polynomial time; conversely irreducibility is testable in deterministic polynomial time and the Cattell-Muzio synthesis turns an irreducible polynomial into a 90/150 CA with that characteristic polynomial. So the question is equivalent to deterministic polynomial-time primitivity testing over GF(2), which lies in NP $\cap$ coNP but is known only via the factorization of $2^n-1$. The Drive check's arXiv searches ("maximal length" with "cellular automata", "primitive polynomial" with "polynomial time") and a web search in December 2026 found no resolution.

## Sources

- [Maximal Length Cellular Automata: A Survey](https://arxiv.org/abs/2410.05947)
