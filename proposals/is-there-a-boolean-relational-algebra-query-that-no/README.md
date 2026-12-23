# Is there a Boolean relational algebra query that no composition of $O(1)$-finite cursor machines (or even $o(n)$-finite cursor machines) and sorting operations can compute?

## Question

Fix a universe $E$ of data elements with a background structure (arbitrary predicates on elements and arbitrary bitstring-valued functions), totally ordered by $<$. A finite cursor machine (FCM) has finitely many modes, finitely many one-way cursors on each input list, and bitstring registers on which arbitrary computations are allowed; an $f(n)$-FCM stores at most $f(n)$ bits on databases with $n$ rows. A composition of FCMs and sorting operations repeatedly sorts a table lexicographically (along a permutation of its columns, each ascending or descending) or runs an FCM on the tables obtained so far to produce a new table, and finally answers a Boolean question. Is there a Boolean relational algebra query that cannot be computed by any composition of $O(1)$-FCMs, or even of $o(n)$-FCMs, and sorting operations?

## Known

Open Problem 6.2 of Grohe, Gurevich, Leinders, Schweikardt, Tyszkiewicz and Van den Bussche, "Database Query Processing Using Finite Cursor Machines" (ICDT 2007; Theory of Computing Systems 44, 2009): "We have not been able to solve the following: Open Problem 6.2. Is there a boolean relational algebra query that cannot be computed by any composition of O(1)-FCMs (or even o(n)-FCMs) and sorting operations?" They prove that every operator of the semijoin algebra with $A$-allowed join conditions (Definition 4.4) is computable by an $O(1)$-FCM on sorted inputs (Proposition 4.7), that the query $R=\pi_1(R)\times\pi_2(R)$, not expressible in the semijoin algebra, is computable with sorting (Proposition 6.1), and that no $o(n)$-FCM tests $R\cap S\neq\emptyset$ on unsorted lists even given their reversals (Theorems 4.3 and 5.11), nor computes certain nested semijoin queries on sorted inputs (Theorem 5.9); these lower bounds hold for arbitrary background structures. Under a plausible assumption from parameterized complexity they answer the $O(1)$ version affirmatively for FCMs with a decidable background structure; unconditionally the problem is open. FCMs with sorting also compute queries beyond relational algebra with counting and aggregation (Proposition 6.3). arXiv and web searches in December 2026 found no follow-up resolving it.

## Sources

- [Database Query Processing Using Finite Cursor Machines](https://www.lics.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxi)
