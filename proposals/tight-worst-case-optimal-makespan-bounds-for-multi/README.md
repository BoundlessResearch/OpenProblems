# Tight Worst-Case Optimal Makespan Bounds for Multi-Contention Transaction Schedules

## Question

In the discrete-time transaction scheduling model of Baccaert, Vandevoort, and Ketsman (ICDT 2026), let $\mathcal{T}_{\ell, m, n}$ denote the class of workloads consisting of at most $n$ transactions, each containing at most $\ell$ operations (with $\ell \ge m$), that access at most $m$ contention points (objects on which conflicting operations may occur). A schedule assigns discrete execution times respecting intra-transaction order and conflict serializability; its **makespan** is the completion time of the last operation. The **worst-case optimal makespan** for $\mathcal{T}_{\ell, m, n}$ is the smallest $B(\ell, m, n)$ such that every workload in $\mathcal{T}_{\ell, m, n}$ admits a conflict-serializable schedule of makespan at most $B(\ell, m, n)$.

**Open Problem (Baccaert, Vandevoort, and Ketsman, ICDT 2026, Table 1 & Section 8):** Determine the exact worst-case optimal makespan $B(\ell, m, n)$ for:
1. $m = 3$ contention points and $n \ge 7$ transactions ($\mathcal{T}_{\ell, 3, n}$), closing the gaps between the known upper bound $7\ell + n - 14$ and the lower bounds $6\ell + n - 11$ ($7 \le n < 18$), $6\ell + \lfloor(\ell - 3)/2\rfloor + n - 11$ ($18 \le n < 24$), and $7\ell + n - 15$ ($n \ge 24$); and
2. $m \ge 4$ contention points with $n \ge 3$ and $n \neq m!$ ($\mathcal{T}_{\ell, m, n}$), including constructive upper bounds for $3 \le n < m!$.

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICDT.2026.10):

> "The performance of transactional database systems is typically evaluated by measuring the amount of transactions they can commit to the database per second."


- **Exact bounds for $m \le 2$ and small $n$:** Baccaert, Vandevoort, and Ketsman (ICDT 2026, Table 1) resolved the exact worst-case optimal makespan for all $m \in \{0, 1, 2\}$, for $n \in \{1, 2\}$ at arbitrary $m$, and for $m = 3, 3 \le n \le 6$ (where the exact bound is $n\ell - n + 1$).
- **Remaining gaps for $m = 3, n \ge 7$:** For $m = 3$ and $\ell \ge 3$, the paper proves an upper bound of $7\ell + n - 14$ for all $n \ge 7$, against lower bounds of $6\ell + n - 11$ for $7 \le n < 18$, $6\ell + \lfloor(\ell - 3)/2\rfloor + n - 11$ for $18 \le n < 24$, and $7\ell + n - 15$ for $n \ge 24$.
- **Remaining gaps for $m \ge 4$:** For $m \ge 4$ and $3 \le n < m!$, the paper gives a non-constructive upper bound $n\ell - n + 1$; for $n = m!$ it gives $n\ell - (n - 1)(m - 2)$; and for $n > m!$ it gives an upper bound of $(m! + m - 2)\ell + n - (m - 1)(m! + m - 2)$ without a matching lower bound. The authors conjecture that the upper bounds can be lowered.
- **Lean 4 formalization note:** Staged prose-only; the batch's `DB1130_TightMakespanThreeContention` asked whether every workload in $\mathcal{T}_{\ell, 3, n}$ ($\ell \ge 3, n \ge 7$) achieves makespan $\le 6\ell + n - 11$, which is already false for $n \ge 18$ and $\ell \ge 5$ by Table 1 of the paper itself (since $7\ell + n - 15 > 6\ell + n - 11$ for $\ell \ge 5$).

## Sources

- Tim Baccaert, Brecht Vandevoort, and Bas Ketsman, *Bounding the Makespan of Transaction Schedules*, 29th International Conference on Database Theory (ICDT 2026), LIPIcs Vol. 365, Article 10, pp. 10:1–10:20, [`LIPIcs.ICDT.2026.10`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol365-icdt2026/LIPIcs.ICDT.2026.10/LIPIcs.ICDT.2026.10.pdf) (Table 1, p. 10:2; Section 8 Conclusion, p. 10:17).
