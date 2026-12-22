# Is there a decidable characterization of the Boolean conjunctive queries solved by the fixpoint algorithm $\mathrm{Cert}_k$ for consistent query answering under primary keys?

## Question

Fix a relational schema with one primary key per relation and consider Boolean conjunctive queries $q$ (allowing self-joins and constants). On a finite database $D$, a *block* is a maximal set of facts sharing the same relation and key value, a *repair* is an inclusion-maximal consistent sub-instance (selecting one fact per block), and $q$ is *certain* on $D$ if every repair satisfies $q$. For a fixed integer $k \ge 1$, the inflationary fixpoint algorithm $\mathrm{Cert}_k(q)$ maintains a set $\Delta_k(q, D)$ of $k$-sets $S \subseteq D$ (with $|S| \le k$ and at most one fact per block): it initializes $\Delta_k(q, D)$ with all $k$-sets $S \models q$, closes $\Delta_k(q, D)$ under adding any $k$-set $S$ whenever there is a block $B$ such that for every $a \in B$ there exists $S' \subseteq S \cup \{a\}$ with $S' \in \Delta_k(q, D)$, and accepts iff $\emptyset \in \Delta_k(q, D)$. Is it decidable, given a Boolean conjunctive query $q$, whether there exists a fixed $k \ge 1$ (or specifically $k = |q|$) such that $\mathrm{Cert}_k(q)$ computes the exact certain answers of $q$ on every finite database $D$?

## Known

Diego Figueira, Anantha Padmanabha, Luc Segoufin, and Cristina Sirangelo ("A Simple Algorithm for Consistent Query Answering under Primary Keys", ICDT 2023, doi:10.4230/LIPIcs.ICDT.2023.24; *Logical Methods in Computer Science* 21(1:18), 2025, doi:10.46298/lmcs-21(1:18)2025; arXiv:2301.08482v7) prove that $\mathrm{Cert}_k(q)$ (at $k = |q|$) captures all polynomial-time self-join-free queries and all polynomial-time path queries, while failing on some polynomial-time queries with self-joins (such as the two-atom query $q_4$, whose certainty problem is LogSpace-equivalent to saturating bipartite matching). On p. 42 (Conclusion), they write verbatim: *"We add to the list of challenges a (decidable) characterization of when our fixpoint algorithm correctly computes the certain answers."* (Immediately followed by: *"We believe this is an interesting problem."*)

Subsequent work by Padmanabha, Segoufin, and Sirangelo (PODS 2024, *Proc. ACM Manag. Data* 2(2):74, doi:10.1145/3651137, arXiv:2309.12059v2) characterizes the 2-atom Boolean CQs with self-joins solved by $\mathrm{Cert}_k(q)$, while the general decidable characterization remains open as of December 2026. This meta-decidability problem is distinct from, and cross-referenced with, the general dichotomy conjecture for consistent query answering under primary keys (site entry CS-E-DB-0019, and related CQA entries CS-E-DB-0004 and CS-E-DB-0006).

## Sources

- [A Simple Algorithm for Consistent Query Answering under Primary Keys (ICDT 2023 / LMCS 21(1:18), 2025, arXiv:2301.08482)](https://arxiv.org/abs/2301.08482)
- [Padmanabha, Segoufin & Sirangelo, PODS 2024 (doi:10.1145/3651137, arXiv:2309.12059)](https://arxiv.org/abs/2309.12059)
