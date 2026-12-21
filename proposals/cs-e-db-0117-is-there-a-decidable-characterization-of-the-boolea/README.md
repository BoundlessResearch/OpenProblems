# Is there a decidable characterization of the Boolean conjunctive queries solved by the fixpoint algorithm $\mathrm{Cert}_k$ for consistent query answering under primary keys?

## Question

In consistent query answering under primary keys, a Boolean conjunctive query $q$ is certain on a database $D$ if every repair of $D$ (an inclusion-maximal consistent sub-instance) satisfies $q$. The authors' inflationary fixpoint algorithm $\mathrm{Cert}_k$ may, for a suitable $k$, compute the certain answers of $q$ on all databases. Is the property ``some $k$ makes $\mathrm{Cert}_k$ compute the certain answers of $q$ correctly on every database'' decidable as a function of $q$?

## Known

Figueira, Padmanabha, Segoufin and Sirangelo ("A Simple Algorithm for Consistent Query Answering under Primary Keys", ICDT 2023 / Logical Methods in Computer Science 21(1), 2025, arXiv:2301.08482v7) write: "We add to the list of challenges a (decidable) characterization of when our fixpoint algorithm correctly computes the certain answers." This is the meta-decidability of a property of queries. It is distinct from, and cross-referenced with, the general dichotomy conjecture for consistent query answering under primary keys (site entry CS-E-DB-0019), which comes from the same line of work. arXiv and web searches through December 2026 found no resolution.

## Sources

- [A Simple Algorithm for Consistent Query Answering under Primary Keys](https://arxiv.org/abs/2301.08482)
