# Does probabilistic query evaluation on tuple-independent databases have an FP versus #P-hard dichotomy for all first-order queries?

## Question

Fix a finite relational schema $\sigma$ and a Boolean first-order sentence $Q$ over $\sigma$ (with equality and negation). A tuple-independent database (TID) $D$ assigns to every ground tuple over a finite domain a rational probability; a random world contains each tuple independently with its probability. $\mathrm{PQE}(Q)$ is the function $D\mapsto\Pr_{W\sim D}[W\models Q]$. Is it true that for every $\sigma$ and every first-order $Q$, either $\mathrm{PQE}(Q)$ is computable in polynomial time in the size of $D$, or $\mathrm{PQE}(Q)$ is #P-hard under polynomial-time Turing reductions?

## Known

Suciu, "Probabilistic Databases for All" (PODS 2020, Gems of PODS): the data complexity of query evaluation over TIDs "admits a dichotomy into polynomial time and #P-hard... This result is known to hold only for some classes of queries, which include Unions of Conjunctive Queries (UCQs) and some restricted classes of queries with negation; it is currently open whether this dichotomy holds for all first order queries." Known cases: UCQs (Dalvi and Suciu, JACM 2012), non-repeating relational algebra with negation (Fink and Olteanu, TODS 2016) and homomorphism-closed queries (Amarilli and Ceylan). Suciu also shows by a reduction from Trakhtenbrot's theorem that if FO had such a dichotomy one could not decide between the two classes unless FP = #P (for a sentence $\Phi$, $\Phi\wedge H_0$ is #P-hard iff $\Phi$ is finitely satisfiable). Any query of intermediate complexity would refute the dichotomy; as for every dichotomy of this kind, it holds trivially if FP = #P. Related site entries: CS-E-DB-0026 (intensional versus extensional methods) and CS-E-DB-0038 (UCQ reliability at probability $1/2$). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Probabilistic Databases for All (Gems of PODS 2020)](https://homes.cs.washington.edu/~suciu/gems-of-pods-2020.pdf)
