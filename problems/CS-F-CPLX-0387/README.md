# Does the Smarandache primitive number $S_2(k)$ equal the maximum full-clause count $FCH(k)$ of unsatisfiable hitting clause-sets of deficiency $k$?

## Question

For a clause-set $F$ over its variables, the deficiency is $\delta(F)=|F|-n(F)$ (clauses minus variables), a full clause is one containing all variables of $F$, and $F$ is an unsatisfiable hitting clause-set if it is unsatisfiable and every two distinct clauses clash on some variable. Let $FCH(k)$ be the maximum number of full clauses over all unsatisfiable hitting clause-sets of deficiency $k$, and let $S_2(k)$ be the Smarandache primitive number, the least $n$ with $2^k\mid n!$. Is $S_2(k)=FCH(k)$ for every $k\ge1$?

## Known

Kullmann and Zhao ("Parameters for minimal unsatisfiability: Smarandache primitive numbers and full clauses", arXiv:1505.02318v2, July 2015; see also Kullmann\'s follow-up survey arXiv:1610.08575) prove the lower bound $S_2(k)\le FCH(k)$ and state "We conjecture that for all $k$ holds $S_2(k)=FCH(k)$", which they note would establish a surprising connection between the extremal combinatorics of (un)satisfiability and elementary number theory. They relate $FCH$ to the maximum full-clause count $FCM(k)$ over all minimally unsatisfiable clause-sets and to the variable-degree bound $VDM(k)$, with $FCH(k)\le FCM(k)\le VDM(k)$, and in companion work observe that these parameters are asymptotically equal. (Note: the header comment in the Lean file references a stale placeholder ID; the assigned catalog ID is CS-F-CPLX-0387 / catalogKey B176ccf-TC963.) The exact equality $S_2(k)=FCH(k)$ remains open. An arXiv search (December 2026) found no resolution.

## Sources

- [Parameters for minimal unsatisfiability: Smarandache primitive numbers and full clauses](https://arxiv.org/abs/1505.02318)
