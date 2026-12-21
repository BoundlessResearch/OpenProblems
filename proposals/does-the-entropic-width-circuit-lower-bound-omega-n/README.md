# Does the entropic-width circuit lower bound $\Omega(N^{\mathrm{entw}(Q)})$ for conjunctive queries hold over the Boolean semiring?

## Question

For a self-join-free Boolean conjunctive query $Q$ with entropic width $\mathrm{entw}(Q)$, is there a constant $c>0$ (uniform over queries) such that for every $\varepsilon>0$ and all large $N$ there is a database instance of size at most $N$ for which every monotone Boolean circuit computing the Boolean provenance of $Q$ (true exactly when a homomorphism from $Q$ into the present sub-instance exists) has at least $N^{(1-\varepsilon)\,\mathrm{entw}(Q)}$ gates? Equivalently, does the $\Omega(N^{\mathrm{entw}(Q)})$ circuit lower bound, known for the tropical semiring, extend to the Boolean semiring?

## Known

Fan, Koutris and Zhao (PODS 2024) prove the $N^{\mathrm{entw}(Q)}$ circuit-size lower bound for the tropical semiring. Koutris, Deep, Fan and Zhao, "The Quest for Faster Join Algorithms" (invited talk, ICDT 2025, LIPIcs Vol. 328, Section 8), state the Boolean-semiring case as the big open question: "The big open question is whether we can show the same lower bound for the Boolean semiring" (the no-self-join argument used for the tropical case fails there). No resolution was found; Berkholz and Vinall-Smeeth (arXiv:2503.20438, ICDT 2026) give only a weaker $N^{\Omega(\mathrm{subw}^{1/4})}$ bound. This is distinct from but adjacent to the site entry CS-E-DB-0048 (size of union-product circuits for join results with unbounded relation arity), which uses submodular width $\mathrm{subw}$, union-product circuits and the full answer set $\mathrm{Hom}(A,B)$ rather than entropic width, monotone Boolean circuits and the Boolean semiring.

## Sources

- [The Quest for Faster Join Algorithms (Invited Talk), ICDT 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2025.1)
