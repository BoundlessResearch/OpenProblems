# Does the entropic-width circuit lower bound $\Omega(N^{\mathrm{entw}(Q)})$ for conjunctive queries hold over the Boolean semiring?

## Question

For a self-join-free Boolean conjunctive query $Q$ with entropic width $\mathrm{entw}(Q)$, is it true that for every $\varepsilon > 0$ and all sufficiently large $N$, there exists a database instance of size at most $N$ for which every monotone Boolean circuit computing the Boolean provenance of $Q$ (evaluating to true exactly when a homomorphism from $Q$ into the present sub-instance exists) has at least $N^{(1-\varepsilon)\,\mathrm{entw}(Q)}$ gates? Equivalently, does the $\Omega(N^{\mathrm{entw}(Q)})$ circuit lower bound, known for the tropical semiring, extend to the Boolean semiring?

## Known

Fan, Koutris, and Zhao (PODS 2024, doi:10.1145/3651588) prove the $\Omega(N^{\mathrm{entw}(Q)})$ circuit-size lower bound over the tropical semiring. Paris Koutris, Shaleen Deep, Austen Fan, and Hangdong Zhao ("The Quest for Faster Join Algorithms", invited talk, ICDT 2025, LIPIcs Vol. 328, doi:10.4230/LIPIcs.ICDT.2025.1, Section 8) state the Boolean-semiring extension verbatim: *"The big open question is whether we can show the same lower bound for the Boolean semiring."* Immediately following this sentence, they note verbatim: *"Resolving this question would provide a vast generalization on a famous result by Alon and Boppana [1]"* (referring to Alon and Boppana's 1987 monotone Boolean circuit lower bound for $k$-clique).

Subsequent 2025–2026 work advances adjacent models without settling the full $N^{\mathrm{entw}(Q)}$ exponent over the Boolean semiring:
- Fan, Koutris, and Zhao ("Circuit Bounds for Conjunctive Queries with Self-joins", PODS 2025, doi:10.1145/3725229) establish a Boolean-semiring monotone circuit lower bound for any self-join-free CQ extending Razborov and Alon–Boppana's $k$-clique lower bound, without achieving the tight entropic-width exponent $N^{\mathrm{entw}(Q)}$ for general CQs.
- Berkholz and Vinall-Smeeth (ICDT 2026, arXiv:2503.20438) prove an $N^{\Omega(\mathrm{subw}^{1/4})}$ lower bound for decomposable, smooth $\{\cup, \times\}$-circuits computing the full answer set $\mathrm{Hom}(A, B)$ (related to multilinear Boolean circuits, distinct from general monotone Boolean provenance circuits).
- Zhao, Deep, Frisk, and Koutris (arXiv:2612.19349v1, December 2026) obtain output-sensitive circuit bounds for tropical and counting circuits rather than Boolean circuits.

Distinct from and cross-referenced with site entry CS-E-DB-0048 (union-product circuits for join results with unbounded arity and submodular width $\mathrm{subw}$). The full $\Omega(N^{\mathrm{entw}(Q)})$ Boolean-semiring lower bound remains open as of December 2026.

## Sources

- [The Quest for Faster Join Algorithms (Invited Talk), ICDT 2025 (doi:10.4230/LIPIcs.ICDT.2025.1)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2025.1)
- [Fan, Koutris & Zhao, PODS 2024 (doi:10.1145/3651588)](https://doi.org/10.1145/3651588)
- [Fan, Koutris & Zhao, Circuit Bounds for Conjunctive Queries with Self-joins (PODS 2025, doi:10.1145/3725229)](https://doi.org/10.1145/3725229)
- [Berkholz & Vinall-Smeeth, ICDT 2026 (arXiv:2503.20438)](https://arxiv.org/abs/2503.20438)
- [Zhao, Deep, Frisk & Koutris, Output-sensitive Entropic Inequalities and Algorithms (arXiv:2612.19349)](https://arxiv.org/abs/2612.19349)
