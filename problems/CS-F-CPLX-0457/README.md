# Relativized World Separating GapMINKT from coNP/poly and Robust coNP/poly-Turing NP-Completeness

## Question

Let $\mathrm{GapMINKT}$ be the promise problem of approximating time-bounded Kolmogorov complexity ($K^t(x)$). A Turing reduction to a promise problem $L = (L.\mathrm{Yes}, L.\mathrm{No})$ is called *robust* if it remains correct even when an adversarial oracle answers queries outside $L.\mathrm{Yes} \cup L.\mathrm{No}$ inconsistently (potentially depending on the input and nondeterministic computation branch).

Does there exist a relativized oracle world $O$ in which $\mathrm{GapMINKT}^O \notin \mathrm{coNP}^O/\mathrm{poly}$ and $\mathrm{GapMINKT}^O$ is not $\mathrm{NP}^O$-complete under robust $\mathrm{coNP}^O/\mathrm{poly}$-Turing reductions?

## Known

From the source abstract (DOI:10.4230/LIPIcs.STACS.2022.54):

> "Meta-complexity studies the complexity of computational problems about complexity theory, such as the Minimum Circuit Size Problem (MCSP) and its variants."


- Hirahara (FOCS 2018 / FOCS 2020) established a non-black-box worst-case to average-case reduction for $\mathrm{GapMINKT}$ and asked whether $\mathrm{GapMINKT}$ is $\mathrm{NP}$-hard under powerful reductions such as $\mathrm{coNP}/\mathrm{poly}$-Turing reductions, which would connect worst-case and average-case hardness of $\mathrm{NP}$.
- Ko (1991) constructed a relativized world where $\mathrm{MINKT}$ is neither in $\mathrm{coNP}$ nor $\mathrm{NP}$-complete under polynomial-time Turing reductions.
- Ren and Santhanam (STACS 2022, Theorem 19) proved a relativization barrier for the uniform case: there is a relativized world where $\mathrm{GapMINKT} \notin \mathrm{coNP}$ and $\mathrm{GapMINKT}$ is not $\mathrm{NP}$-complete under robust $\mathrm{coNP}$-Turing reductions, using the fact that the promise gap of $\mathrm{GapMINKT}$ can hide a single-entry change in the oracle.
- Extending this relativization barrier from uniform $\mathrm{coNP}$-Turing reductions to non-uniform $\mathrm{coNP}/\mathrm{poly}$-Turing reductions remains open (Open Problem 20 of Ren and Santhanam, STACS 2022).

## Sources

- Hanlin Ren and Rahul Santhanam, *A Relativization Perspective on Meta-Complexity*, STACS 2022, LIPIcs Vol. 219, Open Problem 20 (p. 54:7): "Is there a relativized world where $\mathrm{GapMINKT} \notin \mathrm{coNP}/\mathrm{poly}$, and $\mathrm{GapMINKT}$ is not NP-complete under robust $\mathrm{coNP}/\mathrm{poly}$-Turing reductions?" [https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.54/LIPIcs.STACS.2022.54.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.54/LIPIcs.STACS.2022.54.pdf)
