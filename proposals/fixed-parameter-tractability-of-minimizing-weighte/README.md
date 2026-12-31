# Fixed-Parameter Tractability of Minimizing Weighted Tardy Jobs with Uniform Processing Times on Parallel Machines

## Question
For scheduling jobs with release dates $r_j$, due dates $d_j$, weights $w_j$, and uniform processing times $p_j = p$ on parallel machines to minimize the total weight of tardy jobs ($P \mid r_j, p_j = p \mid \sum w_j U_j$), is the problem fixed-parameter tractable ($\mathrm{FPT}$) or $\mathrm{W}[1]$-hard when parameterized by (a) the number of tardy jobs or (b) the number of early jobs?

## Known

From the source abstract (DOI:10.4230/LIPIcs.STACS.2025.47):

> "In this work, we study the computational (parameterized) complexity of P∣ r_j, p_j = p ∣∑ w_j U_j."

Heeger and Molter (STACS 2025) noted that the problem lies in $\mathrm{XP}$ with respect to either parameter via simple guess-and-check combined with polynomial-time feasibility testing for scheduling all selected jobs early. Whether it is in $\mathrm{FPT}$ or $\mathrm{W}[1]$-hard for either parameter remains open.

## Sources
- Klaus Heeger and Hendrik Molter, "Minimizing the Number of Tardy Jobs with Uniform Processing Times on Parallel Machines", STACS 2025, LIPIcs Vol. 327, Article 47. https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.47/LIPIcs.STACS.2025.47.pdf
