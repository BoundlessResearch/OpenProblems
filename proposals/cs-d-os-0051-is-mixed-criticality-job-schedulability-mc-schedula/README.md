# Is mixed-criticality job schedulability (MC-SCHEDULABILITY) in NP when the number of criticality levels is unbounded?

## Question

In Vestal's mixed-criticality model, a finite set of $n$ real-time jobs $J_j=(r_j,d_j,\chi_j,P_j)$ shares one preemptive uniprocessor across $L\ge 1$ criticality levels, where $r_j$ is a release time, $d_j\ge r_j$ a deadline, $\chi_j\in\{1,\dots,L\}$ a criticality level, and $P_j(1)\le\cdots\le P_j(L)$ a monotone worst-case execution-time vector. A runtime scenario $(p_1,\dots,p_n)$ of realized execution times has criticality level $\ell$ equal to the least index with $p_j\le P_j(\ell)$ for all $j$; an online (non-anticipatory) preemptive policy is correct if for every non-erroneous scenario of level $\ell$ every job $J_j$ with $\chi_j\ge\ell$ finishes within $[r_j,d_j]$, and an instance is MC-schedulable if a correct online policy exists. With $L$ given as part of the input (unbounded), does the language MC-SCHEDULABILITY of encodings $\langle I\rangle$ of MC-schedulable instances $I$ belong to the complexity class NP?

## Known

Baruah, Bonifaci, D'Angelo, Li, Marchetti-Spaccamela, Megow and Stougie, "Scheduling Real-Time Mixed-Criticality Jobs" (IEEE Transactions on Computers 61(8):1140–1152, 2012), prove MC-SCHEDULABILITY is strongly NP-hard already for $L=2$ (Theorem 1, from 3-Partition), is in NP for every fixed constant $L$ (Theorem 2), and is in PSPACE when $L$ is part of the input (Theorem 3, via an exponential-in-$L$ policy tree). They state verbatim: "The question remains as to whether MC-SCHEDULABILITY belongs to the complexity class NP or not." A later erratum (Megow et al.) and ECRTS 2018 follow-up confirm NP membership for non-fixed $L$ is still open as of 2026. Distinct from CS-D-OS-0035, which concerns a different (fixed-priority sporadic) scheduling-in-NP question. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Scheduling Real-Time Mixed-Criticality Jobs (IEEE Transactions on Computers 61(8), 2012)](https://cdr.lib.unc.edu/downloads/79408628k)
