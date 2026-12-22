# Is mixed-criticality job schedulability (MC-SCHEDULABILITY) in NP when the number of criticality levels is unbounded?

## Question

In Vestal's mixed-criticality model (Section II, pp. 5–6 of Baruah et al., 2012), an instance $I$ specifies an integer number of criticality levels $L \ge 1$ and a finite set of $n$ real-time jobs $J_j = (r_j, d_j, \chi_j, P_j)$ sharing a single preemptive uniprocessor with zero-cost preemption, where $r_j, d_j \in \mathbb{Q}_+$ ($d_j \ge r_j$) are release time and deadline, $\chi_j \in \{1, \dots, L\}$ is the job's criticality level, and $P_j \in \mathbb{Q}_+^L$ with $P_j(1) \le \dots \le P_j(L)$ is its monotone worst-case execution-time vector, all given in binary encoding.

A *scenario* $(p_1, \dots, p_n) \in \mathbb{Q}_+^n$ of realized execution times is *erroneous* if there exists a job $J_j$ with $p_j > P_j(\chi_j)$ (or $p_j > P_j(L)$); otherwise its criticality level $\ell \in \{1, \dots, L\}$ is the smallest index such that $p_j \le P_j(\ell)$ for all $j$. Under the Section IV runtime monitoring assumption (the scheduler observes each job's completion only when it finishes), an online (non-anticipatory) preemptive scheduling policy is *correct* if for every non-erroneous scenario of criticality level $\ell$, every job $J_j$ with $\chi_j \ge \ell$ completes within $[r_j, d_j]$. An instance $I$ is *MC-schedulable* if a correct online policy exists. When $L$ is part of the input (unbounded), does the decision language $\mathrm{MC\text{-}SCHEDULABILITY}$ belong to $\mathsf{NP}$?

## Known

Sanjoy Baruah, Vincenzo Bonifaci, Gianlorenzo D'Angelo, Haohan Li, Alberto Marchetti-Spaccamela, Nicole Megow, and Leen Stougie ("Scheduling Real-Time Mixed-Criticality Jobs", *IEEE Transactions on Computers* 61(8):1140–1152, 2012, doi:10.1109/TC.2011.142) prove that $\mathrm{MC\text{-}SCHEDULABILITY}$ is strongly $\mathsf{NP}$-hard already for $L = 2$ (Theorem 1, by reduction from 3-Partition), belongs to $\mathsf{NP}$ for every fixed constant $L$ (Theorem 2), and belongs to $\mathsf{PSPACE}$ when $L$ is part of the input (Theorem 3, via an exponential-in-$L$ policy tree). They state verbatim: *"The question remains as to whether MC-SCHEDULABILITY belongs to the complexity class NP or not."*

Regarding Lemma 2 of Baruah et al. (2012), Rany Kahil, Peter Poplavko, Dario Socci, and Saddek Bensalem (Verimag Technical Report TR-2017-7, November 2017; RTNS 2018 slides) exhibited a 3-job counterexample to Lemma 2, which is also recorded on Sanjoy Baruah's errata page (`SkB_errata_list`), without resolving $\mathsf{NP}$ membership for unbounded $L$. Subsequent work—including Bonifaci and Marchetti-Spaccamela (*Theoretical Computer Science* 1030:115062, 2025) and Agrawal, Thai, and Zhao (ECRTS 2026, doi:10.4230/LIPIcs.ECRTS.2026.21)—studies related mixed-criticality scheduling models without settling whether $\mathrm{MC\text{-}SCHEDULABILITY}$ with unbounded $L$ lies in $\mathsf{NP}$. Distinct from CS-D-OS-0035 (fixed-priority sporadic scheduling). No resolution was found through December 2026.

## Sources

- [Scheduling Real-Time Mixed-Criticality Jobs (IEEE TC 61(8):1140–1152, 2012, doi:10.1109/TC.2011.142)](https://doi.org/10.1109/TC.2011.142)
- [UNC Repository Preprint of Baruah et al. (2012)](https://cdr.lib.unc.edu/downloads/79408628k)
- [Kahil, Poplavko, Socci & Bensalem, Verimag TR-2017-7 (Nov 2017)](https://www-verimag.imag.fr/TR/TR-2017-7.pdf)
- [Kahil et al., RTNS 2018 Presentation Slides](https://rtns2018.ensma.fr/files/session6_rany_kahil-slides.pdf)
- [Sanjoy Baruah, Errata List](https://research.engineering.wustl.edu/~baruah/SkB_errata_list/index.html)
- [Agrawal, Thai & Zhao, ECRTS 2026 (doi:10.4230/LIPIcs.ECRTS.2026.21)](https://doi.org/10.4230/LIPIcs.ECRTS.2026.21)
