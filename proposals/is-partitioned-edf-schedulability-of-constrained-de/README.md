# Is partitioned EDF-schedulability of constrained-deadline sporadic tasks on two processors $\Sigma_2^P$-complete?

## Question

A constrained-deadline sporadic task is a triple $(C,D,T)$ with $0<C\le D\le T$; a set is uniprocessor-EDF-feasible iff its demand bound function satisfies $\mathrm{dbf}(\Gamma,t)\le t$ for all $t\in\mathbb{N}$ (Baruah--Mok--Rosier). A task system is partitioned-EDF-schedulable on $m=2$ identical processors iff the tasks can be statically assigned to the two processors so that each processor's subset is uniprocessor-EDF-feasible. Is the resulting decision problem $\Sigma_2^P$-complete?

## Known

Ekberg and Baruah ("Partitioned Scheduling of Sporadic Task Systems", RTSS 2021, Section VII) place the partitioning problems in $\Sigma_2^P$ (Theorem 6) and prove them both strongly NP-hard and strongly coNP-hard, then state verbatim: "They are all contained in $\Sigma^P_2$ by Theorem 6, but it is unknown is they are hard for this class." Membership is therefore settled; the open half is $\Sigma_2^P$-hardness. The periodic analogue has been shown $\Sigma_2^P$-complete, but the constrained-deadline sporadic case on two processors remains open. Related site entries on sporadic-task schedulability complexity: CS-D-OS-0035 (fixed-priority arbitrary-deadline in NP?) and CS-D-OS-0039 (rate-monotonic utilization bound in P?). No 2025--2026 resolution was found.

## Sources

- [Partitioned Scheduling of Sporadic Task Systems: An ILP-Based Approach (RTSS 2021)](https://user.it.uu.se/~ponek616/files/RTSS21/RTSS21.pdf)
