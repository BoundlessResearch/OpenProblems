# Is preemptive uniprocessor EDF-schedulability of Digraph Real-Time task systems with bounded utilization in coNP?

## Question

A DRT task is a finite directed graph whose vertices are job types with worst-case execution time $e(v)\in\mathbb N$ and relative deadline $d(v)\in\mathbb N$ (arbitrary, with no relation to the separations), and whose edges $(u,v)$ carry minimum inter-release separations $p(u,v)\in\mathbb N_{>0}$; a task releases jobs along a path of its graph. The utilization of a task is the maximum over cycles of $\sum e/\sum p$, and that of a task system is the sum over tasks. Fix a constant $0<c<1$. Given a DRT task system of utilization at most $c$ with parameters in binary, is the problem of deciding whether it is EDF-schedulable on a preemptive uniprocessor in coNP?

## Known

Ekberg and Yi (Complexity of Uniprocessor Scheduling Analysis, Handbook of Real-Time Computing, Springer 2022, pp. 12–14, Figs. 3–4) place the task models in a hierarchy after lifting restrictions between parameters, so that most of them generalize arbitrary-deadline sporadic tasks, with natural-number parameters. For EDF they consider task sets with utilization bounded by a constant $c<1$: implicit-deadline sporadic tasks are in P, $k$-EDRT (which generalizes DRT) has a pseudo-polynomial test (Stigge, Ekberg, Guan and Yi 2011), Recurring Branching task sets are in coNP (following Baruah 1998), and "It is an open problem whether the EDF-schedulability problems for more general task models are also in coNP." They add that the P and coNP bounds would also hold without the utilization restriction. The problem is weakly coNP-hard already for constrained-deadline sporadic tasks and every $0<c<1$ (Ekberg and Yi 2015), hence for DRT, and strongly coNP-hard for EDRT (Stigge et al. 2011). The pseudo-polynomial test checks the processor-demand criterion over intervals up to a utilization-dependent bound; a coNP certificate would need a short violating interval and job sequence, which can be exponentially long. Related site entries: fixed-priority schedulability of arbitrary-deadline sporadic tasks in NP (CS-D-OS-0035) and partitioned EDF on two processors. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Complexity of Uniprocessor Scheduling Analysis](https://user.it.uu.se/~ponek616/files/HofRTC22/HofRTC22.pdf)
