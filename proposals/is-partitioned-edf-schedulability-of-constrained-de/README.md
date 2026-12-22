# Is partitioned EDF-schedulability of constrained-deadline sporadic tasks on two processors $\Sigma_2^P$-complete?

## Question

Consider a finite set $\Gamma$ of independent constrained-deadline sporadic real-time tasks, where each task $\tau_i = (C_i, D_i, T_i)$ consists of **positive integers** $0 < C_i \le D_i \le T_i$ encoded in **binary**. Under preemptive uniprocessor Earliest Deadline First (EDF) scheduling on a unit-speed processor, $\Gamma$ is feasible if and only if its demand bound function
$$\mathrm{dbf}(\Gamma, t) = \sum_{(C_i, D_i, T_i) \in \Gamma} \max\!\left\{0,\; \left\lfloor \frac{t - D_i}{T_i} \right\rfloor + 1\right\} C_i$$
satisfies $\mathrm{dbf}(\Gamma, t) \le t$ for all $t \in \mathbb{N}_{>0}$ (Baruah–Mok–Rosier; for constrained-deadline integer tasks this also implies utilization $U(\Gamma) \le 1$). A task system $\Gamma$ is *partitioned-EDF-schedulable* on $m = 2$ identical unit-speed processors if $\Gamma$ can be statically partitioned into $\Gamma_1 \sqcup \Gamma_2$ so that both $\Gamma_1$ and $\Gamma_2$ are uniprocessor-EDF-feasible. Is deciding partitioned-EDF-schedulability of constrained-deadline sporadic tasks on $m = 2$ processors $\Sigma_2^P$-complete?

## Known

Pontus Ekberg and Sanjoy Baruah ("Partitioned Scheduling of Recurrent Real-Time Tasks", *Proc. 42nd IEEE Real-Time Systems Symposium (RTSS 2021)*, pp. 356–367, December 2021, doi:10.1109/RTSS52674.2021.00040, Theorem 1, Theorem 6, and Section VII) place these partitioning problems in $\Sigma_2^P$ (Theorem 6) and prove that constrained-deadline sporadic (as well as *synchronous* periodic) partitioned EDF on $m = 2$ processors is strongly $\mathsf{NP}$-hard and strongly $\mathsf{coNP}$-hard. In Section VII, they write verbatim: *"They are all contained in $\Sigma^P_2$ by Theorem 6, but it is unknown is [sic] they are hard for this class."* (Immediately followed by `"A much larger..."`, discussing the broader complexity gap for other variants.)

By contrast, **asynchronous** periodic task systems (with arbitrary release offsets) are $\Sigma_2^P$-complete under partitioned EDF (Ekberg & Baruah, RTSS 2021 / MAPSP 2022), whereas **synchronous** periodic and sporadic task systems are both only known to be strongly $\mathsf{NP}$-hard, strongly $\mathsf{coNP}$-hard, and in $\Sigma_2^P$. Follow-up 2025–2026 literature checks—including Alkoudsi et al. (RTNS 2025) and Harbourne, Fisher, Yang, Ekberg, Baruah, and Guo (arXiv:2610.34725, October 2026, §2.4, citing Ekberg & Baruah 2021)—confirm that $\Sigma_2^P$-completeness for constrained-deadline sporadic partitioned EDF on $m = 2$ processors remains open as of December 2026. Distinct from site entries `CS-D-OS-0035` and `CS-D-OS-0039`.

## Sources

- [Partitioned Scheduling of Recurrent Real-Time Tasks (RTSS 2021, pp. 356–367)](https://user.it.uu.se/~ponek616/files/RTSS21/RTSS21.pdf)
- [RTSS 2021 Proceedings (doi:10.1109/RTSS52674.2021.00040)](https://doi.org/10.1109/RTSS52674.2021.00040)
- [Harbourne, Fisher, Yang, Ekberg, Baruah & Guo (arXiv:2610.34725)](https://arxiv.org/abs/2610.34725)
