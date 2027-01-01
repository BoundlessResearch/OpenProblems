# Competitive Ratio and Regret Bounds for Online Time-Quantum Prediction in Non-Clairvoyant Round Robin Scheduling

## Question

Round Robin (RR) scheduling assigns each ready job a CPU turn of at most one time quantum $q > 0$ before rotating unfinished jobs to the back of the ready queue. A large literature uses machine learning predictors to choose $q$ from a finite candidate grid $\mathcal{Q} \subset \mathbb{R}_{>0}$ at each scheduling snapshot $s$. In arXiv:2612.45606, Hampton and Khan show on Alibaba and Google cluster traces (up to 24,982 test snapshots) that exact-match label accuracy can differ by 90.90 percentage points between two selection rules (fixed largest quantum vs. covering rule) that generate identical schedules and achieve the exact same 91.37% optimal-choice rate for mean completion time $T(s, q)$. Furthermore, they construct two queues sharing the exact same first 32 jobs with disjoint optimal quantum sets, showing that even perfect prediction on a truncated visible window can be suboptimal for the full queue.

Crucially, Hampton and Khan note that their evaluation and prior benchmarks rely on offline trace simulation with known remaining job durations, whereas a real operating-system scheduler operates online with unknown remaining service times, dynamic job arrivals, and non-zero context-switch cost $c \ge 0$. As they explicitly state:
> "Because this study relies on offline simulation with known remaining durations, the benefit of quantum prediction for an online scheduler remains an open question."

## Known

Round Robin (RR) scheduling assigns each ready job a CPU turn of at most one time quantum $q > 0$ before rotating unfinished jobs to the back of the ready queue. A large literature uses machine learning predictors to choose $q$ from a finite candidate grid $\mathcal{Q} \subset \mathbb{R}_{>0}$ at each scheduling snapshot $s$. In arXiv:2612.45606, Hampton and Khan show on Alibaba and Google cluster traces (up to 24,982 test snapshots) that exact-match label accuracy can differ by 90.90 percentage points between two selection rules (fixed largest quantum vs. covering rule) that generate identical schedules and achieve the exact same 91.37% optimal-choice rate for mean completion time $T(s, q)$. Furthermore, they construct two queues sharing the exact same first 32 jobs with disjoint optimal quantum sets, showing that even perfect prediction on a truncated visible window can be suboptimal for the full queue.

Crucially, Hampton and Khan note that their evaluation and prior benchmarks rely on offline trace simulation with known remaining job durations, whereas a real operating-system scheduler operates online with unknown remaining service times, dynamic job arrivals, and non-zero context-switch cost $c \ge 0$. As they explicitly state:
> "Because this study relies on offline simulation with known remaining durations, the benefit of quantum prediction for an online scheduler remains an open question."

## Sources

- [Identical Schedules with Different Accuracy: Evaluation of Time Quantum Prediction for Round Robin Scheduling Using Cluster Traces (arXiv:2612.45606)](https://arxiv.org/abs/2612.45606)
