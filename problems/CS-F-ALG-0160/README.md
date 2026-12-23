# Can the approximation ratio 3 for $P\mid\mathrm{prec},\mathrm{pmtn}\mid\sum w_jC_j$ be beaten in polynomial time?

## Question

Jobs with processing times $p_j$, weights $w_j\ge0$ and precedence constraints are scheduled preemptively (with migration) on $m$ identical machines; a job may start only after all its predecessors have completed. The goal is to minimise $\sum_j w_jC_j$. The source asks for the exact approximability of this problem. The yes/no question recorded here: is there a polynomial-time $\alpha$-approximation algorithm for some constant $\alpha<3$?

## Known

Hall, Schulz, Shmoys and Wein (1997) gave a 3-approximation. Jäger and Warode (Simple Approximation Algorithms for Minimizing the Total Weighted Completion Time of Precedence-Constrained Jobs, arXiv:2309.12031, 2023) give a simple strongly polynomial 3-approximation that is also non-clairvoyant. Under a variant of the Unique Games Conjecture no ratio below 2 is possible already on one machine. Section 6: \"Also for preemptive scheduling on identical parallel machines, the presented algorithm has the best known performance guarantee of any approximation algorithm and of any non-clairvoyant algorithm, although no matching (conditional) lower bounds exist in this case. So it remains open to determine the exact approximability as well as the best possible competitive ratio of a non-clairvoyant algorithm.\" The source does not single out the question whether 3 can be beaten. It is recorded here as the first yes/no step toward the exact approximability. Searches of arXiv (precedence with preemption and weighted completion; precedence and weighted completion in the title) and a web search in December 2026 found nothing better than 3. Related site entries: CS-D-OS-0004 ($1\mid\mathrm{prec}\mid\sum w_jC_j$) and CS-F-ALG-0022 (communication delays).

## Sources

- [Simple Approximation Algorithms for Minimizing the Total Weighted Completion Time of Precedence-Constrained Jobs](https://arxiv.org/abs/2309.12031)
