# Does Buss's hierarchy of bounded arithmetic theories $T_2^i$ fail to collapse, i.e. is $T_2^i\neq T_2^j$ for some $i>j\ge1$?

## Question

Let $T_2^i$ be Buss's first-order theory in the language $\{0,S,+,\cdot,\lfloor x/2\rfloor,|x|,\#,\le\}$ axiomatized by the open BASIC axioms and induction for $\Sigma_i^b$ formulas. Are there $i>j\ge1$ such that $T_2^i$ and $T_2^j$ have different theorems, i.e. some sentence is provable in $T_2^i$ but not in $T_2^j$?

## Known

Buss (1986) introduced the hierarchy $S_2^1\subseteq T_2^1\subseteq S_2^2\subseteq T_2^2\subseteq\cdots$. Krajíček, Pudlák and Takeuti (1991) showed that $T_2^i=S_2^{i+1}$ implies that the polynomial hierarchy collapses, so a collapse of the $T_2$ hierarchy would collapse PH (compare CS-F-CPLX-0011), but no unconditional separation of any two levels is known. Oliveira (Meta-Mathematics of Computational Complexity Theory, SIGACT News Complexity Theory Column, arXiv:2504.04416, 2025) notes that a proof that the hierarchy does not collapse would show that $\mathsf{PV}_1$ does not prove $\mathsf P=\mathsf{NP}$ (his Open Problem 5.3), and states "Open Problem 5.5. Show that for some i > j ≥ 1 we have $T_2^i\neq T_2^j$." Yamagata (Separation of bounded arithmetic using a consistency statement, arXiv:1904.06782, 2019, unrefereed) claims $S_2^1\subsetneq S_2^{2D+5}$ for some $D$, which would imply $\mathsf P\ne\mathsf{NP}$; the claim is not accepted, would only show that some inclusion in the chain above is strict (not necessarily one between two $T_2$ levels), and Oliveira still lists the problem as open in 2025. Ježil and Tsintsilidas (Parallelism and Adaptivity in Student-Teacher Witnessing, arXiv:2602.19934, 2026) obtain only conditional separations of other theories. Related site entries: finite axiomatizability of $I\Delta_0$ (CS-F-LOG-0090), infinitude of the polynomial hierarchy (CS-F-CPLX-0011). arXiv and web searches in December 2026 found no accepted separation.

## Sources

- [Meta-Mathematics of Computational Complexity Theory](https://arxiv.org/abs/2504.04416)
- [Separation of bounded arithmetic using a consistency statement](https://arxiv.org/abs/1904.06782)
- [Parallelism and Adaptivity in Student-Teacher Witnessing](https://arxiv.org/abs/2602.19934)
