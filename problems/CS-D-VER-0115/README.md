# Bounded-Memory Monitorability of the Linear-Time Timed μ-Calculus

## Question

Let $T^{\mathrm{lin}}$ be the linear-time modal timed $\mu$-calculus introduced by Amara, Bernardi, Foughali, and Francalanza (ECOOP 2025), interpreted over time-divergent infinite timed traces (timed words) over a finite action alphabet $\Sigma$. A formula $\varphi \in T^{\mathrm{lin}}$ is **violation-monitorable** (resp. **satisfaction-monitorable**, **completely monitorable**) if there exists a sound and violation-complete (resp. satisfaction-complete, both) timed monitor for $\varphi$.

In the unbounded-memory monitoring model $\mathsf{Mon}$, Amara et al. (2025) precisely identified the maximal syntactic fragments $VT^{\mathrm{lin}}$, $ST^{\mathrm{lin}}$, $CT^{\mathrm{lin}}$, and $MT^{\mathrm{lin}} = VT^{\mathrm{lin}} \cup ST^{\mathrm{lin}}$ of $T^{\mathrm{lin}}$. However, some monitorable timed properties (such as bounded response over general intervals $I$) cannot be monitored with bounded memory.

**Open Problem (Amara, Bernardi, Foughali, and Francalanza, ECOOP 2025, Remark 5.29 & Section 7):**
1. Identify the maximal syntactic fragments of $T^{\mathrm{lin}}$ that are **bounded-memory monitorable** (for violation, satisfaction, complete, and general monitorability) over time-divergent infinite timed traces.
2. Characterize the weakest conditions on infinite timed traces under which properties that are not bounded-memory monitorable in general become bounded-memory monitorable.

## Known

From the source abstract (DOI:10.1145/3290365):

> "This paper establishes a comprehensive theory of runtime monitorability for Hennessy-Milner logic with recursion, a very expressive variant of the modal µ-calculus."


- **Expressiveness of $T^{\mathrm{lin}}$:** Amara et al. (ECOOP 2025) proved that $T^{\mathrm{lin}}$ is strictly more expressive than Metric Temporal Logic (MTL) over time-divergent timed traces.
- **Unbounded-memory monitorability solved:** In the same paper, the authors established exact maximal syntactic characterizations of violation-monitorable ($VT^{\mathrm{lin}}$), satisfaction-monitorable ($ST^{\mathrm{lin}}$), completely monitorable ($CT^{\mathrm{lin}}$), and monitorable ($MT^{\mathrm{lin}}$) fragments of $T^{\mathrm{lin}}$ using unbounded-memory monitors $\mathsf{Mon}$.
- **Separation from bounded memory:** As noted in Remark 5.29 of Amara et al. (2025), bounded response is monitorable in $VT^{\mathrm{lin}}$ but is not bounded-memory monitorable in general (it is bounded-memory monitorable when the timing interval $I$ is left-closed at $0$). Thus, bounded-memory monitorability strictly refines $MT^{\mathrm{lin}}$, and its maximal syntactic characterization remains open.
- **Lean 4 formalization note:** Staged prose-only; the batch's `SE1132_BoundedMemoryTimedMonitorability` asked the false universal claim that every monitorable $T^{\mathrm{lin}}$ formula admits a bounded-memory monitor (contradicting Remark 5.29) and left the semantics `sem` as an uninterpreted free function.

## Sources

- Mouloud Amara, Giovanni Bernardi, Mohammed Aristide Foughali, and Adrian Francalanza, *A Theory of (Linear-Time) Timed Monitors*, 39th European Conference on Object-Oriented Programming (ECOOP 2025), LIPIcs Vol. 333, Article 1, pp. 1:1–1:30, [`LIPIcs.ECOOP.2025.1`](https://drops.dagstuhl.de/storage/00lipics/lipics-vol333-ecoop2025/LIPIcs.ECOOP.2025.1/LIPIcs.ECOOP.2025.1.pdf) (Remark 5.29, p. 1:24; Section 7 Conclusion, p. 1:27).
- Luca Aceto, Antonis Achilleos, Adrian Francalanza, Anna Ingólfsdóttir, and Karoliina Lehtinen, *Adventures in Monitorability: From Branching to Linear Time and Back Again*, POPL 2019, [`doi:10.1145/3290365`](https://doi.org/10.1145/3290365).
