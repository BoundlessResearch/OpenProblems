# Exact Complexity of Deciding k-A-Completeness of Test Suites for Finite State Machines

## Question

Let $S$ be a deterministic, completely specified finite state machine (Mealy machine) over input alphabet $I$ and output alphabet $O$, let $A \subseteq I^*$ be a finite set of access sequences (typically a state cover of $S$), and let $k \in \mathbb{N}$. The fault domain $\mathcal{U}_A^k$ consists of all deterministic complete Mealy machines $M$ over $(I, O)$ such that every reachable state of $M$ can be reached by a sequence of the form $u \cdot w$ with $u \in A$ and $|w| \le k$. A finite test suite $T \subseteq I^*$ is **$k$-$A$-complete** for $S$ if every implementation $M \in \mathcal{U}_A^k$ that produces the same outputs as $S$ on all tests in $T$ is behaviorally equivalent to $S$ on all of $I^*$.

Given $S$, $A$, $k$, and a finite test suite $T$ as input, what is the computational complexity of deciding whether $T$ is $k$-$A$-complete for $S$?

**Open Problem (`LIPIcs.CONCUR.2025.34` / `arXiv:2410.19405v2`, Section 6):** *"Also, the complexity of deciding whether a test suite is $k$-$A$-complete is still unknown."*

## Known

From the source abstract (arXiv:2410.19405):

> "A fault domain reflects a tester's assumptions about faults that may occur in an implementation and that need to be detected during testing."


- Vaandrager and Melse (`LIPIcs.CONCUR.2025.34` / `arXiv:2410.19405v2`, Jun 2025) introduced the $\mathcal{U}_A^k$ fault domain (whose machines can have exponentially many states in $k$, addressing Hennie's 1964 scalability challenge) and derived an apartness-based sufficient condition for $k$-$A$-completeness on observation trees.
- Using this sufficient condition, they proved that the classical Wp and HSI test generation methods always produce $k$-$A$-complete test suites (when $A$ is a state cover and $k$ bounds the extra state depth), whereas three other prominent $m$-complete methods (H, SPY, and SPYH) do not always yield $k$-$A$-complete test suites.
- Subsequent 2025 work (e.g., Pellen's 2025 MSc thesis extending $k$-$A$-completeness to Mealy machines with timers) did not resolve the exact decision complexity class (e.g., $\mathrm{P}$ vs. $\mathrm{coNP}$-complete vs. $\mathrm{PSPACE}$-complete) of testing whether a given suite $T$ is $k$-$A$-complete.

## Sources

- Frits Vaandrager and Ivo Melse, "New Fault Domains for Conformance Testing of Finite State Machines", *36th International Conference on Concurrency Theory (CONCUR 2025)*, LIPIcs Vol. 348, pp. 34:1–34:19, [doi:10.4230/LIPIcs.CONCUR.2025.34](https://doi.org/10.4230/LIPIcs.CONCUR.2025.34); extended version [arXiv:2410.19405v2](https://arxiv.org/abs/2410.19405), Jun 11, 2025, Section 6.
