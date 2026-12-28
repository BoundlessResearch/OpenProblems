# Separation of Reversible and Irreversible Joint Space-Time Complexity Classes

## Question

Let $\mathsf{TISP}(T, S)$ denote the class of languages decided by a conventional deterministic multi-tape Turing machine in time $T(n)$ and space $S(n)$, and let $\mathsf{RTISP}(T, S)$ denote the analogous class for reversible deterministic multi-tape Turing machines (whose single-step transition relation on full machine configurations is globally injective).

Does there exist a language $L$ and computable time/space bounds $T(n) \ge n + 1$, $S(n) \ge \max(n, 1)$ (accounting for input size, outside the sublinear read-only-input regime) such that $L \in \mathsf{TISP}(T, S)$, yet for every constant $C \ge 1$,
$$L \notin \mathsf{RTISP}(C \cdot T(n) + C,\, C \cdot S(n) + C)?$$
More generally, are the joint space-time product complexity classes separated for reversible versus irreversible multi-tape Turing machines, and does Bennett's pebbling simulation minimize the reversible space-time overhead?

## Known

While reversible Turing machines match irreversible Turing machines in standalone time (Lecerf 1963; Bennett 1973, with constant space-overhead blowup if linear space is available) and standalone space (Lange–McKenzie–Tapp 2000, showing $\mathsf{L} = \mathsf{RevL}$ and $\mathsf{PSPACE} = \mathsf{RevPSPACE}$ in exponential time), simultaneous bounds on time and space exhibit sharp tradeoffs in pebble-game models. Bennett (1989) gave general reversible simulations trading time $T$ and space $S$ at an asymptotic overhead such as $O(S \log(T/S))$ space in time $T^{1+\varepsilon}$ (or $S \cdot 2^{O(\sqrt{\log T})}$ space-time product).

In *Relativized Separation of Reversible and Irreversible Space-Time Complexity Classes* (`arXiv:1708.08480` `[cs.ET]`, MIT Reversible Computing Memo #M06, 2017), Michael P. Frank and M. Josephine Ammer proved an oracle (relativized) separation between $\mathsf{RTISP}$ and $\mathsf{TISP}$ as well as lower bounds for read-only-input pebble models, and conjectured: *"Time and space complexity classes for reversible machines match conventional ones, but we conjecture that the joint space-time complexity classes are different, and that a particular reduction by Bennett minimizes the space-time product complexity of general reversible computations."* Unrelativized unconditional separation of general multi-tape $\mathsf{RTISP}$ and $\mathsf{TISP}$ remains open. (This problem is distinct from `CS-F-CPLX-0218`, which studies reversible pebbling games specifically on complete binary trees.)

## Lean statement

Formalized cleanly from scratch in `Statement.lean` as `DriveCurated.Batch208.TC1091.ReversibleSpaceTimeSeparationConjecture` (replacing the unconstrained `ConfigMachine` model in the batch submission). Defines uniform finite-state `k`-work-tape Turing machines (`MultiTM k q`) with read-only two-way input access (`inputAt`), full configurations `CoreConfig`, single-step transition `stepCore`, global configuration injectivity `IsReversibleMultiTM`, joint time-and-visited-space execution `runSpaceTime`, and the classes `InTISP` and `InRTISP`, together with four proved sanity theorems (`shiftZ_injective`, `rtisp_subset_tisp`, `isReversibleMultiTM_shiftRight`, and `inTISP_univ`). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Relativized Separation of Reversible and Irreversible Space-Time Complexity Classes (Frank and Ammer, 2017)](https://arxiv.org/abs/1708.08480)
