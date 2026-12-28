# O((log n)^(d+1)) Discrepancy Conjecture for Online Two-Thinning

## Question

Let $X_1, X_2, \dots$ be an infinite sequence of independent uniformly distributed points in $[0, 1]^d$ ($d \ge 1$). In the *online two-thinning* game, an overseer inspects each point $X_t$ sequentially (possibly using fresh randomness) and decides irreversibly whether to keep or discard $X_t$, subject to the constraint that at least one of every two consecutive arrivals must be kept (if $X_{t-1}$ was discarded, $X_t$ must be kept).

For the first $n$ kept points $P_n = \{Y_1, \dots, Y_n\} \subset [0, 1]^d$, define the (unnormalized) axis-aligned box discrepancy
$$D(P_n) = \sup_{0 \le a_i \le b_i \le 1} \Bigl| \bigl|\{Y \in P_n : Y \in \prod_{i=1}^d [a_i, b_i]\}\bigr| - n \prod_{i=1}^d (b_i - a_i) \Bigr|.$$
Does there exist, for every dimension $d \ge 1$, a measurable online two-thinning strategy that almost surely guarantees
$$D(P_n) = O\bigl((\log n)^{d + 1}\bigr)$$
for all $n \ge 2$?

## Known

Unthinned i.i.d. uniform sequences in $[0, 1]^d$ suffer discrepancy $\Theta(\sqrt{n})$, while offline low-discrepancy constructions (such as Halton and Sobol sequences) achieve $O(\log^d n)$ discrepancy, which is conjectured optimal.

In *The power of online thinning in reducing discrepancy* (`arXiv:1608.02895`, *Probability Theory and Related Fields* 174 (2019), 103–121), Raaz Dwivedi, Ohad N. Feldheim, Ori Gurel-Gurevich, and Aaditya Ramdas proved that an online Haar-based randomized two-thinning algorithm achieves $O(\log^{2d+1} n)$ box discrepancy almost surely for any $d \ge 1$ (and $O(\log^2 n)$ for $d = 1$), while showing that deterministic two-thinning cannot beat $\Omega(\sqrt{n})$. They proposed an improved, simplified randomized Haar two-thinning strategy and stated **Conjecture 2**: *"In addition, we suggest an improved and simplified strategy which we conjecture to guarantee discrepancy of $O(\log^{d+1} n)$ (compare with $\theta(\log^d n)$, the best known construction of a low discrepancy sequence)."* Subsequent research on kernel and Stein thinning has studied analogous discrepancy guarantees in reproducing kernel Hilbert spaces, leaving Conjecture 2 for axis-aligned boxes in $[0, 1]^d$ open.

## Lean statement

Re-formalized faithfully in `TC1092.lean` as `DriveCurated.Batch208.TC1092.OnlineTwoThinningDiscrepancyConjecture` (replacing the discrete deterministic grid ensemble formalization in the batch submission, which was provably false on repeated-point ensembles and omitted box checks). Uses Mathlib's infinite product probability measure `MeasureTheory.Measure.infinitePi` over i.i.d. uniform arrivals in `[0, 1]^d` paired with independent `[0, 1]` coins (`iidStreamMeasure`), measurable randomized online strategies `OnlineTwoThinningStrategy`, `simulateThinning`, `firstNKept`, and `boxDiscrepancy`, together with proved probability instances and sanity theorems (`simulateThinning_invariant`, `firstNKept_length`, `boxDiscrepancy_nonneg`, and `alternatingStrategy`). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [The power of online thinning in reducing discrepancy (Dwivedi, Feldheim, Gurel-Gurevich, and Ramdas, 2019)](https://arxiv.org/abs/1608.02895)
