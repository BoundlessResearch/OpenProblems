# Exact Cut Complexity of Equal-Length Envy-Free Cake Cutting

## Question

Consider a cake modeled as the unit interval $[0, 1]$ shared among $n \ge 1$ agents whose valuations are given by atomless probability measures $\mu_1, \dots, \mu_n$ supported on $[0, 1]$. Under an *equal-length* constraint, each agent $i$ must be allocated a union of intervals $C_i \subseteq [0, 1]$ of total Lebesgue length $\lambda(C_i) = 1/n$. An allocation $(C_1, \dots, C_n)$ is *envy-free* if $\mu_i(C_j) \le \mu_i(C_i)$ for all $i, j \in \{1, \dots, n\}$.

Let $\kappa_n^{\mathrm{ef}}$ denote the worst-case minimum number of cuts in $(0, 1)$ required to guarantee an equal-length envy-free allocation for every $n$-agent instance. In particular, does $2n - 2$ cuts suffice for all $n \ge 1$ (including composite $n$, starting with $n = 6$), and what is the exact value of $\kappa_n^{\mathrm{ef}}$ for all $n$?

## Known

In *Exact Cut Complexity of Equal-Length Proportional Cake Cutting* (MFCS 2026, `LIPIcs.MFCS.2026.34`; expanded with Bodhayan Roy in `arXiv:2610.19733`, Oct 2026), Yasushi Kawase and Mohammad Azharuddin Sanpui completely determined the cut complexity of *equal-length proportional* cake cutting ($\mu_i(C_i) \ge 1/n$), proving $\kappa_n^{\mathrm{prop}} = 2n - 2$ for every $n \ge 1$ by combining the constrained necklace-splitting theorem of Jojić, Panina, and Živaljević with a recursive Hall-rounding transfer principle.

For the stronger requirement of equal-length *envy-freeness*, identical valuations concentrated near a single point still yield a lower bound of $2n - 2$ cuts, and constrained necklace splitting shows $\kappa_n^{\mathrm{ef}} = 2n - 2$ whenever $n$ is a prime power. For general $n$, Kawase and Sanpui obtain an $O(n^{1.525})$ upper bound via a peeling argument using the Stromquist–Woodall exact-share theorem and prime-gap estimates, leaving open whether $2n - 2$ (or even $O(n)$) cuts suffice for all $n$: *"Using the same constrained necklace-splitting theorem, we also show that $2n-2$ cuts suffice for equal-length envy-freeness when $n$ is a prime power. For all $n$, we give an $O(n^{1.525})$ upper bound via a peeling argument based on the Stromquist-Woodall exact-share theorem. The exact all-$n$ envy-free cut complexity remains open."*

## Lean statement

Re-formalized faithfully in `Statement.lean` as `DriveCurated.Batch209.TC1093.EqualLengthEnvyFreeCakeCutBound` (replacing the discrete integer-cut model in the batch submission, which was provably false already at $n = 2$ when valuations concentrate on a unit interval). Models continuous real cut points `cuts : List ℝ` (`IsValidCutList`), interval pieces `cakePiece`, geometric lengths `pieceLen` and `agentLength`, and atomless probability measures `μ i` supported on `Set.Icc (0 : ℝ) 1`, together with four proved sanity theorems (`isValidCutList_nil`, `pieceLen_nil`, `cakePiece_nil_zero`, and `equalLengthEF_one` establishing the `n = 1` case). Formalized for Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Exact Cut Complexity of Equal-Length Proportional Cake Cutting (Kawase and Sanpui, 2026)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.34)
- [Exact Cut Complexity of Equal-Length Proportional Cake Cutting (Kawase, Roy, and Sanpui, 2026)](https://arxiv.org/abs/2610.19733)
