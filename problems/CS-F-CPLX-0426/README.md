# Zero GapP-Dimension of BQP/qpoly (Quantum Advice)

## Question

Let $\mathrm{dim}_{\mathrm{GapP}}(\mathcal{C}) \in [0, 1]$ denote the GapP-dimension of a complexity class $\mathcal{C} \subseteq \mathbf{C}$ in Cantor space, defined via GapP-computable $s$-gales (counting martingales whose values are quotients of GapP functions). Let $\mathrm{BQP}/\mathrm{qpoly}$ be the class of decision problems decidable in bounded-error quantum polynomial time with polynomial-size quantum advice states.

Does $\mathrm{BQP}/\mathrm{qpoly}$ have GapP-dimension $0$, i.e., $\mathrm{dim}_{\mathrm{GapP}}(\mathrm{BQP}/\mathrm{qpoly}) = 0$? (More generally, what are the GapP-measure and GapP-dimension of $\mathrm{BQP}/\mathrm{qpoly}$ and small quantum circuit classes?)

## Known

- **Counting measures and GapP-dimension (Hitchcock, Sekoni, and Shafei, CCC 2025):** The authors introduce counting martingales for $\#\mathrm{P}$, $\mathrm{SpanP}$, and $\mathrm{GapP}$, inducing resource-bounded measures $\mu_{\Delta}$ and constructive Hausdorff dimensions $\mathrm{dim}_{\Delta}$ refining $\mathrm{PSPACE}$-measure and $\mathrm{PSPACE}$-dimension ($\mathrm{dim}_{\mathrm{GapP}}(X) \ge \mathrm{dim}_{\mathrm{PSPACE}}(X)$).
- **Acceptance probability martingale for classical quantum bounds (CCC 2025, Section 4.2 & Section 6.2):** By betting according to the acceptance probabilities of quantum Turing machines and quantum circuits via an acceptance-probability GapP-martingale (Construction 4.9), they show that $\mathrm{BQP}$ has GapP-dimension $0$ (Corollary 4.16), subexponential quantum circuit size $\mathrm{BQSIZE}(o(2^n/n))$ has GapP-dimension $0$ (Theorem 6.10), and $\mathrm{BQP}/\mathrm{poly}$ (polynomial-time quantum computation with *classical* advice) has GapP-dimension $0$ (Corollary 6.11).
- **Barrier for quantum advice:** For classical advice ($\mathrm{BQP}/\mathrm{poly}$), a GapP-martingale can enumerate or compress over classical polynomial advice strings, whereas a quantum advice state $|\psi_n\rangle$ over $\mathrm{poly}(n)$ qubits ranges over a continuous Hilbert space $\mathbb{C}^{2^{\mathrm{poly}(n)}}$ and cannot be directly discretized by the same GapP counting argument. Separately, classical circuit results like $\mathrm{dim}_{\#\mathrm{P}}(\mathrm{SIZE}(\alpha 2^n)) = \alpha$ (Theorem 6.5) also remain open for quantum circuits ($\mathrm{BQSIZE}$) and quantum advice.
- **Lean 4 formalization note:** Staged prose-only; formalizing $\mathrm{BQP}/\mathrm{qpoly}$ and $\mathrm{dim}_{\mathrm{GapP}}$ requires quantum Turing machines / unitary quantum circuits with quantum advice states over $\mathbb{C}^{2^{\mathrm{poly}(n)}}$, GapP counting functions, and rational $s$-gale success criteria in Cantor space, none of which exist in Mathlib `v4.36.0` (and Batch `Domain6_TheoryCS.lean` used unconstrained `Prop` placeholders).

In the primary source ([arXiv:2508.07619](https://arxiv.org/abs/2508.07619)), the authors state verbatim: "The resulting counting measures and dimensions are intermediate in power between the standard time-bounded and space-bounded notions, enabling finer-grained analysis where space-bounded measures are known, but time-bounded measures remain open."

## Sources

- John M. Hitchcock, Adewale Sekoni, and Hadi Shafei, *Counting Martingales for Measure and Dimension in Complexity Classes*, 40th Computational Complexity Conference (CCC 2025), LIPIcs Vol. 339, Article 20, pp. 20:1–20:35, Corollary 4.16, Theorem 6.10, Corollary 6.11, and Section 6.2: https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/LIPIcs.CCC.2025.20/LIPIcs.CCC.2025.20.pdf
- ArXiv full version: https://arxiv.org/abs/2508.07619
