# Near-Linear-Time Quantum State Tomography for Sparse Rank-r Mixed States

## Question

Let $\rho \in \mathbb{C}^{2^n \times 2^n}$ be an unknown $n$-qubit mixed quantum state of rank at most $r \ge 2$ that is $k$-sparse in the computational basis, meaning there exists a subset $S \subseteq \{0, 1\}^n$ with $|S| \le k$ such that
$$\rho = \Pi_S \rho \Pi_S, \qquad \Pi_S := \sum_{x \in S} |x\rangle\langle x|.$$

Given copies $\rho^{\otimes m}$ of $\rho$, the parameters $(n, k, r)$, and an infidelity target $\varepsilon \in (0, 1/2]$, does there exist a uniform quantum tomography algorithm (consisting of a quantum circuit over $\{H, T, \mathrm{CNOT}\}$ gates acting on $\rho^{\otimes m} \otimes |0^a\rangle\langle 0^a|$ followed by computational-basis measurement and deterministic classical post-processing) that uses $m \le \tilde{O}(kr / \varepsilon)$ copies and total gate and classical runtime complexity
$$\tilde{O}\!\left(\frac{nkr}{\varepsilon}\right)$$
(matching the optimal $\Omega(kr / \varepsilon)$ copy lower bound and $\Omega(nkr / \varepsilon)$ input-reading lower bound up to polylogarithmic factors in $n, k, r, 1/\varepsilon$), and outputs with probability at least $2/3$ a classical description of a $k$-sparse rank-$r$ density matrix $\hat{\rho}$ achieving Uhlmann fidelity $F(\rho, \hat{\rho}) \ge 1 - \varepsilon$?

## Known

Aniruddha Sen (*Learning Sparse Quantum States*, `arXiv:2609.12219v1`, September 10, 2026, Theorems 1.1 and 1.2) resolved the pure-state ($r = 1$) case by giving an algorithm that learns any $n$-qubit $k$-sparse pure state to infidelity $\varepsilon$ using $\tilde{O}(k / \varepsilon)$ copies and $\tilde{O}(kn / \varepsilon)$ time via single-copy measurements with linear hash circuits over $\mathbb{F}_2$ and probability bucketing. Extending the $\tilde{O}(n / \varepsilon)$-time pure-state Pauli tomography algorithm of Sabee Grewal, M. Gupta, William He, Aniruddha Sen, and Mihir Singhal (*Nearly Time-Optimal Pure State Tomography with Pauli Measurements*, `arXiv:2601.04444`, January 2026) to arbitrary $k$-sparse rank-$r$ mixed states via the random purification channel of Angelos Pelecanos, Jack Spilecki, Ewin Tang, and John Wright (*Mixed state tomography reduces to pure state tomography*, `arXiv:2511.15806`, November 2025) and Filippo Girardi, Francesco Anna Mele, and Ludovico Lami (*Random purification channel made simple*, `arXiv:2511.23451`, November 2025), Sen achieved near-optimal sample complexity $m = \tilde{O}(kr / \varepsilon)$ (matching the Appendix A lower bound $\Omega(kr / \varepsilon)$), but with $\mathrm{poly}(m, n)$ gate complexity because known implementations of the random purification channel use the Schur transform. In the Abstract and Section 1.4 (*Open Questions*), Sen posed the time-complexity question for $r > 1$:

> *"Obtaining time complexity nearly matching the sample complexity, for $r>1$, remains an important open question."*

Related subsequent work by Su-un Lee, Liang Jiang, and Kunal Sharma (*Learning sparse quantum states from single-qubit measurements*, `arXiv:2609.35648v1`, September 2026) addresses learning $s$-sparse states in unknown product bases from single-qubit measurements with polynomial or quasipolynomial classical computation, leaving near-linear $\tilde{O}(nkr/\varepsilon)$ time tomography for rank-$r$ mixed states ($r > 1$) open.

## Lean statement

Formalized cleanly in [`TC1133.lean`](../../Boundless/Problems/Curated/TC1133.lean) as [`DriveCurated.Batch219.TC1133.SparseMixedStateNearLinearTimeTomography`](../../Boundless/Problems/Curated/TC1133.lean), representing $k$-sparse rank-$r$ density matrices $\rho \in \mathrm{Matrix}\,(\mathrm{Fin}\,n \to \mathrm{Bool})\,(\mathrm{Fin}\,n \to \mathrm{Bool})\,\mathbb{C}$ directly via normalized sparse ensembles `W : Fin r → (Fin n → Bool) → ℂ` (`∑ j x, Complex.normSq (W j x) = 1`, supported on a set `S` of size at most `k`), multi-copy unitary evolution over `{H, T, CNOT}` gates on `m * n + a` qubits with exact Born outcome probabilities `bornProbCircuit`, uniform two-tape deterministic Turing machines `genTM` and `postTM` running within `C * B * (Nat.log 2 (B + 2) + 2) ^ d` steps for `B = Nat.ceil ((n * k * r * eDen : ℝ) / eNum)`, and exact Uhlmann fidelity via `HasUhlmannFidelityAtLeast` (`∃ E Φ₁ Φ₂, ...`). Proved sanity theorems establish unitarity of `{H, T, CNOT}` (`gateH_unitary`, `gateT_unitary`, `gateCNOT_unitary`), norm preservation (`applyCircuit_preserves_normSq`), density-matrix trace conservation (`densityOfEnsemble_trace_one`), exact Born probability normalization (`bornProbCircuit_sum_eq_one`), and self-fidelity `1 ≥ 1 - ε` (`uhlmannFidelity_self_ge`).

## Sources

- [Learning Sparse Quantum States (Sen, 2026)](https://arxiv.org/abs/2609.12219)
- [Mixed state tomography reduces to pure state tomography (Pelecanos, Spilecki, Tang, and Wright, 2025)](https://arxiv.org/abs/2511.15806)
- [Random purification channel made simple (Girardi, Mele, and Lami, 2025)](https://arxiv.org/abs/2511.23451)
- [Nearly Time-Optimal Pure State Tomography with Pauli Measurements (Grewal, Gupta, He, Sen, and Singhal, 2026)](https://arxiv.org/abs/2601.04444)
- [Learning sparse quantum states from single-qubit measurements (Lee, Jiang, and Sharma, 2026)](https://arxiv.org/abs/2609.35648)
