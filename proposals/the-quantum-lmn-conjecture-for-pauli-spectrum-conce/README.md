# The Quantum LMN Conjecture for Pauli-Spectrum Concentration of Constant-Depth QAC0 Circuits

## Question

Let $C$ be a depth-$d$ $\mathsf{QAC}^0$ circuit on $N = n + a$ qubits ($n \ge 1$ input qubits and $a \le (n+1)^c$ ancilla qubits prepared in $|0^a\rangle$) with $G$ generalized Toffoli / controlled-$Z$ gates (where arbitrary single-qubit unitaries are free before and after each multi-qubit layer, so only multi-qubit layers count toward depth $d$), implementing a single-output quantum channel $\mathcal{E}$ on output qubit $O$ (tracing out the remaining $n + a - 1$ garbage qubits). Let $\Phi_{\mathcal{E}}$ be the unnormalized Choi representation of $\mathcal{E}$ on $n + 1$ qubits, with Pauli coefficients
$$\widehat{\Phi_{\mathcal{E}}}(P \otimes Q) = 2^{-(n+1)} \operatorname{Tr}\bigl[(P \otimes Q)\Phi_{\mathcal{E}}\bigr]$$
and high-degree Pauli mass $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] = \sum_{|P \otimes Q| > k} |\widehat{\Phi_{\mathcal{E}}}(P \otimes Q)|^2$.

Does the **Quantum LMN Conjecture** hold for $\mathsf{QAC}^0$ circuits with polynomial ancillae: for every fixed depth $d \ge 1$ and polynomial ancilla exponent $c \in \mathbb{N}$, do there exist constants $A > 0$, $B \in \mathbb{N}$, and $\alpha > 0$ (depending only on $d$ and $c$) such that every depth-$d$ $\mathsf{QAC}^0$ circuit on $n + a$ qubits ($a \le (n+1)^c$) satisfies
$$\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] \le A\,(G + 1)^B\, 2^{-\alpha k^{1/d}} \qquad (\forall k \in \mathbb{N})?$$

## Known

In *Parity $\notin \mathsf{QAC}^0 \iff \mathsf{QAC}^0$ is Fourier-Concentrated* (Lucas Gretta, `arXiv:2604.02793`, 2026) and the subsequent 2026 resolution of Moore's conjecture ($\mathsf{Parity} \notin \mathsf{QAC}^0$), product projection localization establishes exponential decay of the Pauli spectrum only above polynomial degree $k \ge N^t$. By contrast, the Quantum LMN bound $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] \le \operatorname{poly}(G + 1)\, 2^{-\Omega(k^{1/d})}$ (Nadimpalli et al., Conjecture 1) yields inverse-polynomial tails already at polylogarithmic degree $k = O_d((\log N)^d)$, sharp $\exp(\Omega_d(n^{1/d}))$ lower bounds against $\mathsf{Parity}$, and quasipolynomial-time learning algorithms for $\mathsf{QAC}^0$ channels.

In *How OpenAI Proved Parity $\notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity* (`arXiv:2612.13040v1`, Dec 2026, Section 8.1), Grier, Morris, and Vasconcelos list this as **Open Problem 8.1**: *"For polynomial ancillae, the conjecture asserts that for every $k$, $\mathbf{W}^{>k}[\Phi_{\mathcal{E}}] \le \operatorname{poly}(G+1)\, 2^{-\Omega(k^{1/d})}$."* Subsequently, Fernando Granha Jeronimo (*An Exponential Lower Bound for Parity in $\mathsf{QAC}^0$*, `arXiv:2612.35356v1`, Dec 21, 2026) established the conjectured exponent for $d = 1, 2$ and a weaker exponent for $d \ge 3$; the full $2^{-\Omega(k^{1/d})}$ bound for general depth $d \ge 3$ remains open.

## Lean statement

Formalized constructively in `Statement.lean` as `AS1578.AS1578_quantum_lmn_conjecture`, explicitly defining `SingleQubitLayer` (arbitrary single-qubit unitaries on every qubit), `MultiCZLayer` (pairwise-disjoint multi-qubit generalized `CZ` gates), `QACCircuit` (interleaving `d` multi-qubit `CZ` layers with free single-qubit layers, matching §2.2 of Grier–Morris–Vasconcelos 2026), unitary `circuitUnitary`, Toffoli count `toffoliCount`, unnormalized Choi matrix `choiEntry`, $(n+1)$-qubit Pauli tensor entries `pauliTensorEntry`, Pauli coefficients `pauliCoeff`, and high-degree Pauli mass `pauliWeightAbove` matching Equations (7.10)–(7.11) of the source, together with four proved sanity theorems (`pauliWeight_le`, `pauliWeightAbove_nonneg`, `pauliWeightAbove_antitone`, `pauliWeightAbove_eq_zero_of_ge`).

## Sources

- [How OpenAI Proved Parity ∉ QAC0 and the State of Quantum Circuit Complexity (Grier, Morris, and Vasconcelos, 2026)](https://arxiv.org/abs/2612.13040)
- [Parity ∉ QAC0 ⇔ QAC0 is Fourier-Concentrated (Lucas Gretta, 2026)](https://arxiv.org/abs/2604.02793)
- [An Exponential Lower Bound for Parity in QAC0 (Fernando Granha Jeronimo, 2026)](https://arxiv.org/abs/2612.35356)
