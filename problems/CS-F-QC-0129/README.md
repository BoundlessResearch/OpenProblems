# Polylogarithmic-Ancilla Constant-Depth Single-Qubit Unitary Synthesis over Clifford+T+Fanout

## Question

Consider constant-depth unitary quantum circuits ($\mathsf{QNC}_f^0$) over the fixed universal gate set $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$ acting on $1$ target qubit and $a$ clean ancilla qubits initialized in $|0^a\rangle$ (and returned to $|0^a\rangle$), without pre-supplied catalytic resource states or intermediate measurements.

Can an arbitrary single-qubit unitary $U \in U(2)$ be approximated to Euclidean operator-norm error $\varepsilon \in (0, 1/2]$ (up to a global phase $e^{i\theta}$) by a constant-depth circuit over $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$ using only $\operatorname{polylog}(1/\varepsilon)$ clean ancillae? That is, do there exist universal constants $d, k \in \mathbb{N}$ and $c > 0$ such that for every $\varepsilon \in (0, 1/2]$ and every $U \in U(2)$, some depth-$d$ circuit over $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$ with $a \le c\,(\log(1/\varepsilon))^k + c$ clean ancillae approximates $U \otimes I_a$ within $\varepsilon$ on states $|\psi\rangle \otimes |0^a\rangle$?

## Known

With unbounded quantum Fanout and arbitrary single-qubit rotations, the constant-depth quantum circuit hierarchy collapses: $\mathsf{QNC}_f^0 = \mathsf{QAC}_f^0 = \mathsf{QTC}_f^0$ (Høyer–Špalek 2005; Takahashi–Tani 2016). Restricting to the fixed discrete gate set $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$:

- Kim (2025, arXiv:2506.15147) achieved constant-depth single-qubit synthesis using Clifford+$T$ and Fanout with pre-supplied catalytic resource states.
- Vasconcelos (2026) achieved clean, unitary constant-depth synthesis in $\mathsf{QAC}_f^0$ (with generalized Toffoli gates) using $O(\log^{1+\delta}(1/\varepsilon))$ clean ancillae.
- Folkertsma and Speelman (2026) proved qualitative gate-set robustness for $\mathsf{QNC}_f^0$ over $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$, obtaining a clean synthesis protocol with $2^{O((\log\log(1/\varepsilon))^2)}$ ancillae.

In *How OpenAI Proved Parity $\notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity* (arXiv:2612.13040v1, Dec 2026, Section 8.2), Grier, Morris, and Vasconcelos pose **Open Problem 8.6**: *"Can an arbitrary single-qubit unitary be approximated to error $\varepsilon$ by a constant-depth circuit over $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$ using only $\operatorname{polylog}(1/\varepsilon)$ ancillae, without pre-supplied resource states or intermediate measurements?"*

## Lean statement

Formalized constructively in `Statement.lean` as `AI4S_AS1574.QNCf0PolylogAncillaSingleQubitSynthesis`, defining computational basis states `Basis n`, elementary gates `QNCfGate n` (`H`, `T`, `CNOT`, `Fanout`), pairwise-disjoint parallel layers `LayerValid`, circuit evaluation `applyCircuit`, clean ancilla embedding `embedClean`, and global-phase-invariant operator-norm approximation `ApproximatesClean`, together with five proved sanity theorems (`l2NormSq_nonneg`, `applyGate_CNOT_involutive`, `applyGate_Fanout_involutive`, `applyGate_H_involutive`, `empty_circuit_approximates_id`).

## Sources

- [How OpenAI Proved Parity ∉ QAC0 and the State of Quantum Circuit Complexity (Grier, Morris, and Vasconcelos, 2026)](https://arxiv.org/abs/2612.13040)
