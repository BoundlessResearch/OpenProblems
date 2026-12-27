# Constant-Depth QAC0 Preparation of Superpolylogarithmic-Weight Dicke States

## Question

For $0 \le k \le n$, the $n$-qubit weight-$k$ Dicke state is the uniform superposition over all computational basis strings of Hamming weight $k$:
$$|D_k^n\rangle = \binom{n}{k}^{-1/2} \sum_{|x| = k} |x\rangle.$$

Can constant-depth $\mathsf{QAC}^0$ circuits (arbitrary single-qubit unitaries and unbounded-width generalized controlled-$Z$ / Toffoli gates with polynomial ancillae $a \le c n^c$ initialized to $|0^a\rangle$) prepare $|D_{k(n)}^n\rangle$ to fidelity at least $1 - 1/n$ for weights $k(n)$ that are superpolylogarithmic yet subpolynomial in $n$, canonically $k(n) = \lfloor 2^{\sqrt{\log_2 n}} \rfloor$?

## Known

Following the 2026 resolution of Moore's conjecture ($\mathsf{Parity} \notin \mathsf{QAC}^0$), the complexity of preparing Dicke states in $\mathsf{QAC}^0$ is settled in both the polylogarithmic and polynomial weight regimes:

- **Lower bound (polynomial weights)**: Gretta, Gupta, and Joshi (2026), combined with $\mathsf{Parity} \notin \mathsf{QAC}^0$, prove unconditionally that $\mathsf{QAC}^0$ circuits cannot prepare $|D_k^n\rangle$ whenever $k \in [n^\alpha, n - n^\alpha]$ for any fixed $\alpha \in (0, 1)$.
- **Upper bound (polylogarithmic weights)**: Gretta, Gupta, Joshi, and collaborators (arXiv:2604.15298, 2026) show that $|D_k^n\rangle$ can be prepared exactly in $\mathsf{QAC}^0$ whenever $k = \operatorname{polylog}(n)$.

In *How OpenAI Proved Parity $\notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity* (arXiv:2612.13040v1, Dec 2026, Sections 7.3 & 8.1), Grier, Morris, and Vasconcelos state **Open Problem 8.2**: *"Can $\mathsf{QAC}^0$ circuits prepare $|D_k^n\rangle$ for weights $k$ that are superpolylogarithmic but subpolynomial in $n$, for example $k = 2^{\sqrt{\log n}}$?"* Because preparing $|D_k^n\rangle$ for $k \le n/2$ is $\mathsf{QAC}^0$-equivalent to $k$-qubit quantum Fanout, this regime is closely tied to sharper quantitative $\mathsf{QAC}^0$ Fourier-concentration bounds.

## Lean statement

Formalized constructively in `AS1575.lean` as `AI4S_AS1575.QAC0PreparesSuperPolylogDickeStates`, defining `QACGate m` (arbitrary single-qubit unitaries and unbounded-width generalized `CZ S`), disjoint-support layers `QACLayerValid`, `QACCircuit`, the Dicke state `dickeState n k`, ancilla-traced fidelity `dickeFidelity C k` matching Proposition 7.4 of the source, and `superPolylogWeight n`, together with three proved sanity theorems (`dickeFidelity_nonneg`, `applyQACGate_CZ_involutive`, `empty_circuit_prepares_dicke_zero`).

## Sources

- [How OpenAI Proved Parity ∉ QAC0 and the State of Quantum Circuit Complexity (Grier, Morris, and Vasconcelos, 2026)](https://arxiv.org/abs/2612.13040)
- [Polylogarithmic-Weight Dicke States in QAC0 and Arbitrary Symmetric States in QAC0_f (2026)](https://arxiv.org/abs/2604.15298)
