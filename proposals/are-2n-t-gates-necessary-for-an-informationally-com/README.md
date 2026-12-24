# Are 2n T gates necessary for an informationally complete single-setting measurement of n qubits?

## Question

Take n data qubits and any number m of ancilla qubits in the state $|0\rangle^m$, and a circuit U on the n+m qubits built from Hadamard, phase (S), CNOT and T gates. The effective POVM has elements $\mu_b=(I\otimes\langle0|^{\otimes m})\,U^\dagger|b\rangle\langle b|U\,(I\otimes|0\rangle^{\otimes m})$ for $b\in\{0,1\}^{n+m}$, and it is informationally complete if the $\mu_b$ span all $2^n\times2^n$ matrices (dimension $4^n$). Is it true that no such circuit with fewer than 2n T gates is informationally complete, for every n and every m?

## Known

Lo Monaco, Lorenzo, Ferraro, Paternostro, Palma and Innocenti (The non-stabilizerness cost of quantum state estimation, arXiv:2510.00157v2, 2025) prove in their abstract "that at least 2n/log2 3 such gates are necessary for informational completeness, and that 2n suffice. We conjecture that 2n gates are indeed both necessary and sufficient." Their Conjecture 2 reads "There are IC t-doped POVMs iff t ≥ 2n." Circuits with only Clifford gates and stabilizer ancillas are never informationally complete whatever the number of ancillas (Theorem 1). For maximally entangled measurements with t ≤ n the largest span dimension is 2^n (3/2)^t (Theorem 6). Exhaustive numerical search found no informationally complete circuit with t < 2n for n = 1, 2, 3, and 10^6 random circuits with n = m = 4 gave none either. The gap between the proved lower bound 2n/log2(3), about 1.26n, and 2n is open. A scratch random-circuit computation in December 2026 reproduced the span dimensions 2^n (3/2)^t at small t. Searches of arXiv (ti and all queries, December 2026) and the web found no follow-up resolving the conjecture.

## Sources

- [The non-stabilizerness cost of quantum state estimation (Lo Monaco, Lorenzo, Ferraro, Paternostro, Palma, Innocenti)](https://arxiv.org/abs/2510.00157)
