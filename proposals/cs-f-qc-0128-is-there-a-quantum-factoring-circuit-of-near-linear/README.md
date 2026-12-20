# Is there a quantum factoring circuit of near-linear size using a near-linear number of qubits?

## Question

Is there a quantum circuit family that factors every $n$-bit integer (with bounded error, uniformly generated, with efficient classical post-processing) using $n^{1+o(1)}$ gates and simultaneously $n^{1+o(1)}$ qubits? Here size is the number of one-, two- or three-qubit gates, $n$ is the bit length of the input, and the circuit may be followed by classical post-processing of comparable cost.

## Known

MIT 6.5610 (Applied Cryptography) Lecture 24, Open Questions (notes by Henry Corrigan-Gibbs and Yael Kalai, May 6, 2024), lists the circuit size and the register size (qubits) as the two measures of a quantum computation, and recalls from the timeline of Ragavan and Vaikuntanathan (arXiv:2310.00899) that Shor's algorithm uses a circuit of size $O(n^2\log n)$ with $O(n\log n)$ qubits, that Regev's algorithm (arXiv:2308.06572) uses size $O(n^{3/2}\log n)$ with $O(n^{3/2})$ qubits, and that Ragavan and Vaikuntanathan reach size $O(n^{3/2}\log n)$ with $O(n\log n)$ qubits. The notes then ask: "Is it possible to construct a quantum factoring circuit of near-linear size using a near-linear number of qubits?" Later work only lowers the constant in the qubit count of Regev-style circuits (Van Kirk and Gidney, arXiv:2610.06733, report $4n+O(\sqrt n)$ qubits, still with $n^{3/2}$-size circuits), so the size exponent $3/2$ is the obstruction. Kahanamoku-Meyer, Ragavan, Vaikuntanathan and Van Kirk (The Jacobi Factoring Circuit, arXiv:2412.12558, STOC 2025) reach $\tilde O(n)$ gates, and Mukhopadhyay (arXiv:2612.06046, December 2026) improves Jacobi-symbol factoring circuits, but these results apply only to special forms such as $P^2Q$ and explicitly not to general RSA integers. Related site entry CS-F-CPLX-0005 asks whether factoring is in classical polynomial time, a different question. Searches of arXiv (titles and abstracts, December 2026) and the web found no general near-linear-size factoring circuit.

## Sources

- [MIT 6.5610 Applied Cryptography, Lecture 24: Open questions (H. Corrigan-Gibbs, Y. Kalai), p. 7](https://65610.csail.mit.edu/2024/lec/l24-open.pdf)
- [Space-Efficient and Noise-Robust Quantum Factoring (Ragavan, Vaikuntanathan)](https://arxiv.org/abs/2310.00899)
- [The Jacobi Factoring Circuit (Kahanamoku-Meyer, Ragavan, Vaikuntanathan, Van Kirk)](https://arxiv.org/abs/2412.12558)
- [Streaming Regev's Quantum Factoring Algorithm (Van Kirk, Gidney)](https://arxiv.org/abs/2610.06733)
- [Improved quantum algorithm for factoring integers with Jacobi symbol (Mukhopadhyay)](https://arxiv.org/abs/2612.06046)
