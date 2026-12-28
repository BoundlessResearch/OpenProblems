# Polynomial-Time Information-Theoretic One-Time Memories Against Geometrically Local QNC0 Adversaries

## Question

Can one construct a polynomial-time, information-theoretically (statistically, simulation-secure) one-time memory—and hence a polynomial-time information-theoretic one-time program—against adversaries constrained to non-adaptive, constant-depth, $D$-dimensional geometrically local quantum circuits ($\text{QNC}_0$, with unbounded classical computation, unbounded ancilla qubits, and unbounded qubit coherence time)?

## Known

- Stambler (`arXiv:2503.22016v2`, QCrypt 2025) constructed information-theoretically simulation-secure one-time memories from random linear codes and quantum random access codes (QRACs) when the adversary is restricted to non-adaptive, constant-depth, $D$-dimensional geometrically local quantum circuits.
- That construction relies on decoding random linear codes and therefore does not run in polynomial time. In the Abstract and Section 8 (`Discussion and Outlook`), Stambler poses this explicitly as an open question: *"We leave open the question of whether one can construct a polynomial time information theoretically secure one-time memory from geometrically local quantum circuits."* (and in Section 8: *"Can we use polynomial-time algorithms to achieve the same result? Specifically, can we use poly-time decodable codes to achieve the same result using a similar proof technique?"*).
- Searches of arXiv and cryptography literature through 2026 found no assumption-free polynomial-time construction resolving this geometrically local $\text{QNC}_0$ question (recent 2026 OTM results such as `arXiv:2609.32603` operate in the classically accessible random-oracle model, CAROM).

## Sources

- Lev Stambler (2025), *Information Theoretic One-Time Programs from Geometrically Local $\text{QNC}_0$ Adversaries* ([arXiv:2503.22016v2](https://arxiv.org/abs/2503.22016)), Abstract and Section 8 (Discussion and Outlook).
