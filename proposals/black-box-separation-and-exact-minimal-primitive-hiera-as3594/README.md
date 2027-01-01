# Black-Box Separation and Exact Minimal-Primitive Hierarchy Between EFI Pairs, One-Way State Generators, and General Quantum Cryptography

## Question

In classical cryptography, one-way functions (OWFs) are minimal for virtually all computational primitives, whereas in the quantum setting OWFs appear non-minimal. Brakerski, Canetti, and Qian (arXiv:2209.04101v2) prove that EFI pairs -- efficiently samplable, statistically far, yet computationally indistinguishable pairs of mixed quantum states -- are necessary for commitment schemes, oblivious transfer, general secure multiparty computation, and quantum computational zero-knowledge ($\mathsf{QCZK}$) proofs for non-trivial languages, and sufficient for $\mathsf{QCZK}$ proofs for all of $\mathsf{QIP}$. Determine whether EFI pairs constitute a universal minimal primitive for all non-trivial computational quantum cryptography (or characterize the exact equivalence classes strictly below OWFs) by resolving: (1) whether EFI pairs are strictly implied by -- or black-box separated from -- pseudorandom state generators (PRSGs), one-way state generators (OWSGs), and quantum digital signatures / quantum money without classical communication assumptions; and (2) whether there exists an oracle relative to which a non-trivial interactive quantum-cryptographic primitive exists while EFI pairs do not.

## Known

Establishing the exact minimal computational hardness assumptions for quantum security protocols is foundational to post-quantum and quantum-native cryptography. Brakerski, Canetti, and Qian (arXiv:2209.04101v2, Nov 2022) elevate EFI pairs as the central candidate analogue of classical one-way functions, leaving the full equivalence and oracle-separation hierarchy across all quantum cryptographic primitives open.

## Sources

- [On the computational hardness needed for quantum cryptography (arXiv:2209.04101)](https://arxiv.org/abs/2209.04101)
