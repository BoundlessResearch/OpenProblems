# Is sampling from a constant-temperature Gibbs state BQP-complete?

## Question

Let $C$ be a polynomial-size quantum circuit on $n$ qubits computing a distribution $p_C$ on its output register. Does there exist, for every such family $\{C_n\}$, a geometrically local Hamiltonian $H$ on $\mathrm{poly}(n)$ qudits together with a constant inverse temperature $\beta>0$, both independent of $n$, such that sampling in the computational basis from the Gibbs state $\rho_\beta\propto e^{-\beta H}$ reproduces $p_C$ up to small total-variation error? Equivalently, is the task of sampling (approximately) from the Gibbs state of a local Hamiltonian at some fixed constant temperature BQP-complete, so that it is as hard as simulating an arbitrary poly-depth quantum computation?

## Known

Bergamaschi, Chen and Liu ("Quantum computational advantage with constant-temperature Gibbs sampling", arXiv:2404.14639v1) construct a family of local Hamiltonians whose constant-temperature Gibbs states encode the output of shallow IQP-type circuits and prove that classically sampling from them (to constant total-variation error) is hard under standard conjectures, giving quantum advantage at a fixed temperature. Their hardness, however, is established only for this restricted shallow-circuit construction, not for all of BQP. In the Section 1.3 Discussion they pose as Question 1 whether the full power of BQP can be recovered at constant temperature, stating: "Whether similar ideas could work at constant temperatures remains an open problem." Partial and related 2025-26 work does not settle it: Rajakumar and Watson (arXiv:2408.01516) extend classical hardness of constant-temperature Gibbs sampling to $O(1)$-local Hamiltonians on a 3D lattice but do not establish BQP-completeness, and a Quantum 2026 paper (quantum-journal.org/papers/q-2026-01-22-1981) likewise does not close the question. Related but distinct site entries in quantum computing include CS-F-QC-0067 (Wigner negativity), CS-F-QC-0086 (bond dimension) and CS-F-QC-0097 (separability transition); none concerns the computational power of constant-temperature Gibbs sampling. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Quantum computational advantage with constant-temperature Gibbs sampling](https://arxiv.org/abs/2404.14639)
- [Gibbs Sampling gives Quantum Advantage at Constant Temperatures with O(1)-Local Hamiltonians](https://arxiv.org/abs/2408.01516)
