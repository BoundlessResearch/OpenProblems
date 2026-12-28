# Is sampling from a constant-temperature Gibbs state BQP-complete?

## Question

Let $C$ be a polynomial-size quantum circuit on $n$ qubits computing a distribution $p_C$ on its output register. Does there exist, for every such family $\{C_n\}$, a local Hamiltonian $H$ (depending on $C_n$, not necessarily geometrically local) on $\mathrm{poly}(n)$ qudits together with a constant inverse temperature $\beta>0$ independent of $n$ (and without adaptivity), such that sampling in the computational basis from the Gibbs state $\rho_\beta\propto e^{-\beta H}$ reproduces $p_C$ up to small total-variation error? Equivalently, is the task of sampling (approximately) from the Gibbs state of a local Hamiltonian at some fixed constant temperature BQP-complete, so that it is as hard as simulating an arbitrary poly-depth quantum computation?

## Known

Bergamaschi, Chen and Liu ("Quantum computational advantage with constant-temperature Gibbs sampling", arXiv:2404.14639v1) construct a family of local Hamiltonians whose constant-temperature Gibbs states encode the output of shallow IQP-type circuits and prove that classically sampling from them (to constant total-variation error) is hard under standard conjectures, giving quantum advantage at a fixed temperature. Their hardness, however, is established only for this restricted shallow-circuit construction, not for all of BQP. In the Section 1.3 Discussion they pose as Question 1 whether the full power of BQP can be recovered at constant temperature, stating: "Whether similar ideas could work at constant temperatures remains an open problem." Partial and related 2025-26 work does not settle it: Rajakumar and Watson (arXiv:2408.01516; published as Quantum 10, 1981, 2026) extend classical hardness of constant-temperature Gibbs sampling to $O(1)$-local Hamiltonians on a 3D lattice without establishing BQP-completeness. Note that Question 1 of arXiv:2404.14639v2 (FOCS 2024) specifically asks for BQP-completeness without adaptivity (since Theorem 1.4 already establishes universality under adaptive single-qubit measurements). Related but distinct site entries in quantum computing include CS-F-QC-0067 (Wigner negativity), CS-F-QC-0086 (bond dimension) and CS-F-QC-0097 (separability transition); none concerns the computational power of constant-temperature Gibbs sampling. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Quantum computational advantage with constant-temperature Gibbs sampling](https://arxiv.org/abs/2404.14639)
- [Gibbs Sampling gives Quantum Advantage at Constant Temperatures with O(1)-Local Hamiltonians](https://arxiv.org/abs/2408.01516)
