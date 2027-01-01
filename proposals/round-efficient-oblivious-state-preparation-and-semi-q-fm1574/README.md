# Round-Efficient Oblivious State Preparation and Semi-Quantum Money from Trapdoor One-Way Permutations

## Question

Let $(\mathrm{Gen}, f_{\mathrm{pk}}, f_{\mathrm{td}}^{-1})$ be a post-quantum full-domain TDOWP family on $\{0,1\}^{n(\lambda)}$ with security parameter $\lambda$.
1. **Sublinear-Round OSP and Semi-Quantum Money from TDOWPs**: Determine the minimum classical round complexity $R(\lambda)$ required to realize basis-hiding Oblivious State Preparation (Definition 3.6) and memoryless private semi-quantum money (Definition 3.7) from TDOWPs. Specifically, construct an OSP or private semi-quantum money protocol from TDOWPs using $o(n(\lambda))$ rounds per prepared qubit (for example, $O(\mathrm{polylog}\,\lambda)$ or $\omega(1)$ superconstant rounds, or non-black-box constant rounds bypassing the Tomer-Zhandry fully black-box barrier), or prove a matching round-complexity lower bound for black-box quantum constructions from TDOWPs.
2. **Weakening TDOWPs to General Trapdoor One-Way Functions**: Determine whether coherent interactive-hashing state preparation, OSP, and private semi-quantum money can be constructed from general post-quantum trapdoor one-way functions (without the full-domain permutation structure required for exact $2^{n-i}$ preimage counts in Construction 4.2).

## Known

Semi-quantum money (Radian and Sattath) enables an entirely classical bank to mint and verify quantum banknotes using only classical communication. Prior constructions relied on Learning With Errors (LWE) via noisy trapdoor claw-free functions (NTCFs) or quantum fully homomorphic encryption (QFHE). Because fully black-box quantum constructions of NTCFs from trapdoor one-way permutations (TDOWPs) are ruled out by Tomer-Zhandry and Shmueli-Zhandry, `arXiv:2612.36304v1` establishes an LWE-free route directly from post-quantum full-domain TDOWPs $f_{\mathrm{pk}}: \{0,1\}^{n} \to \{0,1\}^{n}$ ($\lambda \le n(\lambda) \le \mathrm{poly}(\lambda)$).

By executing the Naor-Ostrovsky-Venkatesan-Yung (NOVY) interactive hashing protocol coherently and leveraging the post-quantum NOVY security theorem (Lemma 4.1), Barhoush constructs:
- perfectly correct, search-secure two-term Remote State Preparation (RSP, Construction 4.2, Theorem 4.3) and Oblivious State Preparation (OSP, Construction 5.1, Theorem 5.2) from TDOWPs;
- memoryless private semi-quantum money from TDOWPs alone (Construction 6.1, Theorem 7.1), secure against polynomially many sequential minting and adaptive verification sessions;
- blind delegation of quantum computation, linear-robustness qubit measurement certification at $\omega = \cos^{2}(\pi/8)$, and polynomial-round classical-verifier QMA arguments from TDOWPs secure with quantum advice (Corollaries 8.2--8.4); and
- publicly verifiable semi-quantum money with classical certificates of destruction from subexponential TDOWPs and quantum-secure iO (Construction 9.2, Theorems 9.4--9.5; Corollary 1.3 from subexponential OWFs and iO).

A fundamental efficiency bottleneck remains: each NOVY-based RSP/OSP invocation requires $n - 1 = \Omega(\lambda)$ sequential challenge-response rounds of classical communication (one linearly independent row $h_{i} = 0^{i-1}1r_{i} \in \{0,1\}^{n}$ per round), so minting a single private banknote of $kL = \Theta(\lambda \log^{2}\lambda)$ qubits requires $\Theta(kLn)$ sequential communication rounds while the quantum holder must coherently preserve all previously prepared qubits. Meanwhile, constant-round OSP from TDOWPs faces the fully black-box quantum separation barrier of Tomer-Zhandry for constant-round proofs of quantumness from iO and OWFs.

Primary source open-problem quote: > "Obtaining these applications with fewer rounds, from TDOWPs, remains an interesting open problem."

## Sources

- [Semi-Quantum Money from Trapdoor One-Way Permutations (arXiv:2612.36304)](https://arxiv.org/abs/2612.36304)
