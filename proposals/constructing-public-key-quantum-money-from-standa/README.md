# Constructing Public-Key Quantum Money From Standard Cryptographic Assumptions

## Question

A **public-key quantum money (PKQM)** scheme consists of three quantum polynomial-time (QPT) algorithms $(\mathsf{KeyGen}, \mathsf{Mint}, \mathsf{Verify})$:

- $\mathsf{KeyGen}(1^\lambda) \to (\mathsf{sk}, \mathsf{pk})$ outputs a secret minting key $\mathsf{sk}$ and a classical public verification key $\mathsf{pk}$.
- $\mathsf{Mint}(\mathsf{sk}) \to (s, \rho_s)$ outputs a classical serial number $s$ and a quantum banknote state $\rho_s$.
- $\mathsf{Verify}(\mathsf{pk}, s, \rho) \to \{0, 1\}$ publicly verifies a candidate banknote $\rho$ against $(\mathsf{pk}, s)$ with completeness $1 - \mathrm{negl}(\lambda)$ (preserving valid banknotes up to negligible disturbance).

Security (unforgeability) requires that for every QPT adversary $\mathcal{A}$, given $\mathsf{pk}$ and $q = \mathrm{poly}(\lambda)$ honestly minted banknotes, the probability that $\mathcal{A}$ outputs $q + 1$ registers (possibly entangled) together with serial numbers that all simultaneously pass $\mathsf{Verify}(\mathsf{pk}, \cdot, \cdot)$ is $\mathrm{negl}(\lambda)$ (in the mini-scheme abstraction of Aaronson and Christiano, even turning $1$ banknote into $2$ valid banknotes for the same serial number must have negligible probability).

**Open Problem:** Construct a plain-model public-key quantum money scheme (or prove its impossibility via a black-box separation) whose unforgeability reduces to a **standard cryptographic assumption**—such as Learning With Errors (LWE), Short Integer Solution (SIS), or standard post-quantum group-action/isogeny hardness assumptions—without relying on indistinguishability obfuscation ($\mathrm{iO}$), ad-hoc algebraic/topological conjectures, or idealized oracle/generic models.

## Known

- **Private-key vs. public-key gap (Wiesner, 1983; Aaronson, 2009; Aaronson and Christiano, STOC 2012):** Private-key quantum money is unconditionally secure (Wiesner) or constructible from one-way functions with classical verification queries, whereas public-key quantum money allows anyone holding $\mathsf{pk}$ to verify banknotes locally without contacting the bank. Aaronson and Christiano (STOC 2012) built PKQM relative to a classical hidden-subspace oracle, but instantiating the oracle securely in the plain model from standard assumptions has resisted resolution for over a decade.
- **Relaxed verification models (Roberts and Zhandry, 2021):** Roberts and Zhandry (`arXiv:2110.09733`, Oct 2021) note in their abstract that *"The construction of public key quantum money based on standard cryptographic assumptions is a longstanding open question,"* and introduce *franchised quantum money*—where each verifier receives a unique secret verification key—constructing it from one-way functions alone.
- **Constructions from heavy or non-standard assumptions:** Plain-model PKQM (and stronger primitives such as quantum lightning and one-shot signatures) has been constructed from sub-exponentially secure **indistinguishability obfuscation ($\mathrm{iO}$) plus LWE** (Zhandry, EUROCRYPT 2019; Shmueli and Zhandry, 2025; Hhan and Vyas, 2025), and from ad-hoc mathematical assumptions such as knot invariants (Farhi et al., 2012) or quaternion algebras (Kane, 2018), several of which lack standard reductions or have faced cryptanalytic attacks.
- **Generic-model progress (Zhandry, 2024; Doliskani, 2025/2026):** Zhandry (2024) proposed a PKQM scheme from abelian group actions, and Doliskani (IACR ePrint 2025/092; *IEEE Trans. Inf. Theory*, Aug 2026) proved that breaking Zhandry's scheme is equivalent to the group-action discrete logarithm problem in the **generic group action model**. However, a plain-model reduction from LWE or another standard assumption remains open as of late 2026 (listed as Open Problem A29 in *Open Quantum Problems*).
- **Lean 4 formalization note:** Staged prose-only; the supplied `Module03_SecurityCryptoDP.lean` (`PublicKeyQuantumMoney`, `SC1640_OpenProblem`) encodes only unconstrained rational and natural fields (`banknoteQubits`, `verifyKeyBits`, `honestAcceptProb`, `counterfeitProb`) with an existential `∃ m, minAcc ≤ m.honestAcceptProb ∧ m.counterfeitProb ≤ maxForge`, which is trivially satisfiable without modeling quantum registers, QPT adversaries, or cryptographic assumptions.

## Sources

- Bhaskar Roberts and Mark Zhandry, *Franchised Quantum Money*, [`arXiv:2110.09733v1`](https://arxiv.org/abs/2110.09733) [cs.CR], October 2021 (Abstract, p. 1).
- Scott Aaronson and Paul Christiano, *Quantum Money from Hidden Subspaces*, STOC 2012, [`arXiv:1203.4740`](https://arxiv.org/abs/1203.4740).
- Mark Zhandry, *Quantum Lightning Never Strikes the Same State Twice*, EUROCRYPT 2019, [`arXiv:1711.02276`](https://arxiv.org/abs/1711.02276).
- Jake Doliskani, *Public-Key Quantum Money From Standard Assumptions (In The Generic Model)*, [`ePrint 2025/092`](https://eprint.iacr.org/2025/092) (2025) / *IEEE Transactions on Information Theory* (August 2026).
