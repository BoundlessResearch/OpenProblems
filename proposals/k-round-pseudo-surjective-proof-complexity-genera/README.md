# k-Round Pseudo-Surjective Proof Complexity Generators Against Extended Frege from Demi-Bits

## Question

Let $G : \{0,1\}^n \to \{0,1\}^m$ ($m > n$) be a Boolean circuit of size $s$. In the $k$-round Student-Teacher game for range avoidance ($\mathrm{Avoid}$), a Student given by circuits $(B_1, \dots, B_k)$ queries strings $y_i := B_i(q_1, \dots, q_{i-1}) \in \{0,1\}^m$ over rounds $i = 1, \dots, k$ against an unbounded Teacher returning preimages $q_i \in \{0,1\}^n$ satisfying $G(q_i) = y_i$ whenever $y_i \in \mathrm{Range}(G)$; the Student wins if some $y_i \notin \mathrm{Range}(G)$. Writing $\tau(G)_{B_i(q_1,\dots,q_{i-1})}(q_i)$ for the canonical propositional encoding of $B_i(q_1,\dots,q_{i-1}) \neq G(q_i)$, the generator $G$ is **$k$-round pseudo-surjective** against a propositional proof system $P$ (Krajíček 2004; Definition 2.14 of Ren, Wang, and Zhong) if for every sequence of Student circuits $(B_1, \dots, B_k)$, the formula
$$\bigvee_{i=1}^k \tau(G)_{B_i(q_1,\dots,q_{i-1})}(q_i)$$
requires $P$-proofs of superpolynomial size $n^{\omega(1)}$.

Assuming the existence of demi-bits generators with polynomial stretch secure against $\mathbf{NP}/\mathrm{poly}$ (Rudich 1997; Assumption 2.2 of Ren, Wang, and Zhong), can the demi-bits-to-generator reduction of Ren, Wang, and Zhong (`arXiv:2511.14061v2`) be refined to construct proof complexity generators of circuit size $s$ that are $k$-round pseudo-surjective against specific concrete proof systems such as **Extended Frege** ($\mathrm{EF}$), for some round count $k \gg s$?

*Primary source quote (`arXiv:2511.14061v2`, Section 1.3, p. 6; `LIPIcs.ITCS.2026.111`):*
> "It remains an intriguing open question whether our approach can be refined to construct proof complexity generators of size $s$ that are $k$-round pseudo-surjective against specific systems such as Extended Frege, for some $k \gg s$."

*Next sentence (`arXiv:2511.14061v2`, Section 1.3, p. 6):*
> "Such a result would imply that Extended Frege cannot prove any circuit lower bounds."

## Known

- **Pseudo-surjectivity in the $k < s$ regime (`arXiv:2511.14061v2`, Theorem 1.7 & Theorem 4.3):** Assuming demi-bits generators $G : \{0,1\}^n \to \{0,1\}^{100km}$ secure against $\mathbf{NP}/\mathrm{poly}$, composing $G$ with a strong seeded linear extractor yields, for every non-uniform propositional proof system $P$ and parameters $m > n$ and $k$, a circuit $C_r(x) = \mathrm{Ext}(G(x), r)$ of size $s = \mathrm{poly}(n, k)$ that is $k$-round pseudo-surjective against $P$. Because $s = \mathrm{poly}(n, k) > k$, this lies in the regime $k < s$.
- **Why $k \gg s$ matters (Krajíček 2004, Theorem 4.2):** Krajíček proved that the existence of a generator of circuit size $s$ that is $k$-round pseudo-surjective against $P$ for $k \gg s$ implies the pseudo-surjectivity of the truth-table generator $\mathsf{TT}$ against $P$, which in turn implies that $P$ cannot efficiently prove any superpolynomial Boolean circuit lower bound.
- **Impossibility for arbitrary non-uniform proof systems:** Ren, Wang, and Zhong note that their Theorem 1.7 applies uniformly to *all* non-uniform proof systems $P$, whereas under $\mathsf{E} \not\subseteq \mathrm{SIZE}[2^{o(n)}]$ there exists a non-uniform proof system that hardwires an exponential circuit lower bound as an axiom. Hence $k \gg s$ is provably unattainable at the level of all proof systems simultaneously, making the restriction to concrete systems such as Extended Frege essential.
- **2026 follow-up status:**
  - Jan Krajíček (`arXiv:2604.04830v3`, Oct 2026, Section 4) remarks that Ren et al.'s generator achieves pseudo-surjectivity only when the number of rounds is suitably bounded, falling outside the $|B| = \ell + 1$ regime needed for $\bigvee$-hardness of gadget generators.
  - Xin Li, Hanlin Ren, and Yan Zhong (`arXiv:2609.23228v1`, Sep 2026, Theorem 4.12) remove the circuit-complexity overhead (via random coordinate projections $G|_I$) and the parity-reduction closure restriction for *ordinary* (one-round) proof complexity generators against well-behaved proof systems, without achieving $k$-round pseudo-surjectivity with $k \gg s$ against Extended Frege.
- **Lean 4 formalization note:** Staged prose-only (`mode: prose`). Batch 210's `Module03_SecurityCryptoDP.lean` (`SC1601_OpenProblem`) reduced the problem to an unconstrained `ProofComplexityGenParams` struct with `genSize < roundsK`, trivially satisfied by `genSize := 1` and `roundsK := ceil(targetStretch) + 1` for every rational `targetStretch > 1`. Faithfully formalizing the conditional refinement over non-uniform demi-bits generators against $\mathbf{NP}/\mathrm{poly}$, Boolean circuits, $k$-round Student-Teacher circuit tuples, canonical Tseitin encodings $\tau(G)_{B_i}(q_i)$, and Extended Frege proof systems is left unformalized here.

In the primary source ([arXiv:2511.14061](https://arxiv.org/abs/2511.14061)), the authors state verbatim: "This resolves an open problem raised by Chen and Li (STOC '24)."

## Sources

- Hanlin Ren, Yichuan Wang, and Yan Zhong, *Hardness of Range Avoidance and Proof Complexity Generators from Demi-Bits*, 17th Innovations in Theoretical Computer Science Conference (ITCS 2026), LIPIcs Vol. 362, Article 111 / `arXiv:2511.14061v2` [cs.CC] (submitted 18 Nov 2025; revised 13 Mar 2026): https://arxiv.org/abs/2511.14061 and https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.pdf
- Xin Li, Hanlin Ren, and Yan Zhong, *Many Proof Complexity Generators Inside One Demi-Bits Generator*, `arXiv:2609.23228v1` [cs.CC] (19 Sep 2026): https://arxiv.org/abs/2609.23228
- Jan Krajíček, *Failure of the strong feasible disjunction property*, `arXiv:2604.04830v3` [cs.CC] (submitted 6 Apr 2026; revised 11 Oct 2026): https://arxiv.org/abs/2604.04830
- Jan Krajíček, *Dual weak pigeonhole principle, pseudo-surjective functions, and provability of circuit lower bounds*, Journal of Symbolic Logic 69(1):265–286 (2004).
