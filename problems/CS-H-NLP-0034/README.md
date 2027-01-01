# Separation of Probabilistic Token-Complexity Classes LM-P and LM-NP and Existence of LM-Complete Problems

## Question

Under a fixed uniform family of bounded-width autoregressive transformer LMSs (with finite precision and byte-bounded tokenizers), determine whether $\mathsf{LM\text{-}P} = \mathsf{LM\text{-}NP}$ or whether there exist problems in $\mathsf{LM\text{-}NP}$ requiring super-polynomial (or exponential) output tokens to solve at a fixed constant success rate $p^{*} > 1/2$ while being verifiable in polynomial tokens. In addition, establish whether $\mathsf{LM\text{-}NP}$ possesses an explicit $\mathsf{LM\text{-}Complete}$ problem under token-efficient reductions $\le_{T}$, or prove that no such complete problem exists in the probabilistic token-complexity model.

## Known

In `arXiv:2612.17472v1`, Yang et al. formalize computation by language models through a **language model system** (LMS) $\mathcal{M}$ comprising one or more language models $M$ equipped with byte-bounded tokenizers $\kappa_{M} = (V_{M}, \mathrm{enc}_{M}, \mathrm{dec}_{M})$ and an inference procedure, evaluated against a verifiable acceptance criterion $\Omega$ (Definition 3). For a problem $P$ with parameterized instances $I \in \mathcal{I}_{P}$ of size $n = |I|$ and target success rate $p \in [0, 1]$, the minimal total output token count achieving acceptance rate at least $p$ is $\tau^{\mathrm{out}}(I, \mathcal{M}, p)$, yielding the **token complexity curve** (Definition 4):
$$\mathsf{TokC}^{\mathrm{out}}(I, \mathcal{M}) = \{\tau^{\mathrm{out}}(I, \mathcal{M}, p) : p \in [0, 1]\}.$$
Section 3.2 proves that for any two byte-bounded tokenizers $\kappa_{A}, \kappa_{B}$ whose tokens encode between $1$ and $L_{A}$ (respectively $L_{B}$) bytes, switching tokenizers changes token counts by at most $\max(L_{A}, L_{B})$, so asymptotic token-complexity exponents and complexity classes are tokenizer-invariant.

Fixing a success threshold $p^{*} > 0$, Definitions 7--10 introduce:
- $\mathsf{LM\text{-}P}$: problems $P$ solvable by some LMS $\mathcal{M}$ at success rate $p \ge p^{*}$ using $O(\mathrm{poly}(|I|))$ output tokens.
- $\mathsf{LM\text{-}NP}$: problems $P$ whose candidate solutions can be verified by an LMS using $O(\mathrm{poly}(|I|))$ tokens at success rate $p \ge p^{*}$.
- Token-efficient reductions $A \le_{T} B$: an LMS transforms any instance $I_{A}$ into $I_{B}$ in $O(\mathrm{poly}(|I_{A}|))$ tokens so that solving $I_{B}$ yields a solution to $I_{A}$ with success rate at least $p$.
- $\mathsf{LM\text{-}Complete}$: $P \in \mathsf{LM\text{-}NP}$ such that $A \le_{T} P$ for every $A \in \mathsf{LM\text{-}NP}$.

Primary source open-problem quote: > "Whether LM-P = LM-NP is an open question for LMs as the classical P vs. NP question is for algorithm design."

## Sources

- [Language Models Demand New Computer Science (arXiv:2612.17472)](https://arxiv.org/abs/2612.17472)
