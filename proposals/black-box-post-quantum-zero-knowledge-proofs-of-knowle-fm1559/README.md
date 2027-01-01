# Black-Box Post-Quantum Zero-Knowledge Proofs of Knowledge from One-Way Functions

## Question

Determine whether general quantum-secure one-way functions imply, via a black-box construction, interactive zero-knowledge proofs of knowledge for all $\mathsf{NP}$ languages secure against quantum polynomial-time adversaries, or establish a black-box oracle separation ruling out such a construction.

## Known

Let $R \subseteq \{0, 1\}^{*} \times \{0, 1\}^{*}$ be an $\mathsf{NP}$ relation with language $L_{R} = \{x \mid \exists w : (x, w) \in R\}$. An interactive proof system $(P, V)$ for $L_{R}$ is a **post-quantum zero-knowledge proof of knowledge (PQ-ZKPoK)** if it satisfies completeness, post-quantum zero-knowledge against every quantum polynomial-time (QPT) verifier $V^{*}$ with quantum auxiliary input, and quantum knowledge soundness: there exists a QPT extractor $E$ with oracle access to any QPT malicious prover $P^{*}$ (having acceptance probability $p(x)$ above a knowledge error $\kappa$) that outputs a valid witness $w$ with $(x, w) \in R$ in expected polynomial time (or with probability polynomially related to $p(x) - \kappa$).

In `arXiv:2611.32239v1`, Grilo, Hanouz, and Marin add a post-quantum zero-knowledge partition check to BB84-based Quantum Oblivious Transfer (QOT) protocols built from statistically binding commitments (one-way functions), cutting required quantum communication by factors of $18$ at $1\%$ qubit error rate and $199$ at $3\%$ qubit error rate and raising the tolerable error rate threshold from approximately $3.5\%$ to $9\%$ (Theorem 4.7), along with a tunable cut-and-choose subset check (Theorem 6.1). In Section 7 (*Future directions*), they identify replacing extractable bit commitments with PQ-ZKPoKs (and undetectable quantum extraction) as a key route to composable QOT from one-way functions with dramatically lower quantum communication, but note that existing PQ-ZKPoK constructions rely on stronger assumptions such as quantum-secure 1-to-1 one-way functions (Unruh 2012), collapsing hash functions, or super-polynomially secure one-way functions (Lombardi-Ma-Spooner 2022).

Primary source open-problem quote: > "First, whether one-way functions imply, in a black-box manner, proofs of knowledge secure against quantum adversaries remains, to the best of our knowledge, an open question."

## Sources

- [Improving Quantum Oblivious Transfer using Zero-Knowledge Proofs (arXiv:2611.32239)](https://arxiv.org/abs/2611.32239)
