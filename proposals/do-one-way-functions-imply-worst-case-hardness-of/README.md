# Do one-way functions imply worst-case hardness of PPAD (End-of-the-Line)?

## Question

An End-of-the-Line instance on vertices $\{0,1\}^m$ is given by two Boolean circuits computing a successor $S$ and predecessor $P:\{0,1\}^m\to\{0,1\}^m$, with the promise that $0^m$ is a source ($P(0^m)=0^m\ne S(0^m)$). A solution is a vertex $v\ne 0^m$ that is an unbalanced endpoint, i.e. $S(P(v))\ne v$ or $P(S(v))\ne v$; such a $v$ always exists, so End-of-the-Line is a total search problem (it is PPAD-complete). $\mathrm{PPAD}\subseteq\mathrm{FP}$ means a single polynomial-time algorithm, given the circuit description of every instance, outputs a solution. Question: does the existence of one-way functions imply that $\mathrm{PPAD}\not\subseteq\mathrm{FP}$ (worst-case hardness of End-of-the-Line)?

## Known

Fleming, Göös, Guan, Korten et al. (TFNP in the Random Oracle Model, arXiv:2611.05308v1) prove average-case hardness of PPAD in the random oracle model and, combined with known PLS hardness, of $\mathrm{EOPL}=\mathrm{PPAD}\cap\mathrm{PLS}$. They state the motivating open problem: "It is not known whether weaker assumptions such as one-way functions imply hardness of any of the standard TFNP subclasses, even in the worst case." PPAD hardness is known from structured assumptions (indistinguishability obfuscation; LWE), but basing it on one-way functions alone is open. Existence of one-way functions implies $\mathrm{P}\ne \mathrm{NP}$, yet $\mathrm{P}\ne\mathrm{NP}$ is not known to imply $\mathrm{PPAD}\not\subseteq\mathrm{FP}$; in fact TFNP hardness cannot be based on worst-case NP-hardness unless $\mathrm{NP}=\mathrm{coNP}$. Hubáček, Kamath, Král and Slívová give a black-box barrier: there is no construction of a worst-case (hence average-case) hard TFNP problem from one-way functions via a certain simple black-box security reduction. No 2025-2026 resolution was found in arXiv or web searches in December 2026. Related question: whether $\mathrm{UEOPL}=\mathrm{EOPL}$.

## Sources

- [TFNP in the Random Oracle Model](https://arxiv.org/abs/2611.05308)
