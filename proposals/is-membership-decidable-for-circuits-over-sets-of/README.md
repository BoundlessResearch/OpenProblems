# Is membership decidable for circuits over sets of natural numbers with union, intersection, complement, addition and multiplication?

## Question

A circuit over sets of natural numbers is a finite directed acyclic graph whose input gates are labelled by singletons $\{k\}$ ($k\in\mathbb N$) and whose inner gates compute union, intersection, complement (relative to $\mathbb N$), elementwise sum $A+B=\{a+b: a\in A, b\in B\}$ or elementwise product $A\times B=\{ab: a\in A, b\in B\}$ of their inputs; one gate is the output, and the circuit computes the set $I(C)$ at the output. The membership problem $\mathrm{MC}(\cup,\cap,\overline{\phantom{x}},+,\times)$ asks, given $C$ and $b\in\mathbb N$, whether $b\in I(C)$. Is this problem decidable?

## Known

McKenzie and Wagner (The complexity of membership problems for circuits over sets of natural numbers, STACS 2003; Computational Complexity 16, 2007) determined the complexity of $\mathrm{MC}(\mathcal O)$ for most operation sets; for instance $\mathrm{MC}(\cup,\cap,+,\times)$ is NEXP-complete, so the full problem is NEXP-hard. Sacher (Arithmetic Circuits with Division, arXiv:2506.12246, 2025) writes that "some question–including the decidability of the general problem–remained open" and refers to "The open problem $\mathrm{MC}(\cup,\cap,\overline{\phantom{x}},+,\times)$"; he recalls Glaßer's observation that a fixed circuit outputs a set containing $0$ if and only if Goldbach's conjecture holds, so a decision procedure would settle such number-theoretic statements. An undecidability proof would answer the question negatively. arXiv and web searches (December 2026) found no resolution.

## Sources

- [Arithmetic Circuits with Division](https://arxiv.org/abs/2506.12246)
