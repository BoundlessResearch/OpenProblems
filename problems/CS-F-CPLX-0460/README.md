# Polynomial-Time Many-One Reductions from Exponential Time E to Non-Uniform Polynomial-Size DNF Languages

## Question

Determine whether every language $L \in \mathsf{E}$ is polynomial-time many-one reducible ($L \le_{m} L'$) to some language $L'$ computable by a non-uniform family of polynomial-size DNF formulas, or prove that there exists a language $L \in \mathsf{E}$ such that $L \not\le_{m} L'$ for every language $L'$ computable by non-uniform polynomial-size DNFs.

## Known

Let $\mathsf{E} = \mathsf{DTIME}[2^{O(n)}]$ denote linear-exponential time, and let $\le_{m}$ denote uniform polynomial-time many-one (Karp) reducibility: $L \le_{m} L'$ if there exists a deterministic polynomial-time computable function $f : \{0, 1\}^{*} \to \{0, 1\}^{*}$ such that $x \in L \iff f(x) \in L'$ for all $x \in \{0, 1\}^{*}$. A language $L' \subseteq \{0, 1\}^{*}$ is computable by a non-uniform family of polynomial-size disjunctive normal form (DNF) formulas if there exists a polynomial $p(n)$ such that for every input length $n \ge 1$, the slice $L' \cap \{0, 1\}^{n}$ is computed by a DNF formula of size at most $p(n)$.

In `arXiv:2609.23228v1`, Li, Ren, and Zhong prove via Pajor's lemma and zero-error disperser families that every demi-bits generator contains exponentially many proof complexity generators with zero circuit complexity overhead (Theorem 1.8). As a key application (Section 1.1 and Section 5), they study the explicit construction problem of generating a truth table on a given domain $x_{1}, \dots, x_{L} \in \{0, 1\}^{n}$ that disagrees with every polynomial-size DNF (introduced by Arvind and Srinivasan, ICS 2010). By Arvind-Srinivasan (ICS 2010, Theorem 5), a deterministic polynomial-time algorithm for constructing such hard domain-restricted truth tables against polynomial-size DNFs would yield a language $L \in \mathsf{E}$ that cannot be polynomial-time many-one reduced to any non-uniform polynomial-size DNF language. Conversely, Li, Ren, and Zhong show (Theorem 1.10 and Corollary 1.11) that under the Random $k$-SAT Hypothesis against $\mathsf{AM}$ algorithms, no errorless $\mathsf{SearchNP}$ heuristic can construct such hard DNF truth tables on polynomial-size domains, leaving the fundamental uniform-reduction closure question for $\mathsf{E}$ versus non-uniform polynomial-size DNFs wide open.

Primary source open-problem quote: > "Is it possible that for every language $L \in \mathsf{E}$, there is a language $L'$ computable by a (non-uniform family of) polynomial-size DNF, such that $L \le_{m} L'$?"

## Sources

- [Many Proof Complexity Generators Inside One Demi-Bits Generator (arXiv:2609.23228)](https://arxiv.org/abs/2609.23228)
