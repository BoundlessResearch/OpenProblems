# Are the equational axioms of probabilistic Kleene algebra with angelic nondeterminism complete for its multiset semantics?

## Question

Expressions are $e::=x\mid a\mid\mathsf{skip}\mid\mathsf{fail}\mid e_1\mathbin{\&}e_2\mid e_1\oplus_r e_2\mid e_1;e_2\mid\mathsf{fix}\,x.\,e$ with $a$ ranging over a finite alphabet $\Sigma$, $r\in[0,1]$, the left operand of every $;$ closed (linear recursion) and every recursion variable guarded by an action (productivity). A closed expression $e$ denotes a probability distribution $[\![e]\!]$ over multisets of strings in $\Sigma^*$, where $\&$ is the independent multiset union of the two outcomes, $\oplus_r$ is the convex combination and $;$ is the Kleisli composition. Let $\vdash$ be derivability from the 17 equations of Table 2 of Ong, Ma and Kozen (the commutative-monoid laws of $\&$ with unit $\mathsf{fail}$, skew commutativity, skew associativity, $\oplus$-elimination and idempotence of $\oplus$, the monoid laws of $;$, absorption by $\mathsf{fail}$, right distributivity of $;$ over $\&$ and $\oplus_r$, right distributivity of $\&$ over $\oplus_r$, atomic left distributivity of $a;$ over $\&$ and $\oplus_r$) and the fixpoint rule $d=e[d/x]\Leftrightarrow d=\mathsf{fix}\,x.\,e$, together with equivalence and congruence. Is the system complete: does $[\![e_1]\!]=[\![e_2]\!]$ imply $\vdash e_1=e_2$ for all closed expressions $e_1,e_2$?

## Known

Ong, Ma and Kozen (Probability and Angelic Nondeterminism with Multiset Semantics, arXiv:2412.06754, extended version of the PLDI 2025 paper) introduce the calculus, prove a Kleene theorem and a coalgebraic theory, prove the equations of Table 2 sound, and write: "We do not know whether the axioms of Table 2 are complete." Their conclusion repeats that "we do not know whether the system is complete". Ong and Kozen (A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism, arXiv:2507.10980v2, October 2026) prove that semantic equivalence is decidable via a connection to polynomial algebra (Gröbner bases), and state in Section 6: "Another major open question is completeness. In [37] a set of sound equational axioms were presented for reasoning about program equivalence, but the completeness question was left open." Decidability does not give completeness of this particular axiom system. arXiv and web searches (December 2026) found no completeness result. Other Kleene algebra variants on the site: CS-D-LANG-0101.

## Sources

- [Probability and Angelic Nondeterminism with Multiset Semantics](https://arxiv.org/abs/2412.06754)
- [A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism](https://arxiv.org/abs/2507.10980)
