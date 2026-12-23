# Is the Wadge hierarchy of deterministic context-free $\omega$-languages decidable?

## Question

Given a deterministic Muller pushdown automaton $A$ over a finite alphabet, can one compute the Wadge degree of $L(A)\subseteq\Sigma^\omega$ in Duparc's hierarchy? Equivalently (see Known), is Wadge reducibility $L(A)\le_W L(B)$ (existence of a continuous $f:\Sigma^\omega\to\Sigma^\omega$ with $w\in L(A)\iff f(w)\in L(B)$) decidable for deterministic Muller pushdown automata $A,B$?

## Known

Wagner described the Wadge hierarchy of $\omega$-regular languages (length $\omega^\omega$) and gave an algorithm computing the degree of a given regular $\omega$-language. Duparc (2001, 2003) determined the Wadge hierarchy of deterministic context-free $\omega$-languages, of length $\omega^{\omega^2}$. Finkel and Skrzypczak (On the expressive power of non-deterministic and unambiguous Petri nets over infinite words, arXiv:2107.04025v2, Fundamenta Informaticae 2021) write in the introduction: \"We do not know yet whether this hierarchy is decidable or not.\" They note that the hierarchy induced by deterministic partially blind 1-counter automata has an effective description, and that other partial decidability results are known. Computing degrees and deciding $\le_W$ are equivalent given Duparc's normal forms: computable degrees can be compared, and conversely, if $\le_W$ is decidable, one can enumerate Duparc's effectively given representatives and stop at the first one Wadge-equivalent to $L(A)$. Searches of arXiv (Wadge hierarchy with pushdown; Wadge and context-free in the title; Wadge with decidability) and a web search in December 2026 found only Finkel's 2008 survey with partial results. Related site entries: CS-D-VER-0041 ($\omega$-equivalence of DPDAs) and CS-D-VER-0049 ($\omega$-regularity of DPDA languages), which are different questions.

## Sources

- [On the expressive power of non-deterministic and unambiguous Petri nets over infinite words](https://arxiv.org/abs/2107.04025)
