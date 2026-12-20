# Is it decidable whether a regular language contains an element of the self-shuffle $w\sqcup\!\!\sqcup w$ of some word $w$?

## Question

For words $u,v$ let $u\sqcup\!\!\sqcup v$ be the set of interleavings of $u$ and $v$. Is there an algorithm that, given a regular language $R$ (say by a DFA), decides whether $R\cap(w\sqcup\!\!\sqcup w)\neq\emptyset$ for some word $w$?

## Known

Halava, Harju, Nowotka and Sahla ('Decision Problems on Copying and Shuffling', Fundamenta Informaticae 191 (2024), arXiv:2302.06248, Section 3): "The self-shuffle and the shuffle with reverse are left as open problems. Problem 2. Is it decidable for regular languages R if R contains an element of w ⧢ w for some w?" (Problem 3 is the analogue for $w\sqcup\!\!\sqcup w^r$.) Their Theorem 3.10 (also following from Engelfriet and Rozenberg 1980) shows undecidability when the second copy is written over a marked alphabet, and Section 4 shows that the self-shuffle question is undecidable already for (deterministic) linear context-free languages. Related: state complexity of shuffle (CS-D-LANG-0128). arXiv and web searches in December 2026 found no resolution (recent shuffle-square papers study combinatorics of shuffle squares, not regular intersection).

## Sources

- [Decision Problems on Copying and Shuffling](https://arxiv.org/abs/2302.06248)
