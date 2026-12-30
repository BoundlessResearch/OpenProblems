# Decidability of Regular Intersection with the Shuffle of a Word and Its Reverse

## Question

Is it decidable, given a regular language $R \subseteq \Sigma^*$ (say by a deterministic finite automaton), whether $R$ contains an element of $w \sqcup\!\!\sqcup w^r$ for some word $w \in \Sigma^*$?

Here $u \sqcup\!\!\sqcup v$ denotes the shuffle (set of all interleavings) of $u$ and $v$, and $w^r$ denotes the reversal of $w$. Formally, decide whether there exist $w \in \Sigma^*$ and $z \in (w \sqcup\!\!\sqcup w^r)$ such that $z \in R$.

## Known

- Halava, Harju, Nowotka, and Sahla (*Decision Problems on Copying and Shuffling*, *Fundamenta Informaticae* 191(3-4) (2024), 269–288; `arXiv:2302.06248v1`, Section 3) prove that the marked variant—deciding whether $R \cap (w \sqcup\!\!\sqcup \overline{w}) \neq \emptyset$ over an alphabet $\Sigma \cup \overline{\Sigma}$—is undecidable by a reduction from the Post Correspondence Problem (Theorem 3.10), and show undecidability for deterministic linear context-free languages as well.
- In contrast, they leave both the plain self-shuffle ($w \sqcup\!\!\sqcup w$, Problem 2) and the shuffle with reverse ($w \sqcup\!\!\sqcup w^r$, Problem 3) open for regular languages: *"The self-shuffle and the shuffle with reverse are left as open problems. Problem 3. Is it decidable for regular languages $R$ if $R$ contains an element of $w \sqcup\!\!\sqcup w^r$ for some $w$?"*
- While membership in $w \sqcup\!\!\sqcup \overline{w}$ tracks the two interleaved copies separately, unmarked interleaving with $w^r$ loses copy-origin markers, preventing a direct reduction from Theorem 3.10. No resolution of Problem 3 appeared in 2024–2026 literature.

## Sources

- **Primary source:** Vesa Halava, Tero Harju, Dirk Nowotka, and Esa Sahla, *Decision Problems on Copying and Shuffling*, *Fundamenta Informaticae* 191(3-4) (2024), 269–288, Section 3, Problem 3 ([arXiv:2302.06248](https://arxiv.org/abs/2302.06248)).
