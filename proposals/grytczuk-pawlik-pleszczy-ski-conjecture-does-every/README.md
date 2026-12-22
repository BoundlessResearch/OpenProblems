# Grytczuk–Pawlik–Pleszczyński conjecture: does every $k$-ary tangram have a $(k{+}1)$-factor cut reordering to a shuffle square?

## Question

Over a $k$-letter alphabet ($k \ge 2$), a *tangram* is a word in which every letter occurs an even number of times, and a *shuffle square* is a word that can be partitioned into two equal complementary subsequences. The *cutting number* of a tangram $W$ is the minimum integer $c$ such that $W$ can be factored into $c + 1$ (possibly empty) factors whose concatenation in some permutation is a shuffle square. Grytczuk, Pawlik, and Pleszczyński conjecture that for every $k \ge 2$ and every $k$-ary tangram $W$, there exists a factorization of $W$ into $k + 1$ factors such that some permutation of these factors concatenates to a shuffle square (i.e., the cutting number of every $k$-ary tangram is at most $k$).

## Known

The conjecture was presented at the WORDS 2025 Open Problem Session (Nancy, July 2025, p. 39, *"Reconstructing Shuffle Squares from Cuts"*), extending the binary ($k = 2$) cutting-number conjecture of Grytczuk, Pawlik, and Ruciński ("Shuffle squares and ordered nest-free graphs", WORDS 2025 LNCS; arXiv:2503.22043v2, November 2025, §6.3, conjecturing that 2 cuts suffice for every binary tangram). Note that the WORDS 2025 open-problem booklet PDF is not externally indexed for verbatim extraction, so the statement is corroborated via the accessible published papers of Grytczuk–Pawlik–Pleszczyński and Grytczuk–Pawlik–Ruciński.

Relevant 2023–2026 cutting-number progress:
- **Lower bounds on cutting numbers**: Grytczuk, Pawlik, and Pleszczyński (*Symmetry* 15(11):1982, 2023, doi:10.3390/sym15111982, Proposition 3) show that the ternary word `011120002221` requires 3 cuts, and in arXiv:2308.13882v2 (2024) they disprove that 1 cut suffices for binary tangrams at length 24.
- **2025–2026 binary cutting-number work**: Grytczuk, Pawlik, and Ruciński (arXiv:2503.22043v2, §6.3) conjecture that 2 cuts always suffice for $k = 2$. In December 2026, Jandhyala ("Shuffle anti-squares of every even length from 24", `hexagon:2612.02602v1`, 16 December 2026) proves that binary shuffle anti-squares exist in every even length $\ge 24$ (so $\ge 2$ cuts are necessary infinitely often) and verifies computationally that 2 cuts suffice up to length 34.
- **Distinct tangram-avoidance and density results**: Dębski, Grytczuk, Pawlik, Przybyło, and Śleszyńska-Nowak (*Ann. Comb.* 2024, arXiv:2407.03819, $t(k) = \Theta(\log_2 k)$); Ochem and Pierron ("4-tangrams are 4-avoidable", *DMTCS* 27(3), 2025, arXiv:2502.20774, $t(3) = t(4) = 4$); and He and Post ("Asymptotically half of binary words are shuffle squares", arXiv:2512.12077, December 2025).

Nearest site entries are distinct questions: `CS-H-NLP-0015` (whether a regular language contains a self-shuffle, arXiv:2302.06248), `CS-H-NLP-0025` (Fici–Saarela abelian squares), and `CS-E-IR-0028` (abelian-square counting). The cutting-number conjecture remains open as of December 2026.

## Sources

- [WORDS 2025 Open Problem Session (Reconstructing Shuffle Squares from Cuts, p. 39)](https://words2025.loria.fr/files/2025/07/webpage-open-problems.pdf)
- [Grytczuk, Pawlik & Pleszczyński, Symmetry 15(11):1982 (2023)](https://doi.org/10.3390/sym15111982)
- [Grytczuk, Pawlik & Pleszczyński (arXiv:2308.13882)](https://arxiv.org/abs/2308.13882)
- [Grytczuk, Pawlik & Ruciński, Shuffle squares and ordered nest-free graphs (arXiv:2503.22043)](https://arxiv.org/abs/2503.22043)
- [Jandhyala, Shuffle anti-squares of every even length from 24 (hexagon:2612.02602v1)](https://hexagonmath.org/2612.02602v1)
- [Dębski et al., Ann. Comb. 2024 (arXiv:2407.03819)](https://arxiv.org/abs/2407.03819)
- [Ochem & Pierron, 4-tangrams are 4-avoidable (arXiv:2502.20774)](https://arxiv.org/abs/2502.20774)
- [He & Post, Asymptotically half of binary words are shuffle squares (arXiv:2512.12077)](https://arxiv.org/abs/2512.12077)
