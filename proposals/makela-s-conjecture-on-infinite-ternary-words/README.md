# Makela's Conjecture on Infinite Ternary Words with Only Trivial Abelian Squares

## Question

An **abelian square** of half-length $L \ge 1$ in a word $w \in \{0, 1, 2\}^\omega$ is a factor $u v$ with $|u| = |v| = L$ such that $u$ and $v$ have identical letter counts (Parikh vectors) over $\{0, 1, 2\}$. When $L = 1$, the only abelian squares are the trivial squares $00$, $11$, and $22$.

Conjecture 20 of Fici and Puzynina (`arXiv:2207.09937v2`, Section 3.2, originally due to Mäkelä, 2002):

> **There exists an infinite ternary word whose only abelian squares are $00$, $11$, $22$.**

## Known

- **Complete avoidance over 4 letters vs. binary limits**: Keränen (1992) constructed an infinite $4$-letter word avoiding all abelian squares (including length-2 squares $aa$). Over $3$ letters, any word of length $\ge 8$ must contain an abelian square, and any sufficiently long ternary word must contain trivial squares $00, 11, 22$ (every $3$-letter word avoiding nontrivial abelian squares of length $\ge 4$ must still allow squares of length $2$).
- **Finite computational prefixes**: As surveyed in Fici and Puzynina (`arXiv:2207.09937v2`) and tracked on `wordstructures.org`, finite ternary words whose only abelian squares are $00, 11, 22$ have been verified computationally up to length $25{,}379$, whereas an explicit infinite construction or finite bound remains unknown.
- **Refuted companion conjecture**: Mäkelä's companion conjecture on binary words containing only $000$ and $111$ as abelian cubes was refuted by Rao and Rosenfeld (*Math. Comp.* 85, 2016).
- **Status through December 2026**: Open (recent 2026 work includes Fazekas, Mammoliti, Mercas, and Simpson `arXiv:2604.23188v1` on binary words with few abelian squares and Salo, Vukusic, and Wilson `arXiv:2610.28376v1` in the continuous 3-coloring setting, leaving the discrete ternary word conjecture unresolved).

In the primary source ([arXiv:2207.09937](https://arxiv.org/abs/2207.09937)), the authors state verbatim: "We survey known results and open problems in abelian combinatorics on words."

## Sources

- Gabriele Fici and Svetlana Puzynina, *Abelian Combinatorics on Words: a Survey*, Computer Science Review **47**, 100532 (2023) / [`arXiv:2207.09937v2`](https://arxiv.org/abs/2207.09937) (December 2022; Section 3.2, Conjecture 20).
- Szilard Zsolt Fazekas, Adam Mammoliti, Robert Mercas, and Jamie Simpson, *Binary Words Containing Few Abelian Squares*, [`arXiv:2604.23188v1`](https://arxiv.org/abs/2604.23188) (April 2026).
- Ville Salo, Ingrid Vukusic, and Charlie Wilson, *Avoiding abelian squares with three colours in the continuous setting*, [`arXiv:2610.28376v1`](https://arxiv.org/abs/2610.28376) (October 2026).
