# Coincidence of History-Determinism and Good-for-Gameness for Pushdown Automata over Infinite Words

## Question

A nondeterministic parity pushdown automaton over infinite words ($\omega$-$\mathrm{PDA}$) is *history-deterministic* ($\mathrm{HD}$) if it admits a resolver that selects transitions (a finite sequence of $\varepsilon$-transitions followed by an input-consuming transition) on-the-fly from the run prefix constructed so far and the next input letter, producing an accepting run on every $\omega$-word in $L(\mathcal{A})$. Separately, $\mathcal{A}$ is *good-for-games* (or *compositional*) if for every game arena $G$ (whether finitely or infinitely branching), Player 2 wins the game $(G, L(\mathcal{A}))$ if and only if Player 2 wins the product game $G \times \mathcal{A}$ in which she resolves $\mathcal{A}$'s nondeterminism step-by-step during play.

**Open Problem (`arXiv:2105.02611v5`, Section 9):** Do history-determinism and good-for-gameness coincide for pushdown automata over infinite words ($\omega$-$\mathrm{PDA}$)?

## Known

- Over ($\omega$-)regular automata, history-determinism coincides with good-for-gameness even when restricted to finitely branching games, whereas over quantitative automata the two notions can diverge (Boker and Lehtinen, 2021).
- Guha, Jecker, Lehtinen, and Zimmermann (`arXiv:2105.02611v5`, LMCS 2024) proved that for pushdown automata over *finite* words, history-determinism coincides with good-for-gameness over arbitrary (possibly infinitely branching) arenas, while showing that restricting to finitely branching arenas fails even over finite words.
- Their finite-word proof crucially exploits Borel determinacy for the safety letter game, whereas for $\omega$-$\mathrm{PDA}$ the letter game's winning condition involves the complement of an $\omega$-context-free language, whose determinacy requires large cardinal assumptions (Finkel, 2013), leaving the $\omega$-$\mathrm{PDA}$ equivalence open.

In the primary source ([arXiv:2105.02611](https://arxiv.org/abs/2105.02611)), the authors state verbatim: "We study the expressiveness and succinctness of history-deterministic pushdown automata (HD-PDA) over finite words, that is, pushdown automata whose nondeterminism can be resolved based on the run constructed so far, but independently of the remainder of the input word."

## Sources

- Shibashis Guha, Ismaël Jecker, Karoliina Lehtinen, and Martin Zimmermann, "A Bit of Nondeterminism Makes Pushdown Automata Expressive and Succinct", [arXiv:2105.02611v5](https://arxiv.org/abs/2105.02611), Jan 2024 (*Logical Methods in Computer Science* 20(1), 2024), Sections 8 and 9.
- Karoliina Lehtinen and Martin Zimmermann, "Good-for-games $\omega$-Pushdown Automata", [arXiv:2001.04392v7](https://arxiv.org/abs/2001.04392), Feb 2023.
