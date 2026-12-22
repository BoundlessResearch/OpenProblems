# Is it decidable whether a nondeterministic tree automaton is polynomially ambiguous in the height of the input tree?

## Question

Let $\mathcal A$ be a nondeterministic bottom-up finite tree automaton over a finite ranked alphabet and let $\mathrm{amb}_{\mathcal A}(t)$ be the number of accepting runs of $\mathcal A$ on the finite tree $t$. Call $\mathcal A$ polynomially ambiguous in height if there are constants $C,d$ with $\mathrm{amb}_{\mathcal A}(t)\le C\,(\mathrm{height}(t)+1)^d$ for every tree $t$. Is it decidable, given $\mathcal A$, whether $\mathcal A$ is polynomially ambiguous in height?

## Known

Gallot, Lhote and Nguyên (The structure of polynomial growth for tree automata/transducers and MSO set queries, arXiv:2501.10270v5, November 2026, TheoretiCS version) decide polynomial growth, and its degree, of the ambiguity of tree automata measured in the size of the input. In Section 6.1 ("Ambiguity vs height") they recall that Maletti, Nasz, Stier and Ulbricht study tree automata that are "polynomially ambiguous in height", and write: "It is natural to ask: is this property decidable, and does it entail that the growth rate of the ambiguity is $\Theta(h^k)$ for some computable $k\in\mathbb N$? A positive answer would also allow us to compute the polynomial degree of height increase of an MSO set interpretation". The case $k=1$ is known: linear ambiguity in height is decidable, via linear height increase of macro tree transducers (Gallot, Maneth, Nakano and Peyrat; their Theorem 6.2 and Corollary 6.3). This record and its Lean statement cover only the decidability half of the question, not whether the growth is $\Theta(h^k)$ with computable $k$. arXiv and web searches (December 2026) found no answer. Other tree-automaton and tree-transducer problems on the site: CS-H-NLP-0002, CS-F-LOG-0055.

## Sources

- [The structure of polynomial growth for tree automata/transducers and MSO set queries](https://arxiv.org/abs/2501.10270)
