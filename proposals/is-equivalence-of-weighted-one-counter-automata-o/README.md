# Is equivalence of weighted one-counter automata over $\mathbb{Q}$ decidable?

## Question

A weighted one-counter automaton over $\mathbb{Q}$ and a finite alphabet $\Sigma$ is $A=(Q,\lambda,\delta_0,\delta_1,\eta)$ with a finite nonempty state set $Q$, an initial vector $\lambda\in\mathbb{Q}^Q$, zero-counter transitions $\delta_0:Q\times\Sigma\times Q\times\{0,+1\}\to\mathbb{Q}$, positive-counter transitions $\delta_1:Q\times\Sigma\times Q\times\{-1,0,+1\}\to\mathbb{Q}$ and a final vector $\eta\in\mathbb{Q}^Q$. A step $(q,n)\xrightarrow{a}(p,n+e)$ has weight $\delta_{\mathrm{sign}(n)}(q,a,p,e)$, so the counter never becomes negative. The weight $f_A(w)$ of a word is the sum, over all runs on $w$ starting with counter $0$, of $\lambda(q_0)$ times the product of the transition weights times $\eta(q_{\mathrm{end}})$; the final weight depends only on the final state, not on the final counter value. Is it decidable, given two such automata $A,B$ over the same alphabet, whether $f_A(w)=f_B(w)$ for every $w\in\Sigma^*$?

## Known

Mathew, Penelle, Saivasan and Sreejith (FSTTCS 2023, LIPIcs 284:39; arXiv:2301.13456) define weighted one-counter automata as above (Definition 5) and show that equivalence of weighted one-deterministic-counter automata (all runs on a word have the same counter effect) over fields is in P; their abstract calls this "a step towards resolving the open question of the equivalence problem of weighted ocas", the introduction notes that equivalence of probabilistic one-counter automata "is also unresolved", and the conclusion says equivalence of weighted oca with weights from a field "is not-known". The follow-up arXiv:2411.03066 (same authors) treats only deterministic weighted real-time one-counter automata, a subclass. For comparison, equivalence of weighted finite automata over fields is in polynomial time (Schützenberger; Tzeng), equivalence of deterministic one-counter automata is decidable (Valiant–Paterson; Böhm–Göller–Jančar), and equivalence of non-deterministic Boolean one-counter automata is undecidable. The more general pushdown version, equivalence of probabilistic context-free grammars and probabilistic pushdown automata, is CS-H-NLP-0003. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Weighted One-Deterministic-Counter Automata](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.39)
- [Equivalence of Deterministic Weighted Real-time One-Counter Automata](https://arxiv.org/abs/2411.03066)
