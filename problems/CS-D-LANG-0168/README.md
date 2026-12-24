# Is contextual equivalence of the Pitts–Stark $\nu$-calculus decidable?

## Question

The $\nu$-calculus has types $\tau ::= \mathsf{bool}\mid\mathsf{name}\mid\tau\to\tau$ and terms built from variables, $\mathsf{true}$, $\mathsf{false}$, conditionals, name equality $M = N$, fresh name creation $\nu x.\,M$, $\lambda$-abstraction and application, with call-by-value evaluation in which $\nu$ allocates a new name. Two closed terms $M, N$ of type $\tau$ are contextually equivalent if for every closing $\nu$-calculus context $C[-]$ of type $\mathsf{bool}$, $C[M]$ evaluates to $\mathsf{true}$ iff $C[N]$ does. Is there an algorithm that, given $\tau$, $M$ and $N$, decides whether $M$ and $N$ are contextually equivalent?

## Known

Hirschkoff, Jaber and Prebet (Deciding contextual equivalence of $\nu$-calculus with effectful contexts, FoSSaCS 2023, HAL hal-03955303v1, Introduction) write: "However, the question of whether this equivalence is decidable remains open since the introduction of this language 30 years ago." They prove decidability only in an asymmetric setting, with contexts taken in $\lambda\mu\mathrm{ref}$ (higher-order references and continuations); that equivalence is strictly coarser than the symmetric one (a standard equivalence of the literature fails there), so it does not answer the question for plain $\nu$-calculus contexts asked here. Pitts and Stark's logical relations capture contextual equivalence at first-order types, which gives decidability for the first-order fragment; the fully abstract game model of Abramsky, Ghica, Murawski, Ong and Stark (LICS 2004) needs an extensional collapse that is not directly computable at higher types, and environmental bisimulations (also fully abstract) do not obviously yield a decision procedure. Every well-typed term terminates, since there is no recursion. arXiv and web searches (December 2026) found no resolution of the symmetric question.

## Sources

- [Deciding contextual equivalence of ν-calculus with effectful contexts (full version)](https://hal.science/hal-03955303v1)
