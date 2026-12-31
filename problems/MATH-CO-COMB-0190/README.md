# Is h(X_c) the Minimal Positive Entropy and an Isolated Point in the Entropy Spectrum R_c of Binary c-Block-Gluing Subshifts?

## Question

A nonempty 1D binary subshift $X \subseteq \{0, 1\}^{\mathbb{Z}}$ with language $L_X$ is *$c$-block-gluing* ($c \ge 1$) if for every pair of words $u, v \in L_X$ and every integer $k \ge c$, there exists a word $w \in \{0, 1\}^k$ such that $uwv \in L_X$. Let $h(X) = \lim_{n \to \infty} \frac{1}{n} \log |L_X(n)| = \inf_{n \ge 1} \frac{1}{n} \log |L_X(n)|$ be its topological entropy, let $R_c$ be the set of topological entropies of all binary $c$-block-gluing subshifts, and let
$$X_c := \operatorname{SFT}(11, 101, \dots, 10^{c-1}1)$$
be the binary shift of finite type forbidding any two $1$s separated by fewer than $c$ zeros.

For every integer $c \ge 1$:
1. **(Conjecture 1)** Is $h(X_c)$ the minimal positive entropy in $R_c$?
2. **(Conjecture 2)** Is $h(X_c)$ an isolated point of $R_c$ (i.e., does there exist $\delta > 0$ such that $R_c \cap (h(X_c), h(X_c) + \delta) = \emptyset$)?

> "We also suggest the folowing two conjectures about the minimal entropy in $R_c$, which we proved for $c = 1$ and $c = 2$:
> Conjecture 1. The minimal positive entropy of binary $c$-block gluing subshifts is given by $X_c = \operatorname{SFT}(11, 101, \dots, 10^{c-1}1)$.
> Conjecture 2. The entropy of $X_c$ is an isolated point in $R_c$."
> — Svetlana Puzynina and Mathieu Sablik, *On entropies of block-gluing subshifts* (`arXiv:2012.09415v1`, Section 7, Conjectures 1 and 2; also Abstract).

The formalization in [SE977.lean](../../Boundless/Problems/Curated/SE977.lean) defines binary 1D subshifts via their languages [`BinarySubshift`](../../Boundless/Problems/Curated/SE977.lean#L29), $c$-block-gluing [`IsBlockGluing`](../../Boundless/Problems/Curated/SE977.lean#L38), topological entropy [`topEntropy`](../../Boundless/Problems/Curated/SE977.lean#L49), the candidate minimal-entropy SFT [`Xc`](../../Boundless/Problems/Curated/SE977.lean#L59) (proved $c$-block-gluing in [`sanity_Xc_blockGluing`](../../Boundless/Problems/Curated/SE977.lean#L112)), and the combined Conjectures 1 and 2 [`BlockGluingMinimalEntropyConjecture`](../../Boundless/Problems/Curated/SE977.lean#L139).

## Known

From the source abstract (arXiv:2012.09415):

> "A subshift $X$ is called $c$-block gluing if for any integer $n\geq c$ and any two blocks $u$ and $v$ from the language of $X$ there exists an element of $X$ which has occurrences of $u$ and $v$ at distance $n$."


- Puzynina and Sablik (`arXiv:2012.09415v1`, Dec 2020) proved that $R = \bigcup_{c \ge 1} R_c$ is dense in $[0, \log 2]$, that every $R_c$ has infinitely many accumulation points, and (Proposition 5 / Corollary 1) that $R_c \subset \{0\} \cup [\frac{\log 2}{c+1}, \log 2]$ for every $c \ge 1$ (so $0$ is trivially isolated in $R_c$, whereas non-density above $h(X_c)$ is nontrivial).
- For $c = 1$, Theorem 1 and Theorem 2 prove that the first two positive entropies in $R_1$ are $h(X_1) = \log\frac{1+\sqrt{5}}{2}$ (the Golden Mean shift $\operatorname{SFT}(11)$) and $h(\operatorname{SFT}(101))$, both isolated in $R_1$.
- For $c = 2$, Theorem 3 proves that $h(X_2) = h(\operatorname{SFT}(11, 101))$ is the minimal positive entropy and an isolated point in $R_2$ (though not uniquely achieved, since $\operatorname{SFT}(000, 101)$ has the same entropy).
- For every $c \ge 3$, both minimality of $h(X_c)$ (Conjecture 1) and isolation of $h(X_c)$ in $R_c$ (Conjecture 2) remain open.

## Sources

- Svetlana Puzynina and Mathieu Sablik, *On entropies of block-gluing subshifts*, `arXiv:2012.09415v1` [math.DS], Dec 2020, https://arxiv.org/abs/2012.09415.
