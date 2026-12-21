# Is every fixed-point combinator in the pure $\lambda$-calculus a least fixed-point combinator?

## Question

In the pure untyped $\lambda$-calculus define the preorder $F\le_\beta G$ to hold iff for every closed term $M$, whenever $FM$ has a $\beta$-normal form $N$ then $GM$ has the same $\beta$-normal form $N$. A fixed-point combinator is a closed term $T$ with $F(TF)\approx_\beta TF$ for all $F$, and it is a least fixed-point combinator if for all closed $F,M$ with $FM\approx_\beta M$ one has $TF\le_\beta M$. Is every fixed-point combinator a least fixed-point combinator?

## Known

Barendregt (1984, Theorem 19.3.4) established that $Y$ denotes the least fixed-point operator in continuous $D_\infty/P\omega$ models; Goldberg (2005) gave a recursive enumeration of all fixed-point combinators. Helfer (Y is a least fixed point combinator, arXiv:2504.19379, April 2025) proves the syntactic $\le_\beta$-least property for Curry's $Y$ and sketches it for Turing's $\Theta$, then writes in Section 4: “In fact, in light of [Bar84, Theorem 19.3.4], it is plausible that every fixed point combinator is a least fixed point combinator.” No 2025–2026 resolution was found. Distinct site entries on fixed-point combinators: CS-D-LANG-0021 (closed fixed-point spectrum), CS-D-LANG-0036 (Statman's double FPC), CS-D-SWE-0007 (BM combinator), CS-D-LANG-0088 (Turing-type FPC in the BWI fragment). The Lean statement uses the $\beta$ preorder only (the paper also allows $\beta\eta$) and quantifies the test term $M$ over closed terms (the paper's informal statement says all $\lambda$-terms).

## Sources

- [Y is a least fixed point combinator](https://arxiv.org/abs/2504.19379)
