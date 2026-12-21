# Is there a $2n$ probabilistic algebraic communication lower bound for the inner-product problems $S(\mathsf{IP}_n)$ over $\mathbb R$ and $V(\mathsf{IP}_n)$ over $\mathbb C$?

## Question

In the algebraic communication model (Blanc, Dwivedi, Hansen, Limaye, and Mahajan, Section 2.2, Definitions 2.8 and 2.9) over a field $\mathbb F\in\{\mathbb R,\mathbb C\}$, Alice holds $X\in\mathbb F^n$ and Bob holds $Y\in\mathbb F^n$; a deterministic protocol (Definition 2.8) is a tree in which each internal node broadcasts an arbitrary (unbounded-degree) polynomial of the sending party's input appended to the transcript, and the referee branches on a single test polynomial of the transcript (3-way on the sign over $\mathbb R$, 2-way on $=0$ over $\mathbb C$; footnote 4 notes Grigoriev's finite-family variant yields the same results); its cost is the tree depth (maximum number of internal nodes on a root-to-leaf path). A probabilistic protocol (Definition 2.9) is a finite-support distribution over deterministic protocols, with bounded error $1/3$. For the real inner-product threshold $S(\mathsf{IP}_n)=\{(X,Y):\sum_i X_iY_i\le 0\}$ and the complex inner-product variety $V(\mathsf{IP}_n)=\{(X,Y):\sum_i X_iY_i=0\}$, is the bounded-error probabilistic algebraic communication complexity at least $2n$? (While Section 2 of the paper fixes $n \ge 1$, `Statement.lean`'s `Goal` quantifies over $n \ge 3$, where the known $2n - 4$ lower bound becomes nontrivial.)

## Known

Blanc, Dwivedi, Hansen, Limaye, and Mahajan ("Tight Lower Bounds for Algebraic Communication and Applications", arXiv:2609.17082v2 / ECCC TR26-182 rev. 2, 17 October 2026, Sections 1.3, 2.2, and 6.3) prove a lower bound of $2n-4$ for both $S(\mathsf{IP}_n)$ over $\mathbb R$ and $V(\mathsf{IP}_n)$ over $\mathbb C$ (**Theorem 6.10**, Section 6.3, p. 32), improving upon Grigoriev (2008, *Computational Complexity*, Prop. 3.1 & Cor. 3.2, summarized as Theorem 1.1, which gave $2n - 6$), and ask: "Can we prove a lower bound of 2n for these problems?" Immediately afterward, they explain that their general tightness criteria (Theorems 1.5 and 1.6) do not apply because when $F = \mathsf{IP}_n$, there is no point $u$ with $F(u) = 0$ and $R_F(u) \neq 0$. Only $2n-4$ is currently proved; the remaining gap is $+4$, and no resolution was found as of December 2026.

## Sources

- [Tight Lower Bounds for Algebraic Communication and Applications](https://arxiv.org/abs/2609.17082)
