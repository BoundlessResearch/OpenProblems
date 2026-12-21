# Is there a $2n$ probabilistic algebraic communication lower bound for the inner-product problems $S(\mathsf{IP}_n)$ over $\mathbb R$ and $V(\mathsf{IP}_n)$ over $\mathbb C$?

## Question

In the algebraic communication model (Blanc-Dwivedi-Hansen-Limaye-Mahajan, Definition 2.2) over a field $\mathbb F\in\{\mathbb R,\mathbb C\}$, Alice holds $X\in\mathbb F^n$ and Bob holds $Y\in\mathbb F^n$; a deterministic protocol is a tree in which each internal node broadcasts an arbitrary (unbounded-degree) polynomial of the sending party's input appended to the transcript, and the referee branches on a test polynomial of the transcript (3-way on the sign over $\mathbb R$, 2-way on $=0$ over $\mathbb C$); its cost is the tree depth (maximum number of internal nodes on a root-to-leaf path). A probabilistic protocol is a finite-support distribution over deterministic protocols, with bounded error $1/3$. For the real inner-product threshold $S(\mathsf{IP}_n)=\{(X,Y):\sum_i X_iY_i\le 0\}$ and the complex inner-product variety $V(\mathsf{IP}_n)=\{(X,Y):\sum_i X_iY_i=0\}$, is the bounded-error probabilistic algebraic communication complexity at least $2n$?

## Known

Blanc, Dwivedi, Hansen, Limaye and Mahajan (Tight Lower Bounds for Algebraic Communication and Applications, arXiv:2609.17082v2, Sections 1.3 and 2.2) prove a lower bound of $2n-4$ for both $S(\mathsf{IP}_n)$ over $\mathbb R$ and $V(\mathsf{IP}_n)$ over $\mathbb C$, and ask whether a lower bound of $2n$ can be proved ("Can we prove a lower bound of 2n for these problems?"). Only $2n-4$ is currently proved; the gap is a narrow additive $+4$. The work connects to Grigoriev's algebraic communication program; no 2025-2026 resolution.

## Sources

- [Tight Lower Bounds for Algebraic Communication and Applications](https://arxiv.org/abs/2609.17082)
