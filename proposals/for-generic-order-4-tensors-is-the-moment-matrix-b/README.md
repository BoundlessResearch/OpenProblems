# For generic order-4 tensors, is the moment-matrix block $\mathbf{A}^1$ of full column rank whenever it is tall?

## Question

In the moment-matrix-extension method for symmetric tensor decomposition, a generic symmetric order-$4$ tensor on $\mathbb{C}^n$ of rank $r$ induces a linear system whose coefficient matrix $\mathbf{A}^1$ depends only on $n$ and $r$. The method decomposes the tensor efficiently (for $r=O(n^2)$) provided $\mathbf{A}^1$ has full column rank. Is it true that for all $n$ (with $r$ in the stated regime) the matrix $\mathbf{A}^1$ is of full column rank whenever it is tall, i.e. whenever it has at least as many rows as columns?

## Known

Shi, Lindberg and Kileel (arXiv:2506.22564v1, "Efficient Tensor Decomposition via Moment Matrix Extension", submitted June 2025) introduce the conjecture and write: "We note that (1) is equivalent to conjecturing that when $\mathbf{A}^1$ is tall it is full column rank." They state "The previous results prove the conjecture specifically for $c=1$" (the single-component case) and provide "a computer-assisted proof verifying its correctness up to $n=17$" (checked for $n=2,\dots,17$); the general case is unresolved. An affirmative answer would certify identifiability on a dense subset of rank-$r$ tensors and give efficient decomposition up to $r=O(n^2)$, matching the asymptotics of existing algorithms while improving the leading constant. The separate Comon-conjecture developments of 2026 (Lovitz counterexample; Li) concern symmetric vs. ordinary rank and are unrelated.

## Sources

- [Efficient Tensor Decomposition via Moment Matrix Extension](https://arxiv.org/abs/2506.22564v1)
