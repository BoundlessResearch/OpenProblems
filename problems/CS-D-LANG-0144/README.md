# Is it decidable whether a $\mathbb Z$-polyregular function is $\mathbb N$-polyregular?

## Question

A function $f:\Sigma^*\to\mathbb Z$ is $\mathbb Z$-polyregular of degree $\le d$ if there are a finite monoid $M$, a morphism $\mu:\Sigma^*\to M$ and a table $\pi:M^{d+1}\to\mathbb Z$ with $f(w)=\sum_{u_1\cdots u_{d+1}=w}\pi(\mu u_1,\dots,\mu u_{d+1})$; it is $\mathbb N$-polyregular if it has such a presentation with $\pi\ge0$. Is there an algorithm that, given a presentation of a $\mathbb Z$-polyregular function, decides whether the function is $\mathbb N$-polyregular?

## Known

Lopez ("$\mathbb N$-polyregular functions arise from well-quasi-orderings", arXiv:2409.07882): "it is to this date open whether the membership problem of $\mathbb N$-polyregular functions inside $\mathbb Z$-polyregular functions is decidable [9, Open question 5.55]" ([9] = Douéneau-Tabot's PhD thesis). The commutative case (functions depending only on letter counts) is decidable (Lopez, arXiv:2404.02232); $\mathbb Z$-polyregular functions are exactly the $\mathbb Z$-rational series of polynomial growth (Colcombet, Douéneau-Tabot and Lopez 2023). This is the polynomial-growth special case of deciding $\mathbb N$-rationality of $\mathbb Z$-rational series (CS-D-LANG-0090); see also equivalence of polyregular functions (CS-F-LOG-0019). arXiv and web searches in December 2026 found no resolution.

## Sources

- [N-polyregular functions arise from well-quasi-orderings](https://arxiv.org/abs/2409.07882)
