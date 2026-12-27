# Pawlowski's conjecture: is there a critical point within $1-c\log n/n$ of the centroid of the zeros?

## Question

For $n\ge2$ and $z_1,\dots,z_n\in\mathbb C$ with $|z_k|\le1$ let $F(z)=\prod_{k=1}^n(z-z_k)$ and $\bar z=\frac1n\sum_k z_k$, and let $\gamma_n$ be the least $r$ such that every such $F$ has a zero of $F'$ in the closed disk $\{|w-\bar z|\le r\}$. Is there an absolute constant $c>0$ such that $\gamma_n\le1-c\,\frac{\log n}{n}$ for all sufficiently large $n$ (equivalently, since $\gamma_n<1$ for every $n$, for all $n\ge2$)?

## Known

This is Conjecture 1.5 of T. Zhang (A refinement of Pawlowski’s result, arXiv:2411.07105; v2 of 12 November 2024 was titled Sendov conjecture, Borcea variance conjectures and Schoenberg inequalities), attributed to P. Pawlowski (Trans. Amer. Math. Soc. 350 (1998)): "A sharp upper bound for $\gamma_n$ should be asymptotically of the form $\gamma_n\le1-c\frac{\log n}{n}$ for some positive constant $c$." Pawlowski proved $n^{-1/(n-1)}\le\gamma_n\le\frac{2n^{1/(n-1)}}{n^{2/(n-1)}+1}$, the upper bound being $1-\Theta((\log n/n)^2)$, and $\gamma_n=1/3$ when $n=3$ or all zeros are real; the lower bound comes from $z^n-z$, whose zeros have centroid $0$ and whose critical points all have modulus $n^{-1/(n-1)}\sim1-\log n/n$. Using Schoenberg's inequality, Zhang proves $\gamma_n\le\sqrt{(n-2)/(n-1)}\sim1-\frac1{2n}$, which is still weaker than the conjecture, and writes "Conjecture 1.5 remains open" (Remark 3.6 of v2, Remark 2.8 of v7, August 2025). Gauss–Lucas gives $\gamma_n\le1$ (the barycenter case of Schmeisser's conjecture). Related site entry: MATH-AN-AN-0017 (Sendov's conjecture, a different disk). Neither the OpenAI release nor the Valency list claims it. arXiv searches (abstracts Pawlowski with polynomial; titles critical points with centroid; abstracts critical point, barycenter and zeros) and web searches in December 2026 found no resolution.

## Sources

- [A refinement of Pawlowski’s result](https://arxiv.org/abs/2411.07105)
