# Pointwise Ergodic Theorem for Inductive Means on Separable Hadamard Spaces

## Question

Let $(\Omega, \mathsf{F}, \mathbb{P})$ be a probability space, $(\mathcal{H}, d)$ a separable Hadamard ($\mathrm{CAT}(0)$) space, $T : \Omega \to \Omega$ a measurable and measure-preserving function with invariant $\sigma$-algebra $\mathsf{I} = \{A \in \mathsf{F} \mid T^{-1}(A) = A\}$, and $f \in L^1(\Omega, \mathcal{H}, \mathbb{P})$. Does the sequence of Sturm inductive ergodic averages
$$\frac{1}{n} \boxplus_{i=1,\dots,n} f(T^{(i)}(\omega))$$
converge $\mathbb{P}$-almost surely as $n \to \infty$ to Sturm's conditional expectation $\mathbb{E}[f \mid \mathsf{I}]$?

## Known

- Sturm (2003) introduced the iteratively computable geodesic inductive mean on Hadamard spaces and proved the strong law of large numbers for i.i.d. bounded random variables, later extended to $L^1$ i.i.d. sequences and made distribution-uniform via non-asymptotic concentration bounds by Pischke (`arXiv:2609.16439v3`, 2026, Theorem 3.4 and Corollary 3.5).
- Barycentric (Fréchet-mean) ergodic theorems in nonpositive curvature are known (Austin 2011; Navas 2013), but geodesic barycenters require global optimization at each step whereas Sturm inductive means are explicitly computed step by step along geodesics.
- For inductive means, pointwise convergence is known only for special cases such as Kronecker systems (Antezana, Ghiglioni, and Stojanoff, `arXiv:1808.02060v1`, 2018/2023; Choi and Kim, 2022), while the general Birkhoff-type pointwise ergodic theorem for arbitrary measure-preserving transformations $T$ remains open (`arXiv:2609.16439v3`, Section 3, Question 3.8).

In the primary source ([arXiv:2609.16439](https://arxiv.org/abs/2609.16439)), the authors state verbatim: "Throughout the paper, we highlight various remaining open problems."

## Sources

- Nicholas Pischke (2026), *Strong laws, random monotone vector fields and gradient flows on metric spaces of nonpositive curvature* ([arXiv:2609.16439v3](https://arxiv.org/abs/2609.16439)), Section 3, Question 3.8.
- Jorge Antezana, Eduardo Ghiglioni, and Demetrio Stojanoff (2018), *Ergodic theorem in Hadamard spaces in terms of inductive means* ([arXiv:1808.02060v1](https://arxiv.org/abs/1808.02060)).
