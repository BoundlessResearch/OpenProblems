# Complexity of Non-Monotone Minimum-Cardinality Free Translation for Point Sets

## Question

What is the computational complexity (polynomial-time solvability versus NP-hardness) of the **non-monotone Minimum-Cardinality Free Translation (MCFT)** problem when the ambient dimension $d$ is part of the input?

Given two labeled point sets $A = (a_1, \dots, a_n)$ and $B = (b_1, \dots, b_n)$ in $\mathbb{Q}^d$ (equivalently, displacement vectors $\delta_i = b_i - a_i \in \mathbb{Q}^d$) and a cardinality budget $k \in \mathbb{N}$, the problem asks for a family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| \le k$ and translation vectors $\tau : \mathcal{F} \to \mathbb{R}^d$ such that $\sum_{S \in \mathcal{F},\, i \in S} \tau(S) = \delta_i$ for every $i \in [n]$, without any sign restriction on the coordinates of $\delta_i$ or $\tau(S)$.

## Known

- Meulemans, Simons, and Verbeek (2024) prove that the *monotone* variant of MCFT (where $\delta_i \ge 0$ and $\tau(S) \ge 0$ componentwise) is NP-hard when the dimension $d$ is part of the input, via a reduction from Vertex Cover.
- By Theorem 11 of the same paper, for any rational non-monotone MCFT instance there always exists an optimal solution using rational translation vectors with denominator $|D| \le n!$, placing the decision problem in $\mathsf{NP}$ (and proving finite bit complexity).
- However, the NP-hardness reduction for monotone MCFT relies critically on non-negativity, leaving the complexity of general (non-monotone) MCFT open.

In the primary source ([arXiv:2411.17920](https://arxiv.org/abs/2411.17920)), the authors state verbatim: "For the remaining open problems we either provide an approximation algorithm or establish the NP-hardness of a restricted version of the problem."

## Sources

- Wouter Meulemans, Arjen Simons, and Kevin Verbeek (2024), *Visual Complexity of Point Set Mappings* ([arXiv:2411.17920v1](https://arxiv.org/abs/2411.17920)), Section 5.
