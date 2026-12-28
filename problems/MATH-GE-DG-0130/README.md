# Gerencser-Harangi Open Problem on Constant-Factor Exponential Upper Bound for Acute Sets

## Question

A finite set $S \subset \mathbb{R}^d$ is *acute* if every angle $\angle xyz$ formed by three distinct points $x, y, z \in S$ is strictly less than $\pi/2$, i.e., $\langle x - y, z - y \rangle > 0$. Let $f(d)$ denote the maximum cardinality of an acute set in $\mathbb{R}^d$.

Does there exist an absolute constant $c_0 < 1$ such that for every dimension $d \ge 2$,
$$f(d) \le c_0 \cdot 2^d?$$

## Known

Danzer and Grünbaum (1962) proved that nonobtuse sets in $\mathbb{R}^d$ have maximum size $2^d$ (uniquely attained by the vertices of a rectangular box), implying $f(d) \le 2^d - 1$ for $d \ge 2$. Exact values are known only up to $d = 3$: $f(1) = 2$, $f(2) = 3$, and $f(3) = 5$ (Croft, 1961). On the lower-bound side, Erdős and Füredi (1983), Ackerman and Ben-Zwi (2009), Harangi (2011), Zakharov (2019), and Gerencsér and Harangi (2019) established $f(d) \ge 2^{d-1} + 1$ for all $d \ge 2$.

In *An improved upper bound for acute sets* (arXiv:2612.04183v1, Dec 2026), Gerencsér and Harangi obtained the first asymptotic improvement over $2^d - 1$ for $d \ge 4$ in over sixty years, proving $f(d) \le 2^d(1 - c / (d \log(d+1)))$ for an absolute constant $c > 0$, and note in Section 1: *"It remains an open problem whether there exists an absolute constant $c_0 < 1$ such that $f(d) \le c_0 2^d$."*

## Lean statement

Formalized in `Statement.lean` as `AS1569.GerencserHarangiAcuteSetProblem`, defining the Euclidean dot product `dotProd` and `IsAcuteSet` on finite sets `Finset (Fin d → ℝ)`, with two proved sanity lemmas (`isAcuteSet_empty`, `acute_triangle_dim2` constructing an explicit 3-point acute triangle in $\mathbb{R}^2$). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [An improved upper bound for acute sets (Gerencser and Harangi, 2026)](https://arxiv.org/abs/2612.04183)
