# Characterization of Sets Preserving Uniform Hausdorff Dimension Doubling under One-Dimensional Fractional Brownian Motion

## Question

Let $\alpha \in (0, 1)$ and let $\{B(t) : t \in [0, 1]\}$ be a one-dimensional fractional Brownian motion of Hurst index $\alpha$. For a deterministic set $D \subset [0, 1]$, consider property $(A)$:
$$\mathbb{P}\!\left(\dim_H B(A) = \frac{1}{\alpha}\dim_H A \text{ for all } A \subset D\right) = 1,$$
where $\dim_H$ denotes Hausdorff dimension. Characterize the deterministic sets $D \subset [0, 1]$ (in particular, Borel or compact sets) for which property $(A)$ holds.

## Known

- In *Uniform dimension results for fractional Brownian motion* (*J. Fractal Geom.* 4(2):147–183, 2017, `arXiv:1509.02979v3`), Richárd Balka and Yuval Peres introduced the *modified Assouad dimension* $\dim_{MA}$ and proved that $\dim_{MA} D \le \alpha$ implies $(A)$ for every $D \subset [0, 1]$ (reproving a restriction theorem of Angel, Balka, Máthé, and Peres).
- Balka and Peres characterized $(A)$ in two major subclasses:
  1. If $D \subset [0, 1]$ is self-similar, then $(A)$ holds if and only if $\dim_{MA} D \le \alpha$.
  2. If $D \subset [0, 1]$ is a set defined by digit restrictions, then $(A)$ holds if and only if $\dim_{MA} D \le \alpha$ or $\dim_H D = 0$.
- By contrast, Balka and Peres proved complete characterizations for the packing-dimension analogues $(B)$ and $(C)$:
  - $(B)$ ($\mathbb{P}(\dim_P B(A) = (1/\alpha)\dim_P A \text{ for all } A \subset D) = 1$) is implied by $\dim_{MA} D \le \alpha$ and equivalent to it whenever $D$ is analytic.
  - $(C)$ ($\mathbb{P}(\dim_P B(A) \ge (1/\alpha)\dim_H A \text{ for all } A \subset D) = 1$) is equivalent to $\dim_H D \le \alpha$ for all $D \subset [0, 1]$.
- The disjunction $\dim_{MA} D \le \alpha \lor \dim_H D = 0$ does not characterize $(A)$ in general: taking $D = C \cup D_S$, where $C \subset [0, 1]$ is compact with $\dim_H C = \dim_{MA} C = \alpha/2 > 0$ (satisfying $(A)$ by $\dim_{MA} C \le \alpha$) and $D_S$ is a digit-restriction set with $\dim_H D_S = 0$ and $\dim_{MA} D_S = 1 > \alpha$ (satisfying $(A)$ by Balka–Peres's digit-restriction theorem), gives a compact set $D$ satisfying $(A)$ even though $\dim_H D > 0$ and $\dim_{MA} D > \alpha$.
- Problem 1.1 of Balka and Peres (`arXiv:1509.02979v3`, Section 5) remains open in general; arXiv and web searches in December 2026 found no general characterization of $(A)$ (subsequent uniform dimension papers such as Khoshnevisan, Lee, Pu, and Xiao `arXiv:2511.04938v1` for parabolic SPDEs and Zhan `arXiv:2611.02493v1` for SLE in natural time address different processes).

In the primary source ([arXiv:1509.02979](https://arxiv.org/abs/1509.02979)), the authors state verbatim: "The characterization of (A) remains open in general."

## Sources

- Richárd Balka and Yuval Peres (2017), *Uniform dimension results for fractional Brownian motion*, *Journal of Fractal Geometry* 4(2):147–183 ([arXiv:1509.02979v3](https://arxiv.org/abs/1509.02979)), Abstract, Problem 1.1, and Section 5.
