# Extremal Coordinate-Line Symbol Multiplicities and Mutual Orthogonality in Anti-Latin Hypercube Relay Codes

## Question

For integers $t \ge 2$ and $d \ge 3$, define the worst-case coordinate-line distinct-symbol count $r(f) = \max_{i \in [t],\, \mathbf{x}_{-i} \in \mathbb{Z}_{d}^{t-1}} |f(\ell_{i}(\mathbf{x}_{-i}))|$ and the minimum guaranteed symbol repetition multiplicity along coordinate lines of a globally balanced $t$-dimensional anti-Latin hypercube $f: \mathbb{Z}_{d}^{t} \to \mathbb{Z}_{d}$.
1. Determine tight quantitative upper and lower bounds on achievable repeated-symbol multiplicities along coordinate lines (equivalently, the minimum achievable $r(f)$ or maximum guaranteed collision multiplicity) as a function of $(d, t)$, and identify extremal constructions for both prime-power and non-prime-power orders $d$.
2. Characterize the quantitative trade-off between coordinate-line symbol multiplicity and mutual $t$-orthogonality: specifically, determine when $k$ mutually $t$-orthogonal balanced anti-Latin hypercubes of order $d$ and dimension $t$ can simultaneously achieve strictly stronger coordinate-line repetition ($r(f_{j}) \le d - m$ for $m \ge 2$) without reducing the maximum family size $M_{t}(d)$ below the unconstrained orthogonal-array bound $T_{t}(d)$.

## Known

In `arXiv:2612.42231v1`, Niu et al. generalize the two-input nonlinear secure relay network code of Hayashi and Cai to a shared-randomness single-hop relay network with $t \ge 2$ input channels and $s$ output channels over an alphabet $\mathbb{Z}_{d}$ ($d \ge 3$), motivated by wireless multi-element 5G NR angle-of-arrival direction-finding relays (Section IV.2) and synchrophasor phase-difference relaying (Section IV.3). Sender Alice transmits $\mathbf{x} = (a, a + m_{2}, \dots, a + m_{t}) \in \mathbb{Z}_{d}^{t}$ where $a \in \mathbb{Z}_{d}$ is shared randomness and $\mathbf{m} = (m_{2}, \dots, m_{t}) \in \mathbb{Z}_{d}^{t-1}$ is the differential message vector. Each relay output $y_{j} = f_{j}(\mathbf{x})$ corresponds to a $t$-dimensional array $A_{f_{j}}$ of order $d$.

To ensure message ambiguity against a wiretapper Eve who knows $t - 1$ input symbols $\mathbf{x}_{-i}$ and observes a single output $y_{j}$, each encoding function must satisfy **coordinate-line repetition**: for every direction $i \in [t]$ and every $\mathbf{x}_{-i} \in \mathbb{Z}_{d}^{t-1}$, the image along the coordinate line $\ell_{i}(\mathbf{x}_{-i})$ satisfies $r_{i,j}(\mathbf{x}_{-i}) := |f_{j}(\ell_{i}(\mathbf{x}_{-i}))| < d$ (a $t$-dimensional line-type anti-Latin hypercube), together with **global balance** ($|f_{j}^{-1}(b)| = d^{t-1}$ for all $b \in \mathbb{Z}_{d}$). Under a uniform conditional prior on the unknown input coordinate, Section II proves that Eve's maximum guessing probability on that coordinate line equals
$$P_{\mathrm{guess}} = \frac{r_{i,j}(\mathbf{x}_{-i})}{d} \le 1 - \frac{1}{d}.$$
Thus reducing the distinct-symbol count $r_{i,j}(\mathbf{x}_{-i})$ (equivalently, increasing the multiplicities of repeated symbols along every coordinate line) directly strengthens single-output security against wiretapping. Meanwhile, for erasure-resilient full input recovery from any $t$ unerased output channels out of $k$, the $k$ arrays must be **mutually $t$-orthogonal**, corresponding to an index-one orthogonal array $\mathrm{OA}(d^{t}, k, d, t)$ and an MDS code of minimum Hamming distance $k - t + 1$. Niu et al. establish $s_{\min}(d, t) = t - 1$ for $t \ge 3$ (Theorem 1), $M_{3}(d) = T_{3}(d)$ for all $d \ge 3$ (Corollary 12), $M_{t}(d) \ge t + 1$ (Theorem 13), and $M_{t}(d) = T_{t}(d)$ for all $d \ge D_{t}$ (Corollary 19).

Primary source open-problem quote: > "An open problem is to determine quantitative bounds on the multiplicities of repeated symbols along coordinate lines and to identify extremal constructions for prime-power and non-prime-power orders."

## Sources

- [Zero-Error Relay Coding and Erasure Recovery: The Anti-Latin Hypercube Method (arXiv:2612.42231)](https://arxiv.org/abs/2612.42231)
