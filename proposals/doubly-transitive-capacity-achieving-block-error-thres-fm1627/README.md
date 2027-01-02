# Doubly Transitive Capacity-Achieving Block-Error Thresholds Beyond the Bhattacharyya Barrier and Bitwise BEC Conditional Entropy Dominance for Binary Linear Codes

## Question

1. **Doubly Transitive Threshold Beyond $Z(W) < 1 - R$**: Suppose $(C_{n})$ is a family of binary linear codes of limiting rate $0 < R < 1$ whose automorphism groups act **doubly transitively** on coordinates (hence achieving BEC capacity under bit-MAP decoding, and for suitable families under block decoding). Does double transitivity strictly raise the guaranteed BMS block-error threshold above $Z(W) < 1 - R$ (for instance, up to the full BMS Shannon capacity $C(W) > R$ or a strictly larger Bhattacharyya threshold)?
2. **Bitwise BEC Conditional Entropy Dominance**: For an arbitrary binary linear code $C \subseteq \mathbb{F}_{2}^{n}$, every BMS channel $W$, and every coordinate $i \in \{1, \dots, n\}$, does the order-1 upper bound of Theorem 1 hold coordinatewise:
   $$H(X_{i} \mid Y) \le H_{\operatorname{BEC}(Z(W))}(X_{i} \mid Y_{\operatorname{BEC}})?$$
   (An affirmative answer would remove the $1/(v - z)$ loss factor in Corollary 1.)

## Known

Let $C \subseteq \mathbb{F}_{2}^{n}$ be a finite binary linear code with uniform random codeword $X$ transmitted coordinatewise over a binary-input memoryless symmetric (BMS) channel $W$ with Bhattacharyya parameter $Z(W) = \sum_{y} \sqrt{W(y \mid 0) W(y \mid 1)}$ and posterior distribution $\pi_{Y}(c) = \mathbb{P}(X = c \mid Y)$. For $\alpha \in [1/2, \infty]$, the Arimoto conditional entropy of $C$ over $W$ is
$$H_{\alpha}(C; W) = \frac{\alpha}{1 - \alpha} \log_{2} \mathbb{E}_{Y}\!\left[\left(\sum_{c \in C} \pi_{Y}(c)^{\alpha}\right)^{1/\alpha}\right],$$
with Shannon conditional entropy $H_{1}(C; W) = H_{C}(W) = H(X \mid Y)$ and block-error functional $H_{\infty}(C; W) = -\log_{2}(1 - P_{C}(W))$ where $P_{C}(W)$ is the optimal MAP block error probability.

In `arXiv:2612.21208v1`:
- **Theorem 1 (eqs. 2a-2c, 3)**: For every binary linear code $C \subseteq \mathbb{F}_{2}^{n}$, every BMS channel $W$, and every $1/2 \le \alpha \le \infty$,
  $$H_{\alpha}(C; \operatorname{BEC}(e_{\alpha}(W))) \le H_{\alpha}(C; W) \le H_{\alpha}(C; \operatorname{BEC}(Z(W))),$$
  yielding in particular $H_{C}(W) \le H_{C}(\operatorname{BEC}(Z(W)))$ and $P_{C}(W) \le P_{C}(\operatorname{BEC}(Z(W)))$ (sharp via one fair bit and long repetition codes, **Proposition 2**).
- **Theorem 2**: Every binary linear code family $(C_{n})$ of limiting rate $0 < R < 1$ that achieves capacity on the binary erasure channel under block decoding has vanishing block error $P_{C_{n}}(W) \to 0$ on every BMS channel $W$ satisfying $Z(W) < 1 - R$. Section 3.2 constructs a BEC-capacity-achieving family with minimum distance $\ge n / g(n)$ (for any $g(n) \to \infty$) whose block error tends to $1$ uniformly over all BMS channels with $Z(W) \ge 1 - R$, showing that the threshold $Z(W) < 1 - R$ is sharp for general binary linear code families.
- **Corollary 1**: For $z = Z(W) < v \le 1$, the average bit-MAP error probability satisfies $\bar{e}_{C}(W) \le \bar{e}_{C}(\operatorname{BEC}(v)) / (v - z)$.

Primary source open-problem quote: > "Whether double transitivity guarantees a higher threshold remains open."

## Sources

- [A Sharp Bhattacharyya Entropy Inequality for Binary Linear Codes (arXiv:2612.21208)](https://arxiv.org/abs/2612.21208)
