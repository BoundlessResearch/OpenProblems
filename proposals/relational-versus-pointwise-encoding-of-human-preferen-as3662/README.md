# Relational versus Pointwise Encoding of Human Preferences in Frozen Looped Transformer Internal States

## Question

Consider a frozen looped transformer language model $M$ (which iterates a shared block of transformer layers $L$ times per token) evaluated on paired human preference data $(x, y^+, y^-) \sim \mathcal{D}$ under strict pair-disjoint splits and order-symmetric evaluation. Let $h(x, y) \in \mathbb{R}^d$ denote the internal hidden-state representation of reply $y$ to prompt $x$, and compare two decoding families: (i) pointwise scorers $g(h(x, y^+)) - g(h(x, y^-))$ that map each reply independently to a scalar utility, and (ii) antisymmetric relational probes $f(h(x, y^+), h(x, y^-)) = -f(h(x, y^-), h(x, y^+))$ that read both replies jointly. On Ouro-2.6B-Thinking and HH-RLHF under order-balanced, pair-disjoint controls, Kirin (arXiv:2604.09870v3, Nov 2026) finds that a linear probe achieves $61.5\%$ accuracy, a small nonlinear pointwise scorer achieves $64.9\%$, and a joint relational probe gains only $0.7$ percentage points ($95\%$ CI $0.0$ to $1.4$), leaving unresolved whether preference is genuinely encoded relationally or pointwise. Establish formal information-theoretic and mechanistic criteria (such as minimax excess relational mutual information $I(Y; (H^+, H^-)) - \sup_g I(Y; g(H^+) - g(H^-))$ and causal intervention tests across loop iterations) that separate genuine pairwise relational preference encoding from pointwise scalar quality encoding in frozen looped transformers, and determine whether non-trivial relational preference geometry emerges as loop depth $L$ and model scale increase.

## Known

Distinguishing relational comparison circuits from scalar pointwise value representations in frozen foundation models is central to mechanistic interpretability, reward-model extraction, and scalable alignment auditing. Rigorous statistical separation under leakage-free controls prevents spurious probe claims.

As stated in the primary source: "Whether preference is stored as a comparison between the two replies or as a property of each is still open."

## Sources

- [Reading Human Preference from Looped Transformer Internal States (arXiv:2604.09870)](https://arxiv.org/abs/2604.09870)
