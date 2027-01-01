# Query-Complexity, Depth-Barrier, and Identifiability Lower Bounds for Cryptanalytic Full-Parameter Extraction of Deep Pre-LN Transformers Under Finite-Precision Discrete-Token Oracles

## Question

Let $\mathcal{M}_\theta : \mathcal{V}^T \to \mathbb{F}_u^{|\mathcal{V}|}$ be an $L$-layer, width-$d$, $H$-head Pre-LN GPT-2-style Transformer with smooth GELU activations and LayerNorm stabilization constant $\varepsilon_{\mathrm{LN}} > 0$, evaluated in finite-precision floating-point arithmetic $\mathbb{F}_u$ with unit roundoff $u \in \{2^{-24}, 2^{-11}, 2^{-8}\}$ (corresponding to FP32, FP16, BF16). Let $\mathcal{G}$ be the exact functional-equivalence symmetry group of $\mathcal{M}_\theta$ (orthogonal residual-stream rotation, per-head QK/VO gauge, and neuron/head permutations).

An adversary $\mathcal{A}$ has black-box query access to $\mathcal{O}_{\theta, u}(x) = \mathrm{fl}_u(\mathcal{M}_\theta(x))$ on discrete token sequences $x \in \mathcal{V}^T$ (no continuous post-embedding queries). Say $\mathcal{A}$ achieves $(\delta, \eta)$-canonical extraction using $Q$ queries and runtime $R$ if it outputs $\hat{\theta}$ such that
$$\inf_{g \in \mathcal{G}} \|g \cdot \hat{\theta} - \theta\|_\infty \le \delta \qquad \text{with probability at least } 1 - \eta.$$

**Open Questions:**
1. **Information-Theoretic Identifiability Floor Under $(\varepsilon_{\mathrm{LN}}, u)$:** Given fixed LayerNorm constant $\varepsilon_{\mathrm{LN}} > 0$, unit roundoff $u > 0$, and discrete vocabulary embedding matrix $E \in \mathbb{F}_u^{|\mathcal{V}| \times d}$, prove the exact minimum achievable canonical parameter error $\delta_{\min}(L, d, \varepsilon_{\mathrm{LN}}, u)$ below which two non-equivalent parameter vectors $\theta_1, \theta_2$ produce identical finite-precision logits on *all* discrete token sequences $x \in \mathcal{V}^T$ (rendering exact extraction information-theoretically impossible regardless of query budget $Q$).
2. **Polynomial-Time vs. Exponential Depth Barrier in $L$:** Under standard average-case cryptographic or statistical-query (SQ) hardness assumptions (or in the exact algebraic query model with smooth GELU and discrete inputs), determine whether the query complexity $Q(L, d, H, 1/\delta)$ and computational complexity $R(L, d, H, 1/\delta)$ of full-parameter Pre-LN Transformer extraction grow polynomially in depth $L$ or suffer an unavoidable exponential depth barrier $2^{\Omega(L)}$ once discrete token inputs preclude continuous differential layer peeling.

## Known

Cryptanalytic model extraction aims to recover functionally equivalent internal weights of a black-box neural network up to unavoidable functional symmetries. While prior attacks on Transformers assumed either continuous post-embedding vector inputs or idealized FP64 arithmetic, Yi Chen (arXiv:2612.48674) formalizes the realistic **native finite-precision discrete-token full-logits oracle** threat model (FP32, TF32, FP16, BF16) for smooth-GELU, Pre-LN GPT-2-style Transformers. Chen reduces Pre-LN GPT-2 symmetries to an exact $(d - 1)$-dimensional canonical space, proves that LayerNorm's $\varepsilon_{\mathrm{LN}}$ denominator induces an approximate global residual-scale symmetry near the FP32 rounding floor, and designs a five-stage hybrid attack.

Crucially, Chen's empirical and analytical findings expose a sharp fundamental barrier: beyond finite-precision rounding, a **non-convex depth-optimization barrier** limits full-parameter extraction success on 12-layer models even in native FP32, while LayerNorm's $\varepsilon_{\mathrm{LN}}$-induced residual-scale ambiguity interacts with IEEE-754 mantissa precision $u$ (unit roundoff). This raises fundamental cryptanalytic complexity and identifiability questions that remain completely unresolved.

## Sources

- [Full-Parameter Extraction of GPT-2-Style Transformers under Finite-Precision Discrete-Token Queries (arXiv:2612.48674)](https://arxiv.org/abs/2612.48674)
