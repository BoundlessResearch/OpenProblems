# Sample Complexity and Implicit-Bias Conditions for Exact Minimal-RASP Circuit Recovery from Gradient-Trained Transformers

## Question

Let $f_{\theta}$ be a finite-precision Transformer with $L$ layers, $H$ attention heads, and width $d$ trained by gradient descent with weight decay $\lambda > 0$ on $N$ sequences of length at most $T_{\mathrm{train}}$ drawn from an algorithmic or formal-language task realizable by a Restricted Access Sequence Processing (RASP) program of minimal description length $K^*$. Huang et al. (arXiv:2602.08857v2, ICML 2026) show empirically that trained Transformers can be faithfully re-parameterized as RASP programs and pruned via causal interventions into small sufficient sub-programs. Establish a rigorous learning-theoretic characterization answering: (1) what necessary and sufficient conditions on $(N, T_{\mathrm{train}}, \lambda)$ guarantee that gradient-trained weights lie within $\epsilon$-behavioral equivalence of a minimal-length RASP program of size $O(K^*)$ with high probability; and (2) whether causal-intervention decompilation certifies exact length generalization to all unseen sequence lengths $T > T_{\mathrm{train}}$, or whether there exist RASP-realizable formal languages where minimum-norm Transformer solutions remain exponentially separated from minimal RASP circuits.

## Known

Mechanistic interpretability increasingly seeks to decompile neural networks into symbolic programs such as RASP to verify algorithmic correctness and out-of-distribution length generalization. Huang et al. (arXiv:2602.08857v2, ICML 2026) demonstrate practical Transformer-to-RASP decompilation via causal interventions, leaving open the underlying sample-complexity and implicit-bias guarantees.

## Sources

- [Discovering Interpretable Algorithms by Decompiling Transformers to RASP (arXiv:2602.08857)](https://arxiv.org/abs/2602.08857)
