# Formal Representation-Binding Lower Bounds for the Reversal Curse in Autoregressive Transformers

## Question

Wang and Sun (arXiv:2504.01928v2, ICLR 2026) hypothesize that the Reversal Curse in autoregressive transformers stems from two conceptual-binding defects, subject-object representational inconsistency and gradient-induced concept entanglement, and show empirically that a Joint-Embedding Predictive Architecture (JEPA) with disentangled memory layers mitigates reversal failures without data augmentation or non-causal masking, though entanglement still grows with semantic depth. Establish a rigorous mathematical theory resolving their binding-problem conjecture for gradient-trained multi-layer causal transformers over $N$ relational facts $(e_1, r, e_2)$: prove sharp sample-complexity and depth-scaling bounds showing whether subject-object representation alignment and concept-slot disentanglement are both necessary and sufficient for zero-shot reverse recall $p(e_1 \mid e_2, r^{-1})$, and characterize the exact memory-layer capacity needed to prevent depth-scaling entanglement.

## Known

Systematic relational binding is critical for scientific knowledge-graph reasoning and multi-hop deduction in language models; a formal binding theory clarifies when architectural memory overcomes causal next-token generalization barriers.

As stated in the primary source: "In this paper, we conjecture that the Reversal Curse in LLMs is a manifestation of the long-standing binding problem in cognitive science, neuroscience and AI."

## Sources

- [Is the Reversal Curse a Binding Problem? Uncovering Limitations of Transformers from a Basic Generalization Failure (arXiv:2504.01928)](https://arxiv.org/abs/2504.01928)
