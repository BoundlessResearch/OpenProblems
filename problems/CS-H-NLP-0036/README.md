# Expressive Power and Complexity Separation of Semantic-Free Scratch Tokens Versus Semantic Chain-of-Thought in Decoder-Only Transformers

## Question

Alur, Hays, Raghavan, and Shah (arXiv:2509.24125v3, Dec 2025) prove that an arbitrary-depth decoder-only transformer with causal attention masking cannot express inverse permutation recovery (recovering a canonical string $x$ from a prompt containing a permutation $\pi$ and permuted string $\pi(x)$), whereas either removing causal masking (encoder-decoder architecture) or simply appending uninformative ``scratch'' (pause/filler) tokens makes the task representable. Formalize and resolve their conjecture characterizing the non-semantic mechanism of intermediate thinking tokens: for bounded-depth, polynomial-precision decoder-only transformers with $T(n)$ intermediate tokens restricted to a fixed constant alphabet (carrying zero semantic task trace) versus unconstrained chain-of-thought tokens, characterize the exact class of sequence-to-sequence reasoning tasks (such as multi-hop retrieval, group/permutation inversion, and compositional state tracking) where uninformative scratch tokens strictly expand causal-attention expressivity, and prove tight lower bounds separating semantic-free scratch padding from semantic chain-of-thought.

## Known

Distinguishing architectural causal-masking relief via filler tokens from genuine intermediate algorithmic computation clarifies why test-time thinking tokens boost LLM scientific and mathematical reasoning.

As stated in the primary source: "We conjecture that this may suggest an alternative mechanism by which chain-of-thought prompting or, more generally, intermediate ``thinking'' tokens can enable reasoning in large language models, even when these tokens encode no meaningful semantic information (e.g., the results of intermediate computations)."

## Sources

- [The Impossibility of Inverse Permutation Learning in Transformer Models (arXiv:2509.24125)](https://arxiv.org/abs/2509.24125)
