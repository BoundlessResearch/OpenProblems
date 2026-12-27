# CS-J-FAIR-0032 · Simultaneous alignment for ordered LLM answers

Bin Huang (@benny108). OpenAI Codex assisted with design, drafting and Lean verification.

[Catalog question](https://boundlessresearch.github.io/OpenProblems/brief/CS-J-FAIR-0032.txt) · [Santurkar et al., ICML 2023](https://proceedings.mlr.press/v202/santurkar23a.html)

## Proposed definition

Consider a language model answering survey questions with a shared ordered scale. Use one answer law per prompt, independent of the demographic group used to evaluate it. At every cutoff, require the cumulative probability to lie within each group's declared tolerance of its reference probability. The maximum discrepancy over cutoffs is the Kolmogorov distance. Santurkar et al. motivate the opinion-alignment setting and use a different distance, Wasserstein-1. This proposal makes every threshold event individually auditable.

Represent probabilities in multiples of 1/M for a common positive integer M. The CDF at index zero includes the first category. Taking successive differences recovers the answer probabilities. The drift budget is a pseudometric in mass units across prompts, allowing zero distance for equivalent paraphrases. The budgets and the equivalence judgments are inputs to the guarantee.

A reference index can range over all plausible group laws in a specified uncertainty set. The same policy must satisfy all of them. This gives a population guarantee conditional on coverage of the actual laws by those sets. It does not construct confidence sets from survey data.

## What the statement tests

For every pair of references and cutoff, the gap must fit their two tolerances plus the permitted drift between prompts. The conjectured converse requires one common policy across every group, cutoff and prompt, including unseen prompts. It also asks whether every pointwise lower bound can be attained simultaneously by one such policy.

For example, if two groups assign 20 and 80 units out of 100 to the first category at the same binary question, equal tolerances must reach 30. With just those two references, 50 units meets the bound. At an unmeasured paraphrase with drift budget 5 from that question, the first-category mass must be between 45 and 55.

The construction is motivated by [McShane–Whitney extension](https://ncatlab.org/nlab/files/Barr-WhitneyExtension.pdf). The extra requirements are simultaneous interval constraints and a normalized monotone CDF at every prompt. Feasibility concerns answer distributions. Realizability by a particular trained network and the normative choice of groups remain separate questions.
