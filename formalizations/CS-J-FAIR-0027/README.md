# Sharp fairness transfer bounds for fixed rules

[Fair OP-C8](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0027.json)
asks for matching upper and lower bounds in five task classes. It leaves
the shift metric and the fairness criteria open. This version uses finite
supports and group-conditional total variation (TV), defined as one minus
the total common mass. Results are population statements for fixed rules.
They do not cover retraining, moving score functions or selection ratios.

## Structured

For each group, the law on input records moves by TV at most d or e.
Each record can encode the full query context, a ranking and a focal item.
The gap is the supremum of absolute differences in group means over the
test family of a task. Zero is included in the set of values.

| Task | Test family |
| --- | --- |
| Regression | All upper threshold events on a real prediction. This is the two-sample Kolmogorov distance. |
| Ranking | Exposure of the focal item under a permutation, with any fixed position weights in [0,1]. |
| Clustering | All unions of clusters. This gives TV between the two cluster assignment laws. |
| Dimensionality reduction | Squared reconstruction error for a fixed encoder into fewer coordinates and a fixed decoder. Each record has error at most one. |

The absolute change in gap is bounded by min(1,d+e). For every d and e,
AllTight supplies an instance of each task attaining this bound from
identical source laws. The lower bounds allow arbitrary records within a
group. For example, the ranking result compares exposures over two query
populations, without requiring both records to come from one common list.

## Sequential

Use the kernels induced by a fixed policy, absorbing the state of the
policy into the finite state space. The source and target use the same
start within each group. Every transition row changes by at most d for
one group and e for the other. The fairness gap compares mean terminal
scores in [0,1]. The group-specific scores are fixed across environments.
A finite history can be included in the state, for example to record
whether a document has already been retrieved during a conversation.

The sharp absolute change after n steps is min(1,2-(1-d)^n-(1-e)^n).
ExactSequential requires a zero source gap and equality on three states,
even for unequal radii or when the expression reaches its cap. The
single-process factor is familiar from [Bian and Abate](https://arxiv.org/abs/1701.04547).
The two-group construction balances the source values before separation.
For background on fairness transfer see [Chen et al.](https://arxiv.org/abs/2206.00129).

Bin Huang (@benny108). OpenAI Codex assisted with formulation, proofs,
verification and writing.
