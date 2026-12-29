# CS-J-FAIR-0024 · Passive pairwise document ranking

Bin Huang (@benny108), assisted by OpenAI Codex in formulation, mathematical analysis, drafting and Lean checks.

[Fair OP-A2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0024.json) asks for matching statistical bounds on learning a distribution over rankings under group constraints. Its background singles out passive comparisons. The catalogue ledger also lists results for relevance observations. We study a different observation model in which each record reveals one pair and a single noisy preference. The catalogue leaves the design and utility open. This submission proposes a precise minimax question for that setting.

## Experiment

For a fixed retrieval query, there are g ≥ 2 document groups. Each has k·m documents, where k ≥ 1 and m ≥ 2. A ranking displays K = k·g distinct documents out of N = K·m. Slot (r,j) is the position numbered r·g+j starting at zero. A document ((r,j),l) belongs to group j. Its indices impose no ordering or restrictions on which documents can be displayed together.

Each of n ≥ 1 observations independently selects two documents uniformly with replacement. Both identities and one binary preference are logged. Reversing the order complements the win probability. Self-comparisons are fair coins. Preferences may be cyclic. A document's Borda score is its win probability against an independent uniform opponent. A policy's population value averages the Borda scores at the displayed positions using known weights between 1/2 and 2 with mean one. The learner observes neither scores nor probabilities.

A policy is a finite rational mixture of injective ordered lists. At each rank, each group's marginal probability must be within ε/g of 1/g. At ε = 0 this gives equal expected representation in every prefix and equal exposure under any common attention profile. At ε ≥ g−1 all policies qualify. Fairness applies to the distribution returned on each training sample. Randomness in training can be folded into the output mixture for expected utility and these linear constraints.

## Proposed rate

Write R = min{1, N·⌊log₂ m⌋/n}. The conjectured expected value gap is of order √R. The Lean statement squares the expected gap to keep all computations rational. Constants are common to every choice of dimensions, rational tolerance and allowed attention profile.

- The learner in the upper bound must work against every reciprocal matrix and every fair comparator. The positive part makes comparison with weaker policies harmless.
- For every learner the lower bound asks for a hard matrix with all probabilities in [1/4,3/4]. The comparator must be exactly fair and maximize utility even among unrestricted policies. This isolates information loss under passive sampling.
- The proposed lower family assigns one unknown preferred document per block (r,j). A cyclic rotation of the g groups at every row displays all preferred documents while balancing each position. The statistical difficulty is to bound how much attention a learner can assign to the hidden documents from passive comparisons.

The question is limited to balanced pools, the specified display depths, and passive uniform sampling. It does not posit a rate for arbitrary logging propensities or for active querying.

## Related work

[Singh and Joachims](https://arxiv.org/abs/1802.07281) motivate fairness constraints on randomized rankings through exposure. [Shah and Wainwright](https://arxiv.org/abs/1512.08949) analyze recovery from pairwise comparisons, including approximate top-set recovery. Here the loss is expected population utility against a fair ranking policy with no score-gap assumption. [Heckel et al.](https://arxiv.org/abs/1801.01253) study approximate ranking with active comparisons. These papers motivate the choices above. The proposed joint rate is a conjecture submitted for statement review.
