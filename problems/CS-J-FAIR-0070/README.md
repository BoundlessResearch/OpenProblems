# Generalization Bounds and Tree-to-Ensemble Fairness Preservation Guarantees for Post-Hoc Pareto Selection in Random Forests

## Question

1. **Non-Linear Tree-to-Ensemble Fairness Transfer**: Because majority-vote or probability-averaged forest predictions are nonlinear aggregations of individual trees, a sub-ensemble built exclusively from individually Pareto-optimal trees need not dominate (or even improve upon) the full forest in group fairness. Characterize necessary and sufficient correlation and margin conditions on a trained tree collection $\{h_1, \dots, h_B\}$ under which selecting the first $k$ individual-tree Pareto fronts provably achieves a lower population group-fairness violation than both the full forest and random subsets of equal size for demographic parity, equalized odds, and predictive parity.
2. **Finite-Sample Generalization and Pareto-Frontier Approximation without Test-Time Sensitive Attributes**: Given a fixed pre-trained forest of $B$ trees and a validation sample of size $m$ containing sensitive attributes, establish tight finite-sample generalization bounds for the true accuracy-fairness Pareto frontier of post-hoc tree sub-ensembles, and determine the fundamental approximation gap between the optimal post-hoc tree subset (which needs no test-time sensitive attributes) and the Bayes-optimal fair classifier over the convex hull of the forest.

## Known

Most fairness-aware learning methods either require sensitive attributes at inference time (e.g., group-specific thresholding) or require retraining a separate model for each fairness-accuracy operating point (e.g., reweighing or reductions). In `arXiv:2612.41119v1`, Pelegrina et al. introduce FairFront, which takes a single pre-trained random forest of $B$ trees, scores each individual tree on validation accuracy and a chosen group fairness metric, sorts trees into non-dominated Pareto fronts, and forms sub-ensembles from the top fronts in $1\%$ to $7\%$ extra compute without requiring sensitive attributes at prediction time. Across five datasets and seven fairness measures ($150$ splits each), FairFront outperforms equal-sized random tree subsets on $32/35$ dataset-measure pairs (and cuts violations by $10\%$ to $33\%$ on Adult and LSAC at $0.2$ to $0.6$ accuracy points), with gains concentrated when single-tree fairness scores generalize to unseen data.

This post-hoc sub-ensemble paradigm exposes two fundamental open theoretical questions in algorithmic fairness, as formulated in the Question section above.

## Sources

- [Post-hoc Pareto selection of trees for fairness-aware random forests (arXiv:2612.41119)](https://arxiv.org/abs/2612.41119)
