# Finite-sample Hausdorff risk for partially identified sets

[Causal B4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-H-CI-0050.json)
asks for the minimax risk of estimating a set and how centre error and
width error combine. We consider a scalar estimand and the expected
Hausdorff distance, without a separate coverage requirement.

## Experiment and target

U indexes population models. S is the whole finite sample space at the
chosen sample size, and L u is the probability mass function on S.
For n independent categorical records one takes the product likelihood.
The theorem does not require independence. A possible application is
a finite audit of error-prone text labels in a causal analysis.

T u is the known target map, evaluated at the unknown population. In
partial identification it sends an observable law to all estimand values
allowed by the maintained assumptions and that law. This includes
unions. Equivalently one can pass the image of each observational
equivalence class under the scalar estimand. The general comparison
also works for targets without this invariance.

## Reading the clauses

* For arbitrary nonempty compact targets, possible asks for a deterministic
  compact report at each sample. The nonnegative numbers b(u,s) bound
  both directed distances with expected budget r at every u. Compactness
  makes near equivalent to Hausdorff distance at most b(u,s). The test
  geometric eliminates the report by intersecting the closed target
  neighbourhoods and testing the reverse inclusions. No convex hull is
  taken in this clause.
* For uniformly bounded intervals, passing to the hull of a compact
  report cannot increase loss. The Hausdorff distance is absolute centre
  error plus absolute radius error. This charges overestimation and
  underestimation of the width equally. The Boolean coordinates false
  and true denote centre and radius. A real radius estimate can be
  replaced by its absolute value with no increase in either loss.
* The minimax risk is at most r exactly when profile holds. Prior weights
  need not sum to one because the comparison is homogeneous. A single
  prior suffices to witness a failed budget, with support at most 2N+1
  for N possible samples. For each sample and each coordinate the
  posterior absolute loss has a minimizer at a support value. Thus pick
  can search a finite list. The two coordinates may use different
  medians but must use the same prior.
* Example.bound uses four states, observed exactly unless erased with
  probability q. Separate errors for the centre and radius each have
  minimax risk aq in both families. The joint risks are 2aq and aq.
  With q equal to the nth power of a single-record erasure probability
  this also describes repeated independent observations. At q=1 this
  is a decision-theoretic limit with identical sample laws, not four
  distinct identified sets of one common observable law.

For background see [Wood-Doughty et al.](https://aclanthology.org/D18-1488/)
and [Finkelstein et al.](https://proceedings.mlr.press/v161/finkelstein21b.html).
The separation proof adapts our own finite-risk arguments for Causal
A2 to absolute loss. The compact-set criterion and the median and
sharpness arguments are specific to this problem.

Bin Huang (@benny108). OpenAI Codex assisted with mathematical
derivation, Lean implementation, verification and writing.
