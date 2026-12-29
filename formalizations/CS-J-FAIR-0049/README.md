# Accuracy cost of adding false positive parity

[Fair OP-E1](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0049.json)
offers a choice between sample and accuracy cost. We address population
accuracy. We follow the direction in the question text, starting from
equal opportunity and adding the false positive rate constraint.

## Statistical setting

For a binary decision such as document relevance, let P be the total
positive mass and n(i) the joint mass of negatives in group i. All are
positive and sum to one. Every group has a defined true positive rate
(TPR) and false positive rate (FPR). Positive mass can be apportioned
among groups arbitrarily with positive shares since a common TPR t is
required. Error is the total false negative mass P(1-t) plus the sum of
the group false positive masses. An error increase is an accuracy loss.

R(i,t,f) means that the pair of rates (t,f) is available in group i.
The model uses group-aware rules, with independent choice of operating
point in each group. The minimum FPR at TPR t is a(i,t). Every FPR
between that value and t is achievable by mixing with a coin of rate t.
Scaling a decision by u gives TPR ut and FPR at most u times the old
minimum after reoptimizing. Finite scores with randomized decisions
satisfy these conditions. This uses the group ROC perspective of
[Hardt, Price and Srebro](https://arxiv.org/abs/1610.02413).

## Exact comparisons

The FPR tolerance e is a bound on every ordered group difference.
At e = 1 we have equal opportunity, and at e = 0 equalized odds.
For fixed t write M for the largest a(i,t). The first equivalence tests
each budget by replacing group FPRs with max(a(i,t), M-e) and searching
over t. Thus the common TPR can change as the constraint tightens.

The second equivalence characterizes exactly when c extra error suffices
for all models with the given masses at tolerance e. The scalar F in the
test is a possible largest FPR floor. A matching lower bound uses a
binary score with all positives at score one. In a group of smallest
negative mass m, a fraction F of negatives also scores one. Elsewhere
all negatives score zero. The third equivalence gives the sharp cost at
e = 0 as (1-m/N) times min(P,N), where N is total negative mass.

These are results for randomized operating points and population rates.
They do not assume deterministic thresholds, estimate rates from data
or assert that every instance incurs the worst-case accuracy loss.

Bin Huang (@benny108). OpenAI Codex assisted with derivation, Lean
formalization, validation and writing.
