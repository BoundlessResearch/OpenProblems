# Joint error under demographic parity

[Fair OP-B2](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0019.json)
asks for the exact cost at a finite training size n. Here DP means
demographic parity. A guarantee must specify which population statistics
the learner knows. For one fully known population a fixed optimal rule
needs no training. We therefore index possible populations by u and
require one learner to meet all budgets.

## Sampling and decisions

P u a k y is the conditional probability of prediction input k and
binary label y given group a. Include group in k for group-aware
prediction or use a shared input for group-blind prediction. D u
gives the training observation law. For labeled sampling take S to be
triples (a,k,y) with mass π(u,a) P u a k y for group proportions π.
The general test also allows other observation mechanisms. It takes
the full finite population and observation tables as statistics.

The sample likelihood is the product of n row masses. An entry x(s,k)
in [0,1] is the probability of predicting one after sample s, at input k.
The population selection gap must have absolute value at most e(u) for
each supported sample. Multiplication by the likelihood drops impossible
histories. With e=0 this is exact parity. Risk averages joint error over
training samples. Joint error sums both conditional errors without a
factor of one half.

## Exact finite-sample test

Model.coeff and Model.rhs expand risk and both signs of the selection
constraint into rows. For each nonnegative combination of at most
|S|^n |K| + 1 rows, sum the negative parts (with their negative sign)
of its coefficients. Compare that sum to the combined right side.
Every comparison must hold, and together they suffice. The support
limit applies even to infinite families of possible population tables.

Set e=0 and R(u)=|q1(u)-q0(u)|+c. The equivalence in OpenProblem
decides which corrections c are achievable using only those tables.
The paper derives the equivalent normalized supremum. This criterion
does not optimize over classifiers or assume the unknown law is given
to the learner. The size of the test can grow exponentially with n.

## A sharp correction

In each group the neutral cell has mass d and label equal to the group.
Two signal cells split the remaining mass equally. Exactly one signal
cell is positive, with its identity u shared across groups. A labeled
signal reveals u. Signal.report recovers this bit or reports none.
Lean verifies the report law in both groups. Conditional on a report,
the extra observations can be generated without u for fixed group
proportions, so the paper also gives the full-data reduction.

For 0 ≤ d ≤ 1/2 the base-rate gap is d. With exact parity the smallest
common budget is d+(1-2d)d^n. With no training, d^0=1 even at d=0.
Lean proves the floor, the budget equivalence and the two-sided
formula in the report experiment. We make no sharp-rate claim for
continuous covariates or a positive probability of parity failure.

Related work includes [Zhao and Gordon](https://arxiv.org/abs/1906.08386)
and [Hou and Zhang](https://arxiv.org/abs/2410.16477).

Bin Huang (@benny108). OpenAI Codex assisted with derivation, Lean,
verification and writing.
