# The reachable fairness and accuracy frontier for a shared learner

[Fair OP-D5](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0043.json)
asks for matching bounds across tasks and group metrics. The catalogue
references [Wang et al.](https://arxiv.org/abs/2106.02705), who consider
group notions including equal opportunity and equalized odds. Unlike a
task-balancing objective, this formulation retains two separate coordinates
per task. It addresses a statistical decision problem with a finite training
experiment and a finite candidate class.

## Statistical conventions

* S is the set of possible training records, not the number of examples.
  It can be the entire sample at any fixed sample size, a record of labels
  acquired on a benchmark, or a sufficient statistic. W is any set of
  worlds. Each specifies a record distribution and the population error
  and conditional rate tables of the candidate models. No uniform prior
  on worlds or independence of tasks is assumed.
* The learner maps a record to a probability distribution over m+1 joint
  models. The selected model supplies all outputs. Candidate restrictions
  such as a shared text encoder and multiple heads are encoded by the menu.
  Option (Fin m) just singles out one reference action. All laws use the
  same learning rule. The guarantees are in expectation, not simultaneous
  high-probability guarantees for each realized training set.
* Use false for error (one minus accuracy) and true for group disparity.
  Use one event for a positive-class rate or two label strata for equalized
  odds. Rates in strata under comparison must be defined by the application.
  The maximum is over events and all ordered group pairs, including both
  directions. With one constant report this is the worst gap of averaged
  rates. With the entire record and model as report this is the average
  of the realized models' worst gaps. Intermediate reports allow a
  deployment to reveal only the selected model or a coarser class.
* Applications to text assessment can use task-specific positive decision
  rates for relevance and sentiment, for instance. The population rates
  are parameters, not measurements of a particular model here.

## Matching bounds

Each adversarial test chooses a world and task, then either its error or a
group contrast for each report. For any prior on tests, multiply excesses
by the record likelihood, sum over prior atoms, take a minimum over the
shared model at each record and add those minima. A strictly positive value
rules out every learner. Conversely any infeasible vector admits such a
prior. The learner sees the record but does not see the chosen test.
The test is exact even at equality. No least favorable prior is assumed to
exist at a feasible boundary. A budget is efficient precisely when it is
reachable and every componentwise improvement has a strict obstruction.

Helly's theorem in N*m independent probability coordinates reduces the
number of tests needed to N*m+1. The second conjunct of OpenProblem
exhibits a family with exactly that many worlds. Every smaller subfamily
admits a learner meeting every task and metric there. Thus even priors
allowed arbitrary contrasts cannot use fewer tests in general. This is
a support bound, not a claim of efficient optimization over all worlds.

Bin Huang (@benny108). OpenAI Codex assisted with the formulation, proof,
verification and writing.
