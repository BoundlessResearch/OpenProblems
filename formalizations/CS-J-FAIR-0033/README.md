# CS-J-FAIR-0033 · Robust group guarantees over time

[Fair OP-D4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0033.json)
asks for optimal fairness-aware policies in general dynamical systems.
The catalogue leaves the objective open. We choose a common group reward
floor, enforced at every horizon with given group-specific initial credits.
This implies a long-run lower bound on every path and also constrains early
losses. Expected welfare and purely asymptotic objectives are separate questions.

The controller acts before each disturbance. Its policy can use the physical
state, all credits, the candidate rate and the entire past disturbance list
(newest first). A group starts with credit b and after t steps has credit
b plus its cumulative reward minus t times the candidate rate. Negative credit
violates the guarantee. Rewards and transitions may depend on the current state
and action in any continuous way for each disturbance. Actions form a compact
space. The state need not be compact or approach a stable fixed point.

## Statement

- The backward recursion exactly describes finite policy feasibility.
- All histories of a successful policy stay in the intersection of the finite
  viable sets, and this condition suffices. One stationary feedback on the
  augmented state works on that entire intersection.
- Feasible rates form the intersection of all finite rate sets. For nonnegative
  initial credits and uniformly bounded rewards, the infimum of the finite
  maxima is attained over the infinite horizon. Index n denotes n+1 steps
  in horizon and n steps in viable.
- In Trap the unique immediate maximin action gives both groups 2 and
  leads to permanent zero rewards. The other action gives 2 and 1, then
  both groups receive 1 forever. Every positive guarantee requires the
  second action. The optimal rate is 1.

The policy existence result uses compactness and choice. It gives no runtime
bound or measurable selector. The proof applies invariant-set recursion to
the augmented group credits.

## Background and credit

- Liu et al., [Delayed Impact of Fair Machine Learning](https://proceedings.mlr.press/v80/liu18c.html).
- Hashimoto et al., [Fairness Without Demographics in Repeated Loss Minimization](https://proceedings.mlr.press/v80/hashimoto18a.html).
- Bertsekas, [Dynamic Programming, Chapter 6](https://web.mit.edu/dimitrib/www/Bertsekas1987DP.pdf).

Bin Huang (@benny108), assisted by OpenAI Codex in formulation, Lean
implementation, verification and preparation of the submission.
