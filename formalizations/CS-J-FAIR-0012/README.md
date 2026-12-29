# Online regret with cumulative parity budgets

[Fair OP-C3](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0012.json)
asks for a tight regret versus group fairness frontier. Here a learner
can carry unused disparity allowance into later rounds. We allow a
separate cumulative limit after every round.

## Game

X is a finite population of input cells with known weights w. For
example, cells may encode categories of documents in a review queue.
Group a has a probability law A a on X. Two monitored groups partition
the population into equal halves. Their laws differ by 2 w(i) v(i)
in each cell with v(i) equal to 1 or -1. Equal halves of a uniform
even population give one example. Additional groups may overlap.

In play the learner announces a signed score q and reserves a charge d
before seeing the entire signed label vector z. The positive prediction
probability is (1+q)/2. The positive label fraction is (1+z)/2.
Weighted expected error is (1-pay w q z)/2. allowed bounds every
ordered difference in group selection probabilities by d. The learner
can reserve exactly the supremum of the differences, or any larger
charge that stays within budget.

The state x holds cumulative signals, s the spent allowance, and b
twice the regret budget plus past signed payoff. At termination b
must cover the payoff of every fixed prediction vector in the box.
The comparator is unrestricted. In contrast, Fair OP-E2 compares
online and batch performance with a shared fixed parity tolerance.

## Exact threshold

Index cumulative limits C(j) by completed rounds with C(0)=0.
Lean uses cap(k)=C(n-k) for k remaining rounds, so cap is antitone.
Only indices from zero to n are read. walk k t is the expected
absolute position of a symmetric walk started at t after k steps.
The recursion level cap n 0 computes

    max over j=0,...,n of walk (n-j) j - C(j).

The first equivalence says this maximum is twice the smallest
attainable regret. For a total budget g the maximum reduces to
max(walk n 0, n-g). The same threshold holds for cumulative limits
C(j)=jγ with g=nγ. This is a prefix-average guarantee, which permits
saving allowance. A separate four-round clause compares equal final
budgets released at different times.

The theorem concerns full feedback and the stated balanced partition
condition. It does not treat bandit feedback. The scalar prediction
potential follows [Cover](https://isl.stanford.edu/~cover/papers/paper3.pdf).
For overlapping subgroup benchmarks see
[Blum and Lykouris](https://arxiv.org/abs/1909.08375).

Bin Huang (@benny108). OpenAI Codex assisted with derivation,
formalization, verification and writing.
