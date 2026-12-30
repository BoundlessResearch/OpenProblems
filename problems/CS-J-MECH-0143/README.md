# Can randomized single-winner voting achieve constant distortion with sublogarithmic value queries per voter?

## Question

Consider single-winner utilitarian voting with $n \ge 1$ voters and $m \ge 2$ alternatives. Voter $i$ has an arbitrary nonnegative real utility $v_i(a)$ for each alternative $a$. The mechanism receives complete strict rankings for free. Ranking $a$ ahead of $b$ requires $v_i(a)\ge v_i(b)$, allowing arbitrary tie-breaking. There is no utility normalization or metric restriction.

An adaptive query to voter $i$ about alternative $a$ returns $v_i(a)$ exactly. The mechanism may randomize both the queries and the selected winner $W$. A budget $k$ limits the queries to **each** voter on every input and every realization of the random coins.

Do there exist a universal constant $C \ge 1$, an integer-valued budget $k(m)=o(\log m)$ and mechanisms for every $n,m$ respecting this budget such that, for every valuation profile and every consistent ranking profile,

$$
\mathbb{E}\left[\sum_{i=1}^n v_i(W)\right]
\ge \frac{1}{C}\max_{a}\sum_{i=1}^n v_i(a) \, ?
$$

The expectation is over the mechanism alone. This formulation also covers the all-zero profile. The question is the constant-distortion threshold singled out in Section 5 of [1], rather than the full distortion curve for every budget.

## Known

For deterministic voting, [1, Section 4, Corollary 4.6] achieves distortion at most $1+\varepsilon$ for any fixed $\varepsilon>0$ with $O(\log m)$ queries per voter. Together with the deterministic lower bound discussed in [1, Section 1.1], this settles the order for deterministic constant distortion. The upper bound carries over to randomized mechanisms. A hard input selected separately for each fixed random seed would not establish the required randomized lower bound.

For one-sided matching, [1, Section 3] establishes a logarithmic threshold even with randomization. The matching feasibility constraint is crucial to that comparison: voters with the same ranking can simply choose their common top alternative in voting, while matching must distribute distinct items. This leaves open whether randomization can reduce the worst individual elicitation burden when a single outcome serves everyone.

Literature check (2025–2026): [1] explicitly poses this question after treating deterministic voting and randomized matching. The rank-sensitive result in [2] concerns a total query budget in a large-electorate setting. Such a bound alone does not supply a worst-case sublogarithmic cap per voter uniformly over all electorate sizes. No resolution of the stated question was identified. The catalogue's CS-J-MECH-0049 concerns ordinal metric costs, not unrestricted utility maximization with cardinal queries.

## Sources

1. Georgios Amanatidis, Aris Filos-Ratsikas and Alexandros A. Voudouris. [Optimal Query-Distortion Tradeoffs for Matching and Voting](https://arxiv.org/abs/2612.16854), 2026. Sections 2 and 5 give the model and open question.
2. Umang Bhaskar, Gunjan Kumar and Soumyajit Pyne. [Near Optimal Bounds on Distortion with Probabilistic Cardinal Information](https://arxiv.org/abs/2612.18390), 2026. Related work on aggregate query complexity.
