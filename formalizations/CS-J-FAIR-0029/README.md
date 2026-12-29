# Randomization under exact selection parity

[Fair OP-E4](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0029.json)
asks about zero cost and extremal cost for multiple and overlapping
groups. We study the deterministic premium under exact common selection
rates on a finite population. An example in text evaluation is selecting
documents for review at equal rates across languages and subject tags.
The score for a document is shared by every group containing it.

## Decision problem

An atom has weight w(i) > 0, conditional positive probability p(i)
and selection probability q(i). Group membership is a Boolean matrix.
The group mass must be positive, but membership patterns can overlap.
The parameter t in fair eliminates to k−1 equality constraints, possibly
dependent. Parity refers to selection probabilities. We charge each
atom once in weighted expected binary error. Dividing by total weight
gives an error rate.

The premium is the minimum deterministic error rate minus the minimum
randomized error rate. Both use the same equality constraints. The
deterministic minimum exists by finiteness and feasibility of constants.
See [Agarwal and Deshpande](https://arxiv.org/abs/2406.03142) for the
two-group phenomenon, including their Example 2.8.

## Interpreting the statement

1. Some optimum uses strictly fewer than k probabilities in (0,1).
2. A feasible rule is optimal if and only if no improvement is possible
   by changing at most k probabilities. The alternatives may be fractional.
   Consequently the premium is zero exactly when a feasible binary rule
   passes these tests. For a fixed candidate these are linear programs
   with at most k free decision coordinates. Finding the binary candidate
   can still require a combinatorial search.
3. Every fair rule admits a deterministic fair alternative within strictly
   less than half of total weight in added error.
4. For every k at least two, every size floor and every b below one half,
   a unit-weight instance has premium above b. The two options in witness
   require either a partition or distinct groups with a common intersection.
   The lower bound compares a specific fair rule against all deterministic
   fair rules, which suffices even without optimizing the exhibited rule.

## Exact equality matters

The group sizes in the witnesses are 2h and 2h+1. A common deterministic
rate must be zero or one, although the largest conditional atom is only
1/(2h). Thus a bound vanishing with the largest atom mass needs other
hypotheses if it is to hold under exact equality. The catalogue ledger's
two-atom entry does not specify a rounding convention or provide a source
in the problem JSON. We do not apply it to this setting. A relaxed rate
constraint changes the comparison, as illustrated in the linked paper.

Bin Huang (@benny108). OpenAI Codex assisted with the mathematical
derivation, Lean proofs, verification and writing.
