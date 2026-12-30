# Is strong popularity in modified fractional hedonic games PCW-complete?

## Question

Agents have directed rational valuations $v_{ij}$ encoded in binary. Agent $i$ gets zero in a singleton and $\sum_{j\in S\setminus\{i\}}v_{ij}/(|S|-1)$ in any larger coalition $S$ containing her. A partition wins against another if more agents strictly prefer their own coalition in the former than in the latter. Indifferent agents abstain.

Is deciding whether a partition beats every distinct partition PCW-complete under polynomial many-one reductions? PCW consists of problems reducible to deciding whether a strict Condorcet winner exists among fixed-length binary strings when each voter's numerical score is specified by a polynomial-size Boolean circuit.

## Known

The source establishes PCW-completeness for additive and ordinary fractional hedonic games, and suggests the modified fractional analogue. Membership follows by encoding partitions canonically, assigning invalid strings scores below every valid partition, and computing each agent's preference score by circuit with a common denominator of polynomial bit length.

Hardness needs a transfer that preserves majority comparisons across different coalition sizes. Removing the evaluating agent from the denominator changes those comparisons, even when all pair values stay fixed.

## Sources

- [Complexity of Strong Popularity in Hedonic Games](https://arxiv.org/abs/2607.27277), arXiv:2607.27277 (2026), discussion of modified fractional games following the main complexity results.
