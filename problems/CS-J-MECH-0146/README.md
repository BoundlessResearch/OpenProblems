# Can a consistent approval committee rule satisfy PJR with polynomial-time winner computation without neutrality?

## Question

For candidate set $C$, a profile $A$ of $n$ approval sets and $1\le k\le |C|$, a rule returns a nonempty family of size-$k$ committees. Consistency requires that whenever two profiles on the same candidates at the same size have a common winner, the winning family for their concatenation equals the intersection of their winning families.

For each integer $1\le l\le k$, every group of at least $ln/k$ voters approving at least $l$ common candidates must see at least $l$ members of its approval union on every winning committee (PJR). Does a consistent rule satisfying this exist with a polynomial-time algorithm returning one winner from an explicit profile and $k$? Candidate names may matter.

## Known

The paper derives a computational barrier under neutrality and gives an efficient consistent rule satisfying justified representation after dropping neutrality. The latter only supplies the first level of the representation requirement.

This asks whether candidate asymmetry can buy efficient proportional representation for larger cohesive groups while preserving agreement under electorate mergers. It concerns finding one winner, not enumerating all tied committees.

## Sources

- [Consistent and Proportional Approval-Based Multiwinner Rules](https://arxiv.org/abs/2612.37812), arXiv:2612.37812 (2026), Definition 1 and the concluding open question on PJR.
