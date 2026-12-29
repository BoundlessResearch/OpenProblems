# Pointwise compatibility of seven binary fairness criteria

[Fair OP-B5](https://boundlessresearch.github.io/OpenProblems/data/p/CS-J-FAIR-0042.json)
does not enumerate the standard family. We use the seven group criteria
from [Defrance and De Bie (JAIR, 2025)](https://biblio.ugent.be/publication/01JQXGN267EH3TMK2MB58FPKNN).
The model applies to binary text decisions such as relevance judgments.
It concerns possible population tables, independent of any classifier
architecture or fixed feature distribution.

## Convention

In each group let a, b, c, d be the probabilities of true positives,
false positives, false negatives and true negatives. They are strictly
positive, with a+c equal to the specified base rate and b+d its complement.
The seven quantities below must agree across all groups when selected.

| Symbol | Criterion | Quantity |
| --- | --- | --- |
| D | demographic parity | a+b |
| A | overall accuracy equality | a+d |
| E | equal opportunity | a/(a+c) |
| F | predictive equality | b/(b+d) |
| P | predictive parity | a/(a+b) |
| N | false omission rate parity | c/(c+d) |
| T | treatment equality | c/b |

The Lean statement clears positive denominators. Equalized odds is E and F
together. Predictive parity and false omission rate parity compare both
predicted classes. Continuous score calibration is outside this binary
family. The optional requirement a*d > b*c is equivalent to a strictly
positive difference between true and false positive rates. Without this
requirement every strictly positive table is allowed.

## Pointwise result and prior work

For a fixed prevalence vector, the question is whether at least one table
per group exists. Defrance and De Bie use positive-measure variation in
the entries and the base rates in their Definition 1. The distinctions
matter for D,A,E where the true positive rate must be exactly one half
at unequal prevalences. Our classification does not contradict their
Theorem 1. It covers an arbitrary finite number of groups and separates
informative solutions from ones that can rely on uninformative decisions.

All seven are attainable when the prevalence range is zero. Otherwise the
sets in covered are six triples and six pairs, together with all their
subsets. These are exactly the possibilities under positive skill. Without
requiring skill add all subsets of D,A,E,F. This gives all 128 subset
decisions and identifies every largest subset. The zero-cell boundary is
excluded, as are population groups of prevalence zero or one.

The supporting proof uses cell change signs, explicitly checks all 81 sign
patterns in the Lean kernel, then supplies twelve constructions using a
common parameter across groups. A separate supporting theorem quantifies
the optimal demographic parity tolerance under approximate equalized odds,
a skill floor and bounded conditional rates.

Bin Huang (@benny108). OpenAI Codex assisted with the derivation,
formalization, checks and writing.
