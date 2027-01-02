# Worst-Case Linear-Time Longest Unbordered Factor Computation Over General Comparison-Only Alphabets

## Question

Resolve the open problem **Worst-Case Linear-Time Longest Unbordered Factor Computation Over General Comparison-Only Alphabets** in String Algorithms and Combinatorics on Words. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch748D4D6.Domain6.TC3249_ComparisonOnlyLinearLongestUnborderedFactor` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3249` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Takuya Mieno (2026-11-09), arXiv:2611.12146v1 [cs.DS], Longest Unbordered Factors in Linear Time (https://arxiv.org/abs/2611.12146) in String Algorithms and Combinatorics on Words.

Background from the primary source abstract: A border of a string is a nonempty proper prefix that is also a suffix. A string is unbordered if it has no border. The length of a longest unbordered factor is closely related to the smallest period of the string. While the smallest period can be computed in linear time, the best previously known algorithm for computing a longest unbordered factor takes $O(n \log n)$ worst-case time for a string of length $n$. Whether this computational problem can be solved in worst-case linear time has remained open. In this paper, we resolve this open problem for integer alphabets of size $n^{O(1)}$ by presenting an algorithm that computes all occurrences of longest unbordered factors in $O(n)$ worst-case time. Our algorithm uses a combinatorial property of longest unbordered factors and scans the input string in both directions to capture all occurrences achieving the global maximum without computing the local maximum at every starting position.

Verbatim excerpt from the primary source abstract: "Our algorithm uses a combinatorial property of longest unbordered factors and scans the input string in both directions to capture all occurrences achieving the global maximum without computing the local maximum at every starting position."

## Sources

- [Longest Unbordered Factors in Linear Time (arXiv:2611.12146)](https://arxiv.org/abs/2611.12146)
