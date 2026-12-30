# Worst-Case Deterministic In-Place Comparison Sorting in n lg n + O(n) Total Operations

## Question

Consider the standard comparison-based in-place sorting model using $O(1)$ auxiliary words of space, where total operations count element comparisons plus element moves/swaps.

Open problem of Xu and Chick (`arXiv:2607.27040v2`, Section 4): Does there exist a deterministic in-place comparison-based sorting algorithm using $O(1)$ auxiliary words that sorts any input array of $n$ elements in at most $n \lg n + O(n)$ total operations in the worst case?

## Known

- **Information-theoretic lower bound**: Any comparison-based sorting algorithm requires at least $\lg(n!) = n \lg n - O(n)$ comparisons (and thus $n \lg n + \Omega(n)$ total operations) in the worst case.
- **Classical vs. 2026 upper bounds**: Franceschini and Geffert (`cs/0305005`, 2003) gave a deterministic in-place sorting algorithm with $O(n \log n)$ comparisons and $O(n)$ moves, while prior worst-case bounds with leading term $n \lg n$ required $n \lg n + O(n \lg\lg n)$ comparisons and $O(n)$ moves. In `arXiv:2607.27040v2` (updated October 2026), Xu and Chick obtain:
  1. a *randomized* in-place algorithm matching the $n \lg n + O(n)$ total operation bound ($n \lg n + O(n)$ comparisons with exponentially high probability and always $O(n)$ moves); and
  2. a *deterministic* in-place algorithm achieving $n \lg n + O(n \lg^{(t)} n)$ comparisons and $O(tn)$ moves for any integer parameter $2 \le t \le \lg^* n - 1$, yielding $n \lg n + O(n \lg^* n)$ worst-case total operations when $t \approx \lg^* n$.
- **Remaining gap**: As noted in Section 4 of `arXiv:2607.27040v2` (and in contrast to recent entropy-sensitive strictly in-place sorting work such as Gila, Goodrich, and Sridhar, `arXiv:2603.05676v1`, March 2026), the deterministic cache line prevents eliminating the remaining $O(n \lg^* n)$ worst-case overhead down to $O(n)$ deterministically.

In the primary source ([arXiv:2607.27040](https://arxiv.org/abs/2607.27040)), the authors state verbatim: "We present an in-place comparison-based sorting algorithm that sorts an array of $n$ elements using $n\lg n + O(n)$ comparisons with exponentially high probability and always $O(n)$ moves."

## Sources

- Alex Zihan Xu and Stephen Jing Chick, *Near-Optimal In-Place Sorting*, [`arXiv:2607.27040v2`](https://arxiv.org/abs/2607.27040) (October 2026; Section 1 and Section 4).
- Ofek Gila, Michael T. Goodrich, and Vinesh Sridhar, *How to Sort in a Refrigerator: Simple Entropy-Sensitive Strictly In-Place Sorting Algorithms*, [`arXiv:2603.05676v1`](https://arxiv.org/abs/2603.05676) (March 2026).
