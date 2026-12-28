# Can noisy nonadaptive group testing achieve optimal $O(k\log n)$ tests and $O(k\log n)$ decoding time under the general binary symmetric channel?

## Question

In nonadaptive group testing in the sublinear sparsity regime $k = \Theta(n^\alpha)$ with $0 < \alpha < 1$, $k$ of $n$ items are defective and a nonadaptive design matrix prescribes $T$ pooled tests, where each noiseless test outcome is positive iff it contains at least one defective item. Under a general binary symmetric channel $\mathrm{BSC}(q)$ with constant crossover probability $q \in (0, 1/2)$, each test outcome is flipped independently with probability $q$. The information-theoretic lower bound on the number of tests is $\Theta(k\log(n/k))$, which equals $\Theta(k\log n)$ in the sublinear regime $k = \Theta(n^\alpha)$, and reading the test outcomes requires $\Omega(k\log n)$ decoding time. For every constant $q \in (0, 1/2)$ and $k = \Theta(n^\alpha)$ ($0 < \alpha < 1$), is there a nonadaptive group testing scheme that simultaneously achieves the optimal $O(k\log n)$ number of tests and the optimal $O(k\log n)$ decoding complexity while recovering the exact defective set with probability tending to $1$?

## Known

Xiaxin Li and Arya Mazumdar ("Noisy Nonadaptive Group Testing with Binary Splitting: New Test Design and Improvement on Price-Scarlett-Tan's Scheme", arXiv:2410.14566, Oct 2024; v2 Jan 2025) extend the binary-splitting method of Price and Scarlett to noisy settings and improve on the Price–Scarlett–Tan scheme. While polynomial-time decoding with $O(k\log(n/k)) = O(k\log n)$ tests is already known under the general $\mathrm{BSC}(q)$ — for instance, Bit-Mixing Coding (Bondorf et al., arXiv:1904.10102) achieves $O(k^2\log k\log n)$ decoding time, and Li–Mazumdar (`arXiv:2410.14566`) achieve $O(\varepsilon^{-2}k^{1+\varepsilon})$ decoding time for any $\varepsilon > 0$ (and optimal $O(k\log n)$ tests and $O(k\log n)$ decoding time when false negatives are rare, $\rho' = O(k^{-\varepsilon})$) — achieving both $O(k\log n)$ tests and $O(k\log n)$ decoding time simultaneously under the general $\mathrm{BSC}(q)$ remains open. Li and Mazumdar state verbatim in the abstract: "It remains open to achieve these optimals under the general BSC." No arXiv or web search in December 2026 found a resolution.

## Sources

- [Noisy Nonadaptive Group Testing with Binary Splitting: New Test Design and Improvement on Price-Scarlett-Tan's Scheme](https://arxiv.org/abs/2410.14566)
