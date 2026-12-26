# Can noisy nonadaptive group testing achieve the optimal number of tests with polynomial-time decoding under the general binary symmetric channel?

## Question

In nonadaptive group testing, $k$ of $n$ items are defective and a design matrix prescribes $T$ pooled tests; test $t$ is positive iff it contains a defective item. Under a binary symmetric channel $\mathrm{BSC}(q)$ with crossover probability $q \in (0, 1/2)$ each test outcome is flipped independently with probability $q$. The information-theoretic lower bound on the number of tests is $\Theta(k\log(n/k))$. Is there, for every $q \in (0, 1/2)$, a nonadaptive design using only $O(k\log(n/k))$ tests together with a polynomial-time decoder that, with probability tending to $1$ over the BSC$(q)$ noise, exactly recovers the defective set -- i.e. can one simultaneously achieve the optimal number of tests and polynomial-time decoding under the general BSC?

## Known

Xiaxin Li and Arya Mazumdar ("Noisy Nonadaptive Group Testing with Binary Splitting: New Test Design and Improvement on Price-Scarlett-Tan's Scheme", arXiv:2410.14566, Oct "2024"; v2 Jan "2025") extend the binary-splitting method of Price and Scarlett to two noisy settings and improve on the Price-Scarlett-Tan scheme, achieving decoding complexity $O(\varepsilon^{-2}K^{1+\varepsilon})$ for the general BSC and near-optimal test count with efficient decoding when false negatives are rare ($\rho' = O(K^{-\varepsilon})$). They state verbatim: "It remains open to achieve these optimals under the general BSC", i.e. optimal test count and optimal (polynomial-time) decoding simultaneously for an arbitrary crossover probability. Earlier near-optimal noisy schemes (GROTESQUE; Bondorf et al., arXiv:1904.10102, with decoding time $O(k^2\log k\log n)$) do not reach the optimal test count with fast decoding. No arXiv or web search in December 2026 found a resolution.

## Sources

- [Noisy Nonadaptive Group Testing with Binary Splitting: New Test Design and Improvement on Price-Scarlett-Tan's Scheme](https://arxiv.org/abs/2410.14566)
