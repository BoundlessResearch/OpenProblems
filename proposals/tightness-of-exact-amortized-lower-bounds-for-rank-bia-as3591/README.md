# Tightness of Exact Amortized Lower Bounds for Rank-Biased Leftist Heaps

## Question

Consider the classical rank-biased (height-biased) leftist heap of Crane and Knuth supporting mergeable priority-queue operations (meld, insert, and delete-min) on heap-ordered binary trees where every node maintains the invariant that the null-path length (rank) of its left child is at least that of its right child. Schoenmakers (arXiv:2411.11051v1, LNCS 15260) proves that weight-biased leftist heaps achieve the exact same amortized complexity bounds as Sleator-Tarjan skew heaps, and establishes the same amortized lower bounds for rank-biased leftist heaps, while leaving tightness open. Prove or disprove whether rank-biased leftist heaps satisfy matching exact amortized upper bounds (including the exact leading constant in $\log_{\phi} n$ for meld, insert, and delete-min) equal to those of skew heaps and weight-biased leftist heaps, or construct an adversarial operation sequence achieving a strictly larger amortized constant factor.

## Known

Mergeable priority queues underpin shortest-path solvers, discrete-event scientific simulations, and verified functional data structures. Schoenmakers (arXiv:2411.11051v1, Nov 2024) resolves exact amortized equivalence between weight-biased leftist heaps and skew heaps, leaving open whether the matching amortized lower bounds for Crane-Knuth rank-biased leftist heaps are tight.

As stated in the primary source: "For rank-biased leftist heaps, we obtain the same amortized lower bounds as for skew heaps, but whether these bounds are tight is left as an open problem."

## Sources

- [Amortized Analysis of Leftist Heaps (arXiv:2411.11051)](https://arxiv.org/abs/2411.11051)
