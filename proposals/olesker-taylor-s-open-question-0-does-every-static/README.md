# Olesker-Taylor's Open Question 0: does every static randomised sorter need $\Omega(n(\log n)^2)$ comparisons on some input?

## Question

For a weighted graph $G=([n],w)$ (nonnegative weights on pairs, not all zero) the randomised sorter acts on a list of $n$ labels: each step picks a pair $\{i,j\}$, $i<j$, with probability $w(\{i,j\})/\sum_e w(e)$, independently of the past, and swaps the entries in positions $i$ and $j$ if the entry in position $i$ is larger (otherwise it does nothing). The runtime is the number of steps (comparisons, rejected ones included) until the list is sorted. Is there a constant $c>0$ such that for every $n$ and every weighted graph $G=([n],w)$ there is a list of length $n$ on which the sorter needs at least $c\,n(\log n)^2$ steps with probability tending to $1$ as $n\to\infty$?

## Known

This is Open Question 0 of S. Olesker-Taylor (A Randomised Approach to Distributed Sorting, arXiv:2502.05082v1, February 2025, §1.2): "There exists a constant $c>0$ such that, for all $n\in\mathbb N$ and any weighted graph $G=([n],w)$, there exists a length-$n$ list such that the associated randomised sorter requires at least $c n(\log n)^2$ comparisons to sort", with probability tending to 1 (the author: "It is our (soft) belief that n(log n)^2 is the fastest"). The same paper shows that the harmonic sorter ($w(\{i,j\})\propto1/|j-i|$) sorts every list in order $n(\log n)^2$ steps, in expectation and with polynomially high probability. Bierwirth, Doerr and Lengler (Tight Bounds for Distance-Unbiased Sorting, arXiv:2611.26135v2, November 2026) prove the lower bound for static distance-unbiased rules (any distribution of the distance $j-i$, uniform among pairs at that distance), where the optimal worst-case high-probability runtime is $\Theta(n(\log n)^2)$, and show that time-varying or adaptive distance distributions achieve $\Theta(n(\log n)^2/\log\log n)$. Their §6 states: "The general question posed by Olesker-Taylor remains open for static rules outside the distance-unbiased class: does every fixed distribution over pairs require Ω(n(log n)²) proposed exchanges on some initial permutation with probability tending to one?" arXiv searches (titles sorting with abstracts Olesker; abstracts harmonic sorter; titles randomised/randomized sorting) and a web search in December 2026 found no resolution.

## Sources

- [A Randomised Approach to Distributed Sorting](https://arxiv.org/abs/2502.05082)
- [Tight Bounds for Distance-Unbiased Sorting](https://arxiv.org/abs/2611.26135)
