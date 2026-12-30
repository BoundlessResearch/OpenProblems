# Randomized Communication Complexity Lower Bound for XOR Compositions of Dual Subspace Designs

## Question

Let $f : \mathbb{F}_2^n \to \{0, 1\}$ be the indicator function of a union $\bigcup_{i=1}^{m} V_i$ of $m = 100n$ subspaces $V_i \subseteq \mathbb{F}_2^n$ of dimension $2n/5$ that intersect pairwise trivially ($V_i \cap V_j = \{0\}$ for $i \neq j$) and form an $(n/5, m/10)$-dual subspace design (as constructed probabilistically by Chattopadhyay, Garg, and Sherif, 2020). Does the XOR composition $f \circ \oplus : \mathbb{F}_2^n \times \mathbb{F}_2^n \to \{0, 1\}$, defined by $(x, y) \mapsto f(x \oplus y)$, have linear ($\Omega(n)$) bounded-error randomized communication complexity $R_{1/10}(f \circ \oplus) = \Omega(n)$?

## Known

- Chattopadhyay, Garg, and Sherif (2020) show that their union-of-subspaces functions $f$ achieve $\varepsilon$-approximate Fourier sparsity $O(n^3)$ (and spectral norm $O(n)$) while having randomized parity decision tree complexity $\mathrm{RPDT}_{1/10}(f) = \Omega(n)$, yielding a cubic separation between randomized parity decision tree complexity and approximate sparsity.
- The authors leave open proving a randomized communication complexity lower bound for the XOR composition $f \circ \oplus$, noting that an $\Omega(n)$ lower bound would yield new and improved refutations of the log-approximate-rank conjecture (separating $R(f \circ \oplus) = \Omega(n)$ from $\log \mathrm{rk}_{\approx}(f \circ \oplus) = O(\log n)$).

In the primary source ([arXiv:2009.02717](https://arxiv.org/abs/2009.02717)), the authors state verbatim: "We leave open the problem of proving a randomized communication complexity lower bound for XOR compositions of our examples."

## Sources

- Arkadev Chattopadhyay, Ankit Garg, and Suhail Sherif (2020), *Towards Stronger Counterexamples to the Log-Approximate-Rank Conjecture* ([arXiv:2009.02717v1](https://arxiv.org/abs/2009.02717)), Abstract and Section 6.
