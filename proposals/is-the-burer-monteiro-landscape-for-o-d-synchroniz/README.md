# Is the Burer-Monteiro landscape for $O(d)$ synchronization benign whenever $\lambda_{\max}(L)/\lambda_{d+1}(L)<2p/(d+1)$?

## Question

Let $L\succeq0$ be an $(nd)\times(nd)$ block matrix with ground-truth orthogonal factor $Z$ (blocks in $O(d)$) satisfying $LZ=0$, and consider the Burer-Monteiro problem $\min_{S}\mathrm{Tr}(S^\top L S)$ over the product Stiefel manifold $\mathrm{St}(d,p)^n$ with $p\ge d+1$. Is every second-order stationary point $S$ globally optimal (i.e. $\mathrm{Tr}(S^\top L S)=0$) whenever $\lambda_{\max}(L)/\lambda_{d+1}(L)<2p/(d+1)$?

## Known

From the source abstract (arXiv:2601.20292):

> "The orthogonal group synchronization problem, which aims to recover a set of $d \times d$ orthogonal matrices from their pairwise noisy products, plays a fundamental role in signal processing, computer vision, and network analysis."


Shuyang Ling (Improved Global Landscape Guarantees for Low-rank Factorization in Synchronization, arXiv:2601.20292v2, 15 Mar 2026, math.OC), Conjecture 2.11, states that the landscape of problem (1.3) is benign if $\lambda_{\max}(L)/\lambda_{d+1}(L)<2p/(d+1)$ with $LZ=0$ and $L\succeq0$, and leaves this question for future work. The bound is proven sharp for $d=1$ (recovering the state-of-the-art Kuramoto-synchronization result) and is established for $d\ge2$ only under a roughly $4\times$ smaller threshold. The Kuramoto model on networks (CS-B-NET-0007) is the $d=1$ special case in spirit but asks a different question. arXiv searches in December 2026 found no resolution.

## Sources

- [Improved Global Landscape Guarantees for Low-rank Factorization in Synchronization](https://arxiv.org/abs/2601.20292)
