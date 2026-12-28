# Do all Boolean threshold functions have a polynomial-size nearest neighbor representation with logarithmic resolution?

## Question

Fix the $n$-variable Boolean threshold functions on $\{0,1\}^n$, each given by integer weights $w\in\mathbb{Z}^n$ and a threshold $\theta$ (output $1$ iff $\sum_i w_i x_i \ge \theta$). A nearest neighbor (NN) representation is a finite set of labelled anchors in $\mathbb{Q}^n$ that classifies every input $x\in\{0,1\}^n$ by the label of its closest anchor (Euclidean distance); its size is the number of anchors and its resolution is the maximum number of bits needed for any anchor coordinate. Is it true that there are universal constants so that for every $n$ and every $n$-variable threshold function there is a NN representation of polynomially many anchors in $n$ and resolution $O(\log n)$? (Ties between oppositely labelled nearest anchors are forbidden: $\min_{\mathrm{label}(a)=f(x)}\|x-a\|_2 < \min_{\mathrm{label}(b)\neq f(x)}\|x-b\|_2$; rational coordinates are measured in standard bit-length.)

## Known

Kilic, Sima and Bruck ("Nearest Neighbor Representations of Neurons", arXiv:2402.08748, ISIT 2024) state the open problem verbatim in the abstract: "We conjecture that for all threshold functions, there are NN representations with polynomially large size and logarithmic resolution in $n$." It is classical that two anchors suffice for any threshold function, but the best known resolution for a general 2-anchor representation is $O(n\log n)$; the trade-off between the number of anchors and the resolution is the subject of the paper. They prove the conjecture for the specific threshold functions EQUALITY, COMPARISON and ODD-MAX-BIT, exhibiting representations with a polynomial number of anchors and $O(\log n)$ resolution (whereas these functions need $2$ or $3$ anchors at resolution $O(n)$).Related November 2026 work (arXiv:2611.13787, "Local Modifications of Nearest-Neighbor and Min-Plus Representations") cites Kilic–Sima–Bruck for symmetric functions while leaving general threshold functions open. arXiv title and abstract searches and a web search in December 2026 found no proof or refutation.

## Sources

- [Nearest Neighbor Representations of Neurons](https://arxiv.org/abs/2402.08748)
