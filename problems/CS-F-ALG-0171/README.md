# Deterministic O(k l log k) Clustering Size for Subtrajectory Clustering

## Question

Given a polygonal trajectory $T$ in $\mathbb{R}^d$ with $n$ vertices, complexity parameter $\ell \in \mathbb{N}$, and radius threshold $\Delta > 0$, an $(\ell, \Delta)$-**subtrajectory clustering** is a set $\mathcal{C}$ of center curves, each a polygonal curve of complexity at most $\ell$, such that every point along $T$ belongs to a subtrajectory of $T$ within continuous Fréchet distance at most $\Delta$ of some center in $\mathcal{C}$. Let $k = k_\Delta$ be the minimum number of centers of complexity at most $\ell$ needed to cover $T$ at radius $\Delta$. An algorithm achieves an $(\alpha, \beta)$-**bicriteria approximation** (or $(\ell, \beta\Delta)$-clustering of size $\alpha k$) if it outputs at most $\alpha k$ center curves of complexity at most $\ell$ covering $T$ within continuous Fréchet distance $\beta \Delta$.

**Open Problem (`LIPIcs.ICALP.2025.133` / `arXiv:2402.13117v4`, Section 1, Future work):** *"We think it remains an interesting open problem whether one can obtain a clustering size of $O(k \ell \log k)$ in a deterministic manner."*

## Known

- Brüning, Conradi, and Driemel (2022) gave a randomized algorithm computing an $(\ell, 11\Delta)$-clustering of size $O(k \ell \log k)$ in $\tilde{O}(k n^3)$ expected time and $\tilde{O}(n^3)$ space, relying on $\varepsilon$-net sampling with large hidden constants.
- van der Hoog, van der Horst, and Ophelders (`LIPIcs.ICALP.2025.133` / `arXiv:2402.13117v4`) designed a deterministic $(O(\log n), 4)$-approximation algorithm using $O(n^2 \log n)$ candidate curves, improving upon earlier $O(\log n, 11)$-approximations by Conradi and Driemel.
- In subsequent work (`arXiv:2504.17381`, "Subtrajectory Clustering and Coverage Maximization in Cubic Time, or Better", 2025), Jacobus Conradi and Anne Driemel improved the deterministic running time to $O((n^2 \ell + \sqrt{k_\Delta}\, n^{5/2}) \log^2 n)$, but explicitly noted that they do not reduce the candidate family size and still produce an $(O(\log n), 4)$-approximation (specifically $(96 \ln n + 128, 4)$), leaving deterministic $O(k \ell \log k)$ clustering size open.

## Sources

- Ivor van der Hoog, Thijs van der Horst, and Tim Ophelders, "Faster, Deterministic and Space Efficient Subtrajectory Clustering", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs Vol. 334, pp. 133:1–133:19, [doi:10.4230/LIPIcs.ICALP.2025.133](https://doi.org/10.4230/LIPIcs.ICALP.2025.133); full version [arXiv:2402.13117v4](https://arxiv.org/abs/2402.13117), Section 1 (Future work).
- Jacobus Conradi and Anne Driemel, "Subtrajectory Clustering and Coverage Maximization in Cubic Time, or Better", [arXiv:2504.17381](https://arxiv.org/abs/2504.17381), 2025.
