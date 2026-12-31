# Near-Optimal One-Round Locally Differentially Private Euclidean k-Median Clustering

## Question

For Euclidean $k$-median clustering of $n$ points in the unit ball $\mathbb{B}^d \subset \mathbb{R}^d$ under the non-interactive (one-round) $\varepsilon$-local differential privacy ($\varepsilon$-LDP) model, does there exist a polynomial-time algorithm achieving multiplicative approximation ratio $(1 + \alpha) w^*$—arbitrarily close to the best non-private polynomial-time approximation ratio $w^*$—with additive error $\mathrm{poly}(k, d, 1/\varepsilon) \cdot \tilde{O}(\sqrt{n})$? Furthermore, for both one-round $k$-means and $k$-median, can near-optimal approximation ratios be obtained using only private randomness (removing shared public randomness across users)?

## Known

From the source abstract (arXiv:2104.09734):

> "We provide an approximation algorithm for k-means clustering in the one-round (aka non-interactive) local model of differential privacy (DP)."


- Chang, Ghazi, Kumar, and Manurangsi (ICML 2021, `arXiv:2104.09734v2`) achieved $(1 + \alpha) w^*$ multiplicative approximation with additive error $\sqrt{n}\cdot \left((k/\beta)^{O_\alpha(1)} + k\sqrt{d}\right)$ (for $\tilde{O}$ factors in $1/\varepsilon$) in one-round local DP for $k$-means, resolving an open problem of Stemmer (SODA 2020) and leaving the extension to $k$-median in Section 6 because finding a $k$-median cluster center in high dimension cannot simply average points in one round.
- Dupré la Tour, Henzinger, and Saulpic (`arXiv:2406.11649v1`, June 2024, Corollary 4.4 and Appendix G) partially answered this open question by extending Mettu–Plaxton greedy clustering to general $(k, z)$-clustering in one-round pure $\varepsilon$-LDP, obtaining multiplicative approximation $(2^z + \alpha) w^*$—i.e., $(2 + \alpha) w^*$ for $k$-median ($z = 1$)—with additive error $\sqrt{n D} \cdot k^{O_\alpha(1)} \mathrm{polylog}(n) / \varepsilon$ (and reducing the failure-probability dependence in one-round $k$-means).
- Closing the remaining multiplicative gap from $(2 + \alpha) w^*$ down to $(1 + \alpha) w^*$ for one-round local DP Euclidean $k$-median, as well as removing public randomness, remains open.

## Sources

- Alisa Chang, Badih Ghazi, Ravi Kumar, and Pasin Manurangsi, *Locally Private $k$-Means in One Round*, ICML 2021, [`arXiv:2104.09734v2`](https://arxiv.org/abs/2104.09734), Section 6.
- Max Dupré la Tour, Monika Henzinger, and David Saulpic, *Making Old Things New: A Unified Algorithm for Differentially Private Clustering*, [`arXiv:2406.11649v1`](https://arxiv.org/abs/2406.11649), June 2024, Section 1.1, Corollary 4.4, and Appendix G.
