# Is $1-e/e^{e}\approx0.8206$ the optimal competitive ratio of online bipartite matching with users in uniformly random order?

## Question

The $n$ ads are known; $m$ users arrive in a uniformly random order, each revealing its set of neighbouring ads, and each user must be matched irrevocably to an unmatched neighbour or left unmatched. The graph is chosen adversarially in advance. Is it true that for every $\varepsilon>0$ and all sufficiently large $n,m$ there is a randomised online algorithm whose expected matching size (over its own randomness and the random order) is at least $(1-e/e^{e}-\varepsilon)\,\mathrm{OPT}-\varepsilon\min(n,m)$ on every bipartite graph with $n$ ads and $m$ users, where $\mathrm{OPT}$ is the maximum matching size?

## Known

Chierichetti, Giacchini, Panconesi and Vattani (arXiv:2504.14251, ICALP 2025) show that no algorithm achieves competitive ratio better than $1-e/e^{e}=1-e^{1-e}=0.82062\ldots$ asymptotically, improving the $0.823$ bound of Manshadi, Oveis Gharan and Saberi (2011), on irregular cuckoo hashing instances with $n$ ads and $n$ users and user degree distribution $\Pr[D>d]=1/d$, hence for the IID variants and for adversarial graphs with random user order. In the Conclusion they write "We leave as open questions whether this upper bound is tight in (i) irregular cuckoo hashing instances, in (ii) IID instances with known distribution, in (iii) IID instances with unknown distribution, and in the hardest case, that of (iv) adversarial graphs with users permuted uniformly at random", and call the optimal ratio for random order possibly the most important open problem in the area. The best known algorithm is RANKING with ratio $0.696$ (Mahdian and Yan). A scratch simulation of greedy on the paper construction gives $0.8163n$ at $n=2000$ and $0.8204n$ at $n=20000$ against a maximum matching of about $0.999n$, consistent with the constant. This record states case (iv) in an asymptotic additive-slack form with a known number of users; the exact choice of benchmark and slack is a modelling choice not fixed by the source. Related site entries are CS-H-OL-0056 and CS-H-OL-0101. No improved algorithm or tightness proof was found in arXiv and web searches in December 2026.

## Sources

- [A New Impossibility Result for Online Bipartite Matching Problems](https://arxiv.org/abs/2504.14251)
