# Does the O(k/n) estimation rate hold for every data-dependent k-heavy-hitter neighborhood event?

## Question

Let $D$ be an unknown distribution over a finite domain $\mathcal{X}$ and let $S\sim D^n$ be an i.i.d. sample. For a multiplicity $k\ge 1$ let $c_k(S)$ be the set of points occurring exactly $k$ times in $S$ (the $k$-heavy hitters). For a fixed neighborhood function $N:\mathcal{X}\to 2^{\mathcal{X}}$, consider the data-dependent event $G(S)=\bigcup_{x\in c_k(S)} N(x)$. The event is $\gamma(n)$-estimatable if there is an estimator $\hat p$, a function of the sample alone, with $\mathbb{E}_{S\sim D^n}\,[(\hat p(S)-D(G(S)))^2]\le\gamma(n)$ for every $D$, where $D(G(S))=\Pr_{y\sim D}[y\in G(S)]$. Does the rate $O(k/n)$ hold for every neighborhood function - i.e. is there a universal constant $C$ with $\gamma(n)\le Ck/n$ for every $k$, every $N$ and every $n$?

## Known

Feldman, Kale, Raman, Talwar and Tewari, "A Unified Framework for Probability Estimation of Data-Dependent Events" (arXiv:2610.41244, 30 Oct 2026), give a unified framework for estimating the probability a distribution assigns to a sample-dependent event. In Section 5 their Theorem 5.7 proves, for the heavy-hitter neighborhood event $G(S)=\bigcup_{x\in c_k(S)} N(x)$ with any neighborhood function $N$, the bound $\gamma_{\mathcal{G}}(n)\le(3k+2\ln n+2)/n$, so $G$ is $O((k+\log n)/n)$-estimatable via the leave-one-out estimator. They then write, verbatim: "Unlike Lemma 5.6, this result has an additional $\log n$ term, and we leave whether the rate $O(k/n)$ holds for every neighborhood function as an open question." For the plain heavy-hitter set $c_k(S)$ itself (Lemma 5.6 gives $\gamma(n)\le(2k+1)/n$), the clean $O(k/n)$ rate is classical (McAllester and Schapire, 2000); the open question is whether the extra $\log n$ factor can be removed once an arbitrary neighborhood function is applied. A December 2026 arXiv and web search found no resolution; the follow-up "Data-Dependent Probability Estimation via Sample Amplification" (arXiv:2611.28399) studies a different aspect (domain-size thresholds for estimability) and does not settle this rate.

## Sources

- [A Unified Framework for Probability Estimation of Data-Dependent Events](https://arxiv.org/abs/2610.41244)
