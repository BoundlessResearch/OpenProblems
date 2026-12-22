# Is finite scaled DS dimension at all scales sufficient for realizable-regression PAC learnability?

## Question

Let $\mathcal H\subseteq[0,1]^{\mathcal X}$ be a class of real-valued predictors with the absolute loss $\ell(a,b)=|a-b|$. Following Definition 10, a finite non-empty $P\subseteq[0,1]^d$ is a $\gamma$-pseudo-cube of dimension $d$ if for every $p\in P$ and direction $i\in[d]$ the hyper-edge $e_{i,p}=\{q\in P:q_j=p_j\ \forall j\ne i\}$ has more than one element and all distinct $q_1,q_2\in e_{i,p}$ satisfy $|q_1(i)-q_2(i)|>\gamma$; a tuple is $\gamma$-DS shattered if $\mathcal H$ projected onto it contains such a pseudo-cube, and $\mathbb D^{\mathrm{DS}}_\gamma(\mathcal H)$ is the maximum size of a $\gamma$-DS-shattered set (Definition 11). Is it true that if $\mathbb D^{\mathrm{DS}}_\gamma(\mathcal H)<\infty$ for all $\gamma\in(0,1)$, then $\mathcal H$ is PAC learnable in the realizable regression setting (over arbitrary domain distributions)?

## Known

Attias, Hanneke, Kalavasis, Karbasi and Velegkas (Optimal Learners for Realizable Regression: PAC Learning and Online Learning, arXiv:2307.03848) introduce the scaled DS dimension (Definitions 10–11), prove that its finiteness is necessary for realizable PAC regression (Theorem 3, Appendix D), and state (abstract, verbatim): "we establish a necessary condition for learnability based on a combinatorial dimension related to the DS dimension, and conjecture that it may also be sufficient in this context." Conjecture 1 (verbatim): "Let $\mathcal H\subseteq[0,1]^{\mathcal X}$. If $\mathbb D^{\mathrm{DS}}_\gamma(\mathcal H)<\infty$ for all $\gamma\in(0,1)$, then $\mathcal H$ is PAC learnable in the realizable regression setting." They note that the one-inclusion-graph (OIG) dimension already characterises realizable PAC regression, but that the multiclass approach of Brukhim–Carmon–Dinur–Moran–Yehudayoff does not extend to show DS sufficiency. Closely related is the multiclass DS-dimension sample-complexity question (site entry CS-H-AI-0008). Two arXiv searches (December 2026) — by title ("realizable regression") and abstract ("DS dimension" with regression) — plus a web search found no 2025–2026 resolution; arXiv:2602.19172 treats online, not PAC, realizable regression.

## Sources

- [Optimal Learners for Realizable Regression: PAC Learning and Online Learning](https://arxiv.org/abs/2307.03848)
