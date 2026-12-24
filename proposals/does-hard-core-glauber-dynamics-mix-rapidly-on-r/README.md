# Does hard-core Glauber dynamics mix rapidly on random $\Delta$-regular graphs up to the tree reconstruction threshold?

## Question

Fix $\Delta\ge3$. The hard-core model on a graph $G$ at activity $\lambda>0$ gives each independent set $I$ probability proportional to $\lambda^{|I|}$; Glauber dynamics picks a uniform vertex and resamples its occupation from the conditional law. Let $\lambda_r(\Delta)$ be the reconstruction threshold of the hard-core model on the infinite $\Delta$-regular tree for the translation-invariant (fixed-point) Gibbs measure, i.e. for the broadcast chain in which an occupied vertex forces its children to be empty and an empty vertex has each child occupied with probability $R^*/(1+R^*)$, where $R^*(1+R^*)^{\Delta-1}=\lambda$. Is it true that for every $\lambda<\lambda_r(\Delta)$ the Glauber dynamics on a uniformly random $\Delta$-regular graph on $n$ vertices has mixing time polynomial in $n$ with probability $1-o(1)$?

## Known

Göbel, Jenssen, Michelen, Pappik, Perkins and Schiller (A simple proof of rapid mixing on random regular graphs beyond uniqueness, arXiv:2606.27545v1, Section 1): "It is conjectured that the Glauber dynamics mixes rapidly on random Δ-regular graphs all the way up to the reconstruction threshold λ_r(Δ) = log^{2+o(1)}(Δ) ≫ λ_c(Δ)", citing Brightwell and Winkler (2004) and Bhatnagar, Sly and Tetali (2016). Below $\lambda_c(\Delta)$ the dynamics mixes in $O(n\log n)$ on every graph of maximum degree $\Delta$; above it, mixing is exponentially slow on typical random bipartite $\Delta$-regular graphs (Mossel, Weitz and Wormald) and sampling is hard in the worst case (Sly). Chen, Chen, Chen, Yin and Zhang (Rapid Mixing on Random Regular Graphs beyond Uniqueness, arXiv:2504.03406, FOCS 2025) prove rapid mixing on random $\Delta$-regular graphs for $\lambda=O(1/\sqrt\Delta)$; Göbel et al. give a simpler proof. Brightwell and Winkler defined reconstruction through the fixed-point (simple invariant) measure; the supplied formalisation used free-boundary finite trees (whose measures follow the period-2 orbit above $\lambda_c$) and was replaced. Related site entries: the Jerrum colourings conjecture (MATH-AN-PR-0005) and Potts Glauber dynamics below uniqueness (MATH-AN-PR-0043) are different models. arXiv and web searches in December 2026 found no resolution.

## Sources

- [A simple proof of rapid mixing on random regular graphs beyond uniqueness](https://arxiv.org/abs/2606.27545)
- [Rapid Mixing on Random Regular Graphs beyond Uniqueness](https://arxiv.org/abs/2504.03406)
