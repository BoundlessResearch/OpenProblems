# Do $\log n$-independent coresets exist for $(k,z)$-clustering in all bounded-scatter-dimension metrics?

## Question

An $\varepsilon$-coreset for $(k,z)$-clustering of a finite metric space is a weighted subset whose weighted clustering cost approximates, within a factor $1\pm\varepsilon$, the true cost of every set of at most $k$ centers. A metric has scatter dimension at most $\lambda(\varepsilon)$ (Abbasi et al.) if no $\varepsilon$-scattered sequence of center/point pairs is longer than $\lambda(\varepsilon)$. Does every finite metric space of scatter dimension at most $\lambda(\varepsilon)$ admit an $\varepsilon$-coreset for $(k,z)$-clustering whose size depends only on $k$, $z$, $\varepsilon$ and $\lambda(\varepsilon)$, and in particular is independent of $\log n$ and of $n$?

## Known

Bhore, Gadekar, Inamdar et al. (arXiv:2504.06980v3, "Coresets for Clustering in Metrics of Bounded Scatter Dimension", Section 4.3) record that the best prior construction gives coresets of size independent of $\log n$ "in most known metric spaces of bounded scatter dimension", but "it is not known to yield such coresets for all metric spaces of bounded scatter dimension", and that their own result "does not answer the open question of [1] in its entirety". The open question is attributed to [1], Abbasi et al., who introduced the scatter dimension. Distinct from the $k$-median / $k$-means streaming lower-bound entry (CS-E-STRM-0016); there is no scatter-dimension coreset entry on the site. arXiv searches in December 2026 found no resolution.

## Sources

- [Coresets for Clustering in Metrics of Bounded Scatter Dimension](https://arxiv.org/abs/2504.06980)
