# Non-Transducibility of Surface-Embeddable Graph Classes Under First-Order Transductions

## Question

For closed surfaces (compact $2$-dimensional manifolds without boundary) $\Sigma$ and $\Gamma$, write $\Sigma \preceq \Gamma$ if every graph embeddable in $\Sigma$ is also embeddable in $\Gamma$. Let $\mathcal{E}_\Sigma$ denote the class of finite simple graphs embeddable in $\Sigma$, and write $\mathcal{D} \sqsubseteq_{\mathrm{FO}} \mathcal{C}$ if $\mathcal{D}$ is first-order ($\mathrm{FO}$) transducible from $\mathcal{C}$.

**Conjecture 6 (`arXiv:2501.04166v1`, Section 5):** Let $\Sigma$ and $\Gamma$ be closed surfaces such that $\Sigma \npreceq \Gamma$. Then $\mathcal{E}_\Sigma \not\sqsubseteq_{\mathrm{FO}} \mathcal{E}_\Gamma$.

In particular, when $\Sigma$ is the torus and $\Gamma$ is the sphere, Conjecture 6 specializes to whether the class of toroidal graphs is $\mathrm{FO}$-transducible from the class of planar graphs (`arXiv:2501.04166v1`, Section 5).

## Known

- By the Classification Theorem for Closed Surfaces, every closed surface is homeomorphic to the sphere, an orientable surface $\Sigma_{k \times \mathbf{T}}$ with $k \ge 1$ handles, or a non-orientable surface $\Sigma_{\ell \times \mathbf{P}}$ with $\ell \ge 1$ crosscaps, with natural embeddings $\Sigma_{k \times \mathbf{T}} \preceq \Sigma_{k' \times \mathbf{T}}$ ($k \le k'$), $\Sigma_{\ell \times \mathbf{P}} \preceq \Sigma_{\ell' \times \mathbf{P}}$ ($\ell \le \ell'$), and $\Sigma_{k \times \mathbf{T}} \preceq \Sigma_{(2k+1) \times \mathbf{P}}$ (`arXiv:2501.04166v1`, Section 5).
- Pilipczuk (*Graph classes through the lens of logic*, `arXiv:2501.04166v1`, January 2025, Section 5 *Outlook*) remarks that Conjecture 6 is open even in the simplest nontrivial pair: whether toroidal graphs can be $\mathrm{FO}$-transduced from planar graphs.
- Subsequent 2025–2026 work by Hliněný and Jedelský (*$k$-Planar and Fan-Crossing Drawings and Transductions of Embeddable Graphs*, SOFSEM 2026 / `arXiv:2506.08585v5`, revised September 10, 2026) and Gajarský, Gładkowski, Jedelský, Pilipczuk, and Toruńczyk (*First-order transducibility among classes of sparse graphs*, `arXiv:2505.15655v2`, revised October 5, 2026) studies $\mathrm{FO}$-transducibility among sparse and bounded-drawing classes. Hliněný and Jedelský establish equivalences with monotone fan-crossing drawings and prove that bounded-degree toroidal graphs reduce to bounded-degree $k$-planar questions, while explicitly keeping both the general surface-hierarchy question (`question:hierarchy-genus`) and planar-to-toroidal non-transducibility (`prb:toroid`) open.
- Related conjecture from the same source (`arXiv:2501.04166v1`, Section 5): `B249ccf-TC1254` (Conjecture 7) proposes a combinatorial stepping stone asserting that no constant $k$ makes every toroidal graph a congestion-$k$ depth-$k$ minor of a planar graph.

In the primary source ([arXiv:2501.04166](https://arxiv.org/abs/2501.04166)), the authors state verbatim: "Graph transformations definable in logic can be described using the notion of transductions."

## Sources

- Michał Pilipczuk (2025), *Graph classes through the lens of logic* ([arXiv:2501.04166v1](https://arxiv.org/abs/2501.04166)), Section 5 (Outlook, Conjecture 6).
- Petr Hliněný and Jan Jedelský (2025 / 2026), *$k$-Planar and Fan-Crossing Drawings and Transductions of Embeddable Graphs* (SOFSEM 2026 / [arXiv:2506.08585v5](https://arxiv.org/abs/2506.08585)), Section 1 and Section 5.
- Jakub Gajarský, Jeremi Gładkowski, Jan Jedelský, Michał Pilipczuk, and Szymon Toruńczyk (2025 / 2026), *First-order transducibility among classes of sparse graphs* ([arXiv:2505.15655v2](https://arxiv.org/abs/2505.15655)).
