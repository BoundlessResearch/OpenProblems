# Injectivity of Topology Restriction for Extremely Amenable Subgroups under Metrizable Universal Minimal Flows

## Question

Let $(G, \gamma)$ be a Polish topological group, and let $\mathcal{T}_\downarrow(G)$ denote the sup-semilattice of all Hausdorff group topologies on $G$ that are coarser than $\gamma$. For a subgroup $H \le G$, consider the restriction morphism
$$r_H : \mathcal{T}_\downarrow(G) \to \mathcal{T}_\downarrow(H), \qquad \sigma \mapsto \sigma|_H.$$
Following Dikranjan–Megrelishvili and Megrelishvili–Shlossberg, $H$ is called:
- **co-minimal** in $G$ if every $\sigma \in \mathcal{T}_\downarrow(G)$ induces the original quotient topology on the coset space $G/H$ ($\sigma/H = \gamma/H$);
- **inj-key** in $G$ if $r_H : \mathcal{T}_\downarrow(G) \to \mathcal{T}_\downarrow(H)$ is injective (so $H$ distinguishes coarser Hausdorff group topologies on $G$);
- **key** in $G$ if $r_H^{-1}(\gamma|_H) = \{\gamma\}$.

Clearly $\text{co-minimal} \implies \text{inj-key} \implies \text{key}$. Meanwhile, a topological group $H$ is *extremely amenable* if every continuous action of $H$ on a nonempty compact Hausdorff space has a fixed point, and $M(G)$ denotes the universal minimal $G$-flow of $G$.

**Open Problem (`arXiv:2410.17905v3`, Abstract, Question 1.2 & Question 3.12):**
> "It remains an open problem to study Pestov's question in its full generality."

Specifically:
1. *(Pestov's Question 1.2, `arXiv:2410.17905v3`)* Let $G$ be a Polish group with an extremely amenable closed subgroup $H$ such that the universal minimal $G$-flow $M(G)$ is a metrizable completion of $G/H$. Under what conditions is $H$ `inj-key` in $G$? When is $H$ `inj-key` in $G$ without being co-minimal?
2. *(Question 3.12, `arXiv:2410.17905v3`)* Do there exist concrete examples of Polish groups $G$ with metrizable universal minimal flow $M(G) = \widehat{G/H}$ (the completion of $G/H$ under its right uniformity) such that the corresponding extremely amenable subgroup $H$ is **not** `inj-key` in $G$?

## Known

- **Metrizable universal minimal flows and extremely amenable subgroups**: Melleray, Nguyen Van Thé, and Tsankov (*Int. Math. Res. Not. IMRN*, 2016; `arXiv:1404.6167`) and Ben Yaacov, Melleray, and Tsankov (`arXiv:1602.01068v3`, 2017) proved that every Polish group $G$ whose universal minimal flow $M(G)$ is metrizable has a comeagre orbit in $M(G)$, and consequently admits a closed, co-precompact, extremely amenable subgroup $H \le G$ such that $M(G) = \widehat{G/H}$ is the completion of $(G/H, \mathcal{U}_r(G/H))$.
- **Key vs. `inj-key` vs. co-minimal subgroups**: Megrelishvili and Shlossberg (*Forum Math.* 38(1):73–92, 2026 / `arXiv:2309.06785`) formalized `key` and `inj-key` subgroups, proving for example that central co-minimal subgroups yield semilattice isomorphisms $r_H$ (such as for generalized Heisenberg groups and unitriangular matrix groups $UT(n, \mathbb{F})$ over local fields), whereas $\mathbb{Z}^n \le \mathbb{R}^n$ is key (co-compact) yet not `inj-key`.
- **Counterexample showing `inj-key` does not imply co-minimal**: Answering a problem from Megrelishvili–Shlossberg via Pestov's July 2024 suggestion, Megrelishvili (`arXiv:2410.17905v3`, Oct 2024 / rev. May 2026) analyzed $G = \mathrm{Aut}(\mathbb{Q}_0)$ (circular-order-preserving permutations of the rational circle $\mathbb{Q}_0 = \mathbb{Q}/\mathbb{Z}$ with the pointwise topology $\tau_0$) and point stabilizers $H = G_{a_0} \cong \mathrm{Aut}(\mathbb{Q}, \le)$. Here $H$ is extremely amenable (by Pestov's theorem), $\widehat{G/H} = \mathrm{trip}(\mathbb{T}, \mathbb{Q}_0)$ is a metrizable circularly ordered compactification with universal minimal flow $M(G) = \mathrm{split}(\mathbb{T}, \mathbb{Q}_0) = \widehat{G/H} \setminus \mathbb{Q}_0$, the minimum Hausdorff group topology on $G$ is the compact-open topology $\tau_{\mathbb{T}}$ induced from $G \hookrightarrow \mathrm{Homeo}_+(\mathbb{T})$, and $H$ is **`inj-key` in $G$ yet not co-minimal**.
- **Remaining gap**: Neither Megrelishvili (`arXiv:2410.17905v3`) nor subsequent 2025–2026 studies of circularly ordered topological dynamics and compactifications (`arXiv:2512.17314v4`, Nov 2026; Iyer `arXiv:2606.20407v1`, Jun 2026; Sorin `arXiv:2606.24857` / *Sb. Math.* 217(2), 2026) determine general criteria separating `inj-key` from non-`inj-key` extremely amenable subgroups in Polish groups with metrizable $M(G)$.

In the primary source ([arXiv:2410.17905](https://arxiv.org/abs/2410.17905)), the authors state verbatim: "It remains an open problem to study Pestov's question in its full generality."

## Sources

- Michael Megrelishvili (May 2026), *Key subgroups in the Polish group of all automorphisms of the rational circle* ([arXiv:2410.17905v3](https://arxiv.org/abs/2410.17905)), Abstract, Question 1.2, and Question 3.12.
- Michael Megrelishvili and Menachem Shlossberg (2026), *Key subgroups in topological groups*, Forum Mathematicum 38(1):73–92 ([DOI: 10.1515/forum-2023-0418](https://doi.org/10.1515/forum-2023-0418), [arXiv:2309.06785](https://arxiv.org/abs/2309.06785)).
- Julien Melleray, Lionel Nguyen Van Thé, and Todor Tsankov (2016), *Polish groups with metrizable universal minimal flows*, Int. Math. Res. Not. IMRN ([arXiv:1404.6167](https://arxiv.org/abs/1404.6167)).
- Itaï Ben Yaacov, Julien Melleray, and Todor Tsankov (2017), *Metrizable universal minimal flows of Polish groups have a comeagre orbit* ([arXiv:1602.01068v3](https://arxiv.org/abs/1602.01068)).
