# Statistical-Computational Gap for Finding Large Independent Sets in Sparse Random r-Uniform Hypergraphs

## Question

Fix uniformity $r \ge 2$ and consider the sparse Erdős–Rényi $r$-uniform hypergraph $H(n, r, p)$ with edge probability $p = d / \binom{n - 1}{r - 1}$ (constant expected vertex degree $d \ge d_0$). For any $\varepsilon > 0$ and all sufficiently large $d$, does every randomized polynomial-time algorithm fail to find, with probability tending to $1$ as $n \to \infty$, an independent set in $H(n, r, p)$ of size at least
$$(1 + \varepsilon) \left(\frac{\ln d}{(r - 1)d}\right)^{\frac{1}{r - 1}} n?$$

While the statistical independence ratio scales larger by a factor of $r^{1/(r-1)}$, the conjectured polynomial-time computational threshold sits at $\left(\frac{\ln d}{(r - 1)d}\right)^{1/(r-1)} n$.

## Known

Dhawan and Wang (*Statistical-Computational Gap for Finding Large Independent Sets in Sparse Random r-Uniform Hypergraphs*, arXiv:2404.03842, *SIAM J. Discrete Math.* 40(1), 2026, Section 1, Conjecture 1) proved algorithmic lower and upper bounds exhibiting a multiplicative factor of $(1/r)^{1/(r-1)}$ between the algorithmic threshold and the existential independence number. Alongside Conjecture 1 they wrote:

> *"We conjecture that this statistical-computational gap of a multiplicative of $(\frac{1}{r})^{1/(r-1)}$ indeed holds for this problem."*

Subsequent progress on overlap-gap-property barriers for sparse random hypergraph independent sets includes Gamarnik, Kızıldağ, and Warnke (2025/2026, arXiv:2504.11450) and Dhawan, Kızıldağ, and Maitra (2025/2026, arXiv:2508.20785), while ruling out all randomized polynomial-time algorithms remains open.

## Lean statement

Formalized cleanly as a standalone Mathlib `v4.36.0` module in `TC1073.lean` as `DriveCurated.Batch204.TC1073.HypergraphIndepSetStatCompGapConjecture`. The file inlines a deterministic one-tape Turing machine and `FP` model (`Language`, `Tape`, `TimeRecognized`, `polyBound`, `P`, `FP`), defines `r`-uniform hypergraphs via `allREdges`, `IsHyperIndep`, canonical bitstring encodings (`allIncTuples`, `encodeRHyperInst`, `decodeVertexSubset`), Erdős–Rényi hypergraph weights (`erdosRenyiHyperProb`, `edgeProb`), `algThreshold`, and randomized success probability `randAlgSuccessProb`, together with three proved sanity theorems (`allREdges_card`, `isHyperIndep_empty`, `isHyperIndep_subset`).

## Sources

- [Statistical-Computational Gap for Finding Large Independent Sets in Sparse Random r-Uniform Hypergraphs (Dhawan and Wang, 2024/2026)](https://arxiv.org/abs/2404.03842)
- [Gamarnik, Kızıldağ, and Warnke (2025/2026, arXiv:2504.11450)](https://arxiv.org/abs/2504.11450)
- [Dhawan, Kızıldağ, and Maitra (2025/2026, arXiv:2508.20785)](https://arxiv.org/abs/2508.20785)
