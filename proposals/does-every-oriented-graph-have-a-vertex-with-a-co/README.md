# Does every oriented graph have a vertex with a complete matching from $N^+(x)$ into $N^{++}(x)$?

## Question

Let $D$ be a finite oriented graph (a loopless digraph with no directed $2$-cycle). For a vertex $x$ let $N^+(x)=\{y:x\to y\}$ be its first out-neighborhood and $N^{++}(x)=\{z\ne x:\ x\not\to z,\ \exists y,\ x\to y\to z\}$ its second out-neighborhood. A complete matching from $N^+(x)$ into $N^{++}(x)$ is an injective map $m:N^+(x)\to N^{++}(x)$ with an arc $y\to m(y)$ for every $y\in N^+(x)$. Does every finite oriented graph contain a vertex $x$ admitting such a complete matching?

## Known

Bai, Li and Park ("Towards a strengthening of the second neighborhood conjecture", arXiv:2607.18047, 20 Jul 2026) "study a stronger property, asking for a vertex $x$ such that there exists a complete matching from $N^+_D(x)$ to $N^{++}_D(x)$". They prove it "for every oriented graph with minimum out-degree at most $5$, and also for every $5$-anti-transitive oriented graph", which implies every oriented planar graph satisfies it; it remains open for general oriented graphs. This is STRICTLY STRONGER than Seymour's original Second Neighborhood Conjecture $|N^{++}(x)|\ge|N^+(x)|$: a complete matching forces that cardinality inequality, but not conversely. Note (skeptical/unverified context): two 2026 preprints — a September 2026 preprint and arXiv:2611.32872 — are reported to claim proofs of the WEAKER cardinality conjecture $|N^{++}(x)|\ge|N^+(x)|$; these claims are unverified here and, even if correct, do NOT resolve the stronger complete-matching version stated above. No prior site entry concerns Seymour's Second Neighborhood Conjecture. arXiv and web searches in December 2026 found no resolution of the matching strengthening.

## Sources

- [Towards a strengthening of the second neighborhood conjecture](https://arxiv.org/abs/2607.18047)
