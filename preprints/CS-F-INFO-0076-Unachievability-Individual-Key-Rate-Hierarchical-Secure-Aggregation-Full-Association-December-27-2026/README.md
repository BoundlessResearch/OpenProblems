# Unachievability of the Individual Key Rate 1/K for Hierarchical Secure Aggregation with Full Association

**DOI:** [10.5281/zenodo.25673809](https://doi.org/10.5281/zenodo.25673809)

- **Problem ID**: `CS-F-INFO-0076` (`whole` track, `solved`)
- **Date**: December 27, 2026
- **PDF**: [article.pdf](article.pdf)
- **Proof / Solution Author**: Shaowei Wang (`@ShaoweiWangGZHU`)
- **AI / Automated Prover Disclosure**: Claude Code (Google Gemini, Claude Opus 5.5, Anthropic; no AI authorship)
- **Formalization**: Boundless Research platform (`Boundless.Problems.Curated.HierarchicalSecureAggregationFullAssociation`)
- **Problem Sponsor**: none registered
- **Comparator Verification**: [Cloud verification run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032893569)

## Abstract

We present a machine-checked Lean 4 proof resolving the open conjecture of Zhang, Li, Wan, Sun, Ji, and Caire (arXiv:2503.04564, Section V-B) on hierarchical secure aggregation with full user-relay association ($B = K$). For every $K \ge 3$, every finite field $F$, and every message length $L \ge 1$, no hierarchical secure aggregation scheme can simultaneously satisfy correctness, relay security, and the target rate tuple $(R_X, R_Y, R_Z) = (1, 1, 1/K)$—even without imposing server security. The proof combines single-user encoder bijectivity, relay-security surjectivity, a global dimension double-counting saturation showing $K L_Z = L$, and a single-user key-perturbation collision that contradicts key-to-view injectivity at a fixed relay.

## BibTeX

```bibtex
@techreport{boundless2026csfinfo0076,
  author      = {{Boundless Research Team}},
  title       = {Unachievability of the Individual Key Rate 1/K for Hierarchical Secure Aggregation with Full Association},
  institution = {Boundless Research},
  year        = {2026},
  month       = {December},
  note        = {Problem CS-F-INFO-0076 (whole track, solved). Proof by Shaowei Wang (@ShaoweiWangGZHU); formalization by Boundless Research; cloud verified in Lean 4},
  doi = {10.5281/zenodo.25673809},
  url = {https://doi.org/10.5281/zenodo.25673809}
}
```
