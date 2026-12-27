# Refutation of Finite-Field Monotonicity for Scalar Linear Multicast Network Coding Over the Ternary Field

**DOI:** [10.5281/zenodo.25675028](https://doi.org/10.5281/zenodo.25675028)

- **Problem ID**: `CS-F-INFO-0022` (`whole` track, `refuted`)
- **Date**: December 27, 2026
- **PDF**: [article.pdf](article.pdf)
- **Proof / Solution Author**: Shaowei Wang (`@ShaoweiWangGZHU`)
- **AI / Automated Prover Disclosure**: Claude Code (Google Gemini, Claude Opus 5.5, Anthropic; no AI authorship)
- **Formalization**: Boundless Research platform (`Boundless.Problems.Zip.MulticastFieldMonotonicity`)
- **Problem Sponsor**: none registered
- **Comparator Verification**: [Cloud verification run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52048495834)

## Abstract

We present a machine-checked Lean 4 refutation of the open conjecture of Sun, Yin, Li, and Long (`arXiv:1401.3075`; Problem `CS-F-INFO-0022`), which asked whether scalar linear multicast solvability over $\mathrm{GF}(3)$ implies scalar linear solvability over every finite field of size greater than $3$ (and more generally for any $\mathrm{GF}(q)$ with $q - 1$ prime). We construct an explicit three-layer acyclic multicast network with $248$ nodes, $715$ edges, and $\omega = 3$ source messages, whose $13$ relay nodes correspond to the points of the projective plane $\mathrm{PG}(2, 3)$ and whose $234$ sink nodes correspond to all non-collinear triples of points in $\mathrm{PG}(2, 3)$. Assigning each relay its homogeneous coordinate vector in $\mathbb{F}_3^3$ gives a scalar linear solution over $\mathrm{GF}(3)$, whereas normalizing a projective frame of four relay vectors and exhaustively verifying all 234 determinant constraints over $\mathrm{GF}(4)$ proves that no scalar linear solution exists over $\mathrm{GF}(4)$.

## BibTeX

```bibtex
@techreport{boundless2026csfinfo0022,
  author      = {{Boundless Research Team}},
  title       = {Refutation of Finite-Field Monotonicity for Scalar Linear Multicast Network Coding Over the Ternary Field},
  institution = {Boundless Research},
  year        = {2026},
  month       = {December},
  note        = {Problem CS-F-INFO-0022 (whole track, refuted). Refutation by Shaowei Wang (@ShaoweiWangGZHU); formalization by Boundless Research; cloud verified in Lean 4},
  doi = {10.5281/zenodo.25675028},
  url = {https://doi.org/10.5281/zenodo.25675028}
}
```
