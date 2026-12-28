# CS-F-GRPH-0081: A Machine-Verified Proof of the Induced-Tree Lower Bound in Terms of Radius and Minimum Degree for Connected Graphs

**DOI:** [10.5281/zenodo.25718565](https://doi.org/10.5281/zenodo.25718565)

- **Problem ID:** `CS-F-GRPH-0081` (Track: `whole`, Status: `solved`)
- **Upstream Source:** Written on the Wall II, Conjecture 84 (Graffiti.pc) / Google DeepMind Formal Conjectures (`FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean`)
- **Lean 4 Proof Artifact:** `proofs/CS-F-GRPH-0081/Proof.lean` (2,685 lines, commit `607a826667002b668cd59e8fca1a45ce89e3da65`)
- **Cloud Comparator Verification:** https://github.com/BoundlessResearch/OpenProblems/actions/runs/52302440803
- **Proof Author:** Shaowei Wang (`@ShaoweiWangGZHU`)
- **AI Assistance Disclosure:** Google Gemini

## Summary

This technical report presents a complete, machine-verified proof that every finite connected simple graph $G$ with $\delta(G) > 0$ satisfies $\mathrm{tree}(G) \ge 2\,\mathrm{rad}(G)/\delta(G)$. The proof combines the elementary geodesic bound for $\delta(G) \ge 2$ with a machine-verified proof of Fan Chung's theorem ($\mathrm{tree}(G) \ge 2\,\mathrm{rad}(G) - 1$) and the Cut-Vertex Theorem ($\mathrm{tree}(G) \ge 2\,\mathrm{rad}(G)$ whenever $G$ contains a cut vertex).

## Citation (BibTeX)

```bibtex
@techreport{boundless2026csfgrph0081,
  author      = {{Boundless Research Team} and Wang, Shaowei},
  title       = {A Machine-Verified Proof of the Induced-Tree Lower Bound in Terms of Radius and Minimum Degree for Connected Graphs},
  institution = {Boundless Research},
  year        = {2026},
  month       = dec,
  number      = {CS-F-GRPH-0081},
  note        = {Cloud-verified Lean 4 proof (\texttt{proofs/CS-F-GRPH-0081/Proof.lean}); Formal Conjectures / Written on the Wall II, Conjecture 84},
  doi = {10.5281/zenodo.25718565},
  url = {https://doi.org/10.5281/zenodo.25718565}
}
```
