# Refutation of DA Language Closure Under Ordered Immediate-Observation Population Protocol Reachability

**DOI:** [10.5281/zenodo.25673827](https://doi.org/10.5281/zenodo.25673827)

- **Problem ID**: `CS-A-DIST-0010` (`whole` track, `refuted`)
- **Date**: December 27, 2026
- **PDF**: [article.pdf](article.pdf)
- **Proof / Solution Author**: Shaowei Wang (`@ShaoweiWangGZHU`)
- **AI / Automated Prover Disclosure**: Claude Code (Google Gemini, Claude Opus 5.5, Anthropic; no AI authorship)
- **Formalization**: Boundless Research platform (`Boundless.Problems.ReserveLean.W40OrderedPopulation`)
- **Problem Sponsor**: none registered
- **Comparator Verification**: [Cloud verification run](https://github.com/BoundlessResearch/OpenProblems/actions/runs/52032931247)

## Abstract

We present a machine-checked Lean 4 refutation of Conjecture 38 from *Population Protocols over Ordered Agents* (ICALP 2026; Problem `CS-A-DIST-0010`), which asked whether the forward reachability set $\mathrm{Post}^*(\mathcal{R}, L)$ of a **DA**-recognizable language $L$ under an unordered immediate-observation population protocol $\mathcal{R}$ is always **DA**-recognizable. Using a four-state alphabet $\{0,1,2,3\}$, a single unordered immediate-observation rule $r_0 = (2, 1 \to 0, 1)$, and an explicit six-element **DA** monoid $M_0$ recognizing the language $L_0$, we prove that $\mathrm{Post}^*(\{r_0\}, L_0)$ cannot be recognized by any finite **DA** monoid. The obstruction combines a local adjacency invariant preserved by $r_0$ with the defining **DA** identity $(xy)^e x (xy)^e = (xy)^e$ applied to periodic words $(1,0,3)^e$.

## BibTeX

```bibtex
@techreport{boundless2026csadist0010,
  author      = {{Boundless Research Team}},
  title       = {Refutation of DA Language Closure Under Ordered Immediate-Observation Population Protocol Reachability},
  institution = {Boundless Research},
  year        = {2026},
  month       = {December},
  note        = {Problem CS-A-DIST-0010 (whole track, refuted). Refutation by Shaowei Wang (@ShaoweiWangGZHU); formalization by Boundless Research; cloud verified in Lean 4},
  doi = {10.5281/zenodo.25673827},
  url = {https://doi.org/10.5281/zenodo.25673827}
}
```
