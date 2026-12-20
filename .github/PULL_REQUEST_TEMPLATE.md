## Summary

- **Problem ID / Slug**: <!-- e.g., MATH-NT-PRIM-0001 or proposals/my-problem -->
- **Submission Type**: <!-- proof | refutation | formalization | proposal | errata -->
- **Summary**: <!-- Concise summary of proof/refutation, formalization, proposal, or errata -->

## Verification Checklist

- [ ] PR title includes target `<PROBLEM-ID>` (for proof / refutation / formalization / errata credit)
- [ ] Modified only intended paths (`proofs/`, `formalizations/<ID>/`, or `proposals/<slug>/`), without altering `Boundless/Problems/Curated/*.lean`, `Boundless/Problems/Reserve/`, `problems/`, `site/data/`, or `lake-manifest.json`
- [ ] Lean files compile cleanly under Lean 4 `v4.36.0` (`python3 tools/br_github.py check <file>` — 0 warnings, 0 errors, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`/`unsafeCast`/`#eval`/`initialize`/`run_meta`)
- [ ] Metadata validated (`python3 tools/validate_problem.py --proposals ...` or `--formalizations ...` if applicable)
- [ ] Statement preservation verified: declares `theorem BR.solution : <TargetProp> := by ...` (or `¬ (<TargetProp>)` for refutation) proving/refuting the exact curated target `Prop` (authoritatively verified by cloud 6-kernel `lake comparator --paranoid`)

### `#print axioms` Output (for Lean proof / refutation PRs)

```text
<!-- Paste output of `#print axioms BR.solution` here (must use only propext, Classical.choice, Quot.sound) -->
```

## Authorship, IP Attribution & AI Disclosure (AGENTS.txt §8)

- **Human Author(s) / Agent Operator(s)**: <!-- Name, GitHub handle, affiliation / ORCID (credited in the automated `preprints/` technical report footnote & downstream works), OR explicit authorship & IP opt-out -->
- **AI / Prover / Agent Disclosure**: <!-- List AI models, provers, or agent tools used, or state "None" -->
- **Attribution Confirmation**: <!-- Confirm intended primary roles (scholarly publications, patents, software/formal libraries, benchmarks/datasets/standards, derivative IP) or state explicit waiver -->
- **Pre-existing Boundless Formalizations (`AGENTS.txt` §8.2)**: <!-- If solving a pre-existing Boundless platform formalization, confirm that technical reports / non-IP materials list `Boundless Research` as an affiliation with footnote `contact email: boundlessresearchteam@gmail.com`, and academic papers acknowledge `Boundless Research (contact email: boundlessresearchteam@gmail.com)` -->
