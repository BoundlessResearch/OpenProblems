# Kleene Algebra with Tests automaton normal form equivalence under trace-prefix agreement up to failure

## Question

Let $\simeq_{\mathrm{prefix}}$ denote trace-prefix agreement up to any fault between guarded commands (rather than total-if guarded commands without failure). Under this definition of command equivalence $\simeq$, does the Kleene Algebra with Tests (KAT) automaton normal form theorem (`thm:normEquiv`) still hold—so that for every properly labeled command $c$ and fresh program counter variable $pc$, $\mathrm{addPC}(c); [pc = f] \simeq [pc = \mathrm{lab}(c)]; \mathrm{do}\, \mathit{gcs}\, \mathrm{od}$ remains derivable via KAT reasoning and existing Hoare-style hypotheses without explicitly modeling failure inside FailKAT?

## Known

From the source abstract (arXiv:2212.10338):

> "In relational verification, judicious alignment of computational steps facilitates proof of relations between programs using simple relational assertions."


- Banerjee, Nagasamudram, and Naumann (2023; LMCS 2025) mechanized `thm:normEquiv` in Coq/Rocq using KAT reasoning for well-formed guarded commands satisfying the total-if condition (`enab(gcs) = true` at every conditional), which excludes runtime failure.
- They note that if commands agree on all traces up to any fault, they exhibit the same faults and rewrite rules remain sound, conjecturing that `thm:normEquiv` continues to hold under prefix-up-to-fault equivalence without moving to FailKAT (Mamouras 2017).
- The total-if restriction is maintained in the LMCS 2025 journal revision, leaving the extension to failing guarded commands under KAT prefix equivalence open.

## Sources

- Anindya Banerjee, Ramana Nagasamudram, and David A. Naumann, "Alignment Completeness for Relational Hoare Logics", [arXiv:2212.10338](https://arxiv.org/abs/2212.10338), Jul 2023 (see also [arXiv:2307.10045](https://arxiv.org/abs/2307.10045), Nov 2025).
