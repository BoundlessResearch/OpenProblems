# Decidability of the Language Equational Theory of Kleene Algebra with Intersection and Empty-Word Complement

## Question

Consider the signature of Kleene algebra with complement $\mathcal{S} = \{1, 0, {;}, {+}, {^*}, {^-}\}$, where language models $\mathrm{lang}_X$ over an alphabet $X$ interpret terms in $\wp(X^*)$ with $1^{\mathrm{lang}_X} = \{\varepsilon\}$, $0^{\mathrm{lang}_X} = \emptyset$, sequential composition ${;}$, union ${+}$, Kleene star ${^*}$, and language complement $L^- = X^* \setminus L$. Let $\mathrm{KA}\{1^-, \cap\}$ denote the fragment generated from variables $y \in V$, constants $0, 1, 1^-$ (where $1^- = X^+ = X^* \setminus \{\varepsilon\}$), and the operations ${;}, {+}, {^*}, {\cap}$.

Is the equational theory of $\mathrm{KA}\{1^-, \cap\}$ with respect to all language models ($\mathrm{LANG} = \bigcup_X \mathrm{LANG}_X$) decidable, and what is its exact computational complexity?

## Known

From the source abstract (arXiv:2411.16397):

> "We investigate the equational theory for Kleene algebra terms with variable complements and constant complements -- (language) complement where it applies only to variables or constants -- w.r.t."


- **Full complement and variable complements ($\Pi^0_1$-complete):** Over $\mathrm{LANG}$, Nakamura (CSL 2025, Theorem 4.12 and Corollary 3.4) showed via a reduction from the quantifier-free theory using relational sub-models $\mathrm{RSUB}$ that the equational theory is $\Pi^0_1$-complete (hence undecidable) for full $\mathrm{KA}\{^-\}$, for $\mathrm{KA}\{x^-, \cap\}$ (with variable complements and intersection), and for star-free $\mathrm{KA}\{^-\}$ without Kleene star.
- **Tractable fragments without full complement:** Over $\mathrm{LANG}$, the equational theory is $\mathrm{PSPACE}$-complete for $\mathrm{KA}$ (regular expression equivalence) and for $\mathrm{KA}\{x^-, 1^-, \top\}$ (Theorem 6.10), and $\mathrm{EXPSPACE}$-complete for $\mathrm{KA}\{\cap\}$ (Kleene lattices with intersection).
- **Relational vs. language semantics for $\mathrm{KA}\{1^-, \cap\}$:** While the equational theory of $\mathrm{KA}\{1^-, \cap\}$ is $\Pi^0_1$-complete with respect to arbitrary relational models $\mathrm{REL}$, and $\mathrm{EXPSPACE}$-complete under the standard valuation $\{v_{\mathrm{st}}\}$ on $\mathrm{RSUB}$ (Table 1 of CSL 2025), decidability and complexity over $\mathrm{LANG}$ remain open in CSL 2025 (Section 7, p. 37:16; HAL extended version `hal-04455882v2`), as well as across subsequent 2025–2026 work (`arXiv:2411.16397v1`, `arXiv:2504.20415v1`, `arXiv:2512.22930v3` at FSCD 2026).

## Sources

- Yoshiki Nakamura, *Finite Relational Semantics for Language Kleene Algebra with Complement*, 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs Vol. 326, Article 37, pp. 37:1–37:23, Table 1 & Section 7: https://drops.dagstuhl.de/storage/00lipics/lipics-vol326-csl2025/LIPIcs.CSL.2025.37/LIPIcs.CSL.2025.37.pdf
- Yoshiki Nakamura, *Finite Relational Semantics for Language Kleene Algebra with Complement (Full Version)*, HAL `hal-04455882v2`: https://hal.science/hal-04455882v2/document
