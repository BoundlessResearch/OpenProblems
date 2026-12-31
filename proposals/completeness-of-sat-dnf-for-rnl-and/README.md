# Completeness of SAT-DNF for rNL and #DNF for SpanL

## Question

Let $\mathrm{rNL}$ denote the class of binary $p$-relations $R \subseteq \Sigma^* \times \{0,1\}^*$ computable by polynomial-time, $O(\log |x|)$-work-space nondeterministic Turing transducers with a write-only output tape (equivalently, with uniform witness length per input $x$). Two $p$-relations $R$ and $S$ satisfy a polynomial-time *witness-equality reduction* if there exists $f \in \mathrm{FP}$ such that $W_R(x) = W_S(f(x))$ for every input $x$ (where $W_R(x) = \{w \mid R(x, w)\}$). Let $\mathrm{SAT\text{-}DNF}$ be the relation pairing a propositional DNF formula $\varphi$ over $n$ variables with its satisfying truth assignments $w \in \{0,1\}^n$.

**Open Problem (`arXiv:1906.09226v4`, Section 4.1 & Section 6):** Is $\mathrm{SAT\text{-}DNF}$ complete for $\mathrm{rNL}$ under polynomial-time witness-equality reductions (and consequently, is `#DNF` complete for $\mathrm{SpanL}$ under polynomial-time parsimonious reductions)?

## Known

From the source abstract (arXiv:1906.09226):

> "In this work, we study two simple yet general complexity classes, based on logspace Turing machines, which provide a unifying framework for efficient query evaluation in areas like information extraction and graph databases, among others."

- Arenas, Croquevielle, Jayaram, and Riveros (`arXiv:1906.09226v4`, PODS 2019 / *J. ACM* 2021) proved that every counting problem in $\mathrm{SpanL}$ (and in particular `#NFA`) admits an FPRAS, uniform witness generation, and efficient enumeration, via reductions inside $\mathrm{rNL}$.
- They showed that `#DNF` is in $\mathrm{SpanL}$ (indeed $\mathrm{SAT\text{-}DNF} \in \mathrm{rNL}$) and observed that witness-equality completeness of $\mathrm{SAT\text{-}DNF}$ for $\mathrm{rNL}$ would directly establish $\mathrm{SpanL}$-completeness of `#DNF` under polynomial-time parsimonious reductions, leaving this completeness question open.
- **2025–2026 literature freshness check**: Subsequent work on DNF counting complexity—including Bannach, Demaine, Gomez, and Hecher (`arXiv:2506.06716`, June 2025, *#P is Sandwiched by One and Two #2DNF Calls: Is Subtraction Stronger Than We Thought?*)—confirms that `#DNF` is still not known to be complete for $\mathrm{SpanL}$ (or $\mathrm{totP}$) under parsimonious reductions, and witness-equality completeness of $\mathrm{SAT\text{-}DNF}$ for $\mathrm{rNL}$ remains open.

## Sources

- Marcelo Arenas, Luis Alberto Croquevielle, Rajesh Jayaram, and Cristian Riveros, "#NFA admits an FPRAS: Efficient Enumeration, Counting, and Uniform Generation for Logspace Classes", [arXiv:1906.09226v4](https://arxiv.org/abs/1906.09226), Jun 2021 (PODS 2019 / *J. ACM* 2021), Section 2, Section 4.1 (`cde.tex`), and Conclusions.
- Max Bannach, Erik D. Demaine, Timothy Gomez, and Markus Hecher, "#P is Sandwiched by One and Two #2DNF Calls: Is Subtraction Stronger Than We Thought?", [arXiv:2506.06716](https://arxiv.org/abs/2506.06716), Jun 2025.
