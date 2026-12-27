# Is $\mathbf{FNC}^1$ strictly contained in the functional counting hierarchy $\mathbf{FCH}$?

## Question

Let $\mathbf{FNC}^1$ be the class of functions computable by (non-uniform) logarithmic-depth, polynomial-size fan-in-$2$ Boolean circuits, and let $\mathbf{FCH}$ be the functional counting hierarchy (functions whose bit-graph lies in some level $\mathrm{CH}_k$, where $\mathrm{CH}_0=\mathsf{P}$ and $\mathrm{CH}_{k+1}=\mathsf{PP}^{\mathrm{CH}_k}$). Is the inclusion $\mathbf{FNC}^1\subseteq\mathbf{FCH}$ strict, i.e. is there a function in $\mathbf{FCH}$ not computable in $\mathbf{FNC}^1$?

## Known

Antonelli, Ertel and Skapinakis, "Applicative theories can count" (arXiv:2611.10711, November 2026), introduce applicative theories characterizing complexity classes from constant-depth circuits up to polynomial space, including $\mathbf{FNC}^1$, $\mathbf{FCH}$ and $\mathbf{FPSPACE}$ (whose characterization they state solves an open problem). The abstract notes: "While it is unknown whether FNC^1 and FCH are different, there is an oracle relative to which" the relativized classes separate. Thus they separate only the relativized classes (via a specific oracle) and use this to separate the corresponding theories; the unrelativized separation $\mathbf{FNC}^1\subsetneq\mathbf{FCH}$ remains open. The nearest site entry, CS-F-CPLX-0197 ($\mathsf{TC}^0$ versus $\mathsf{NC}^1$), is a distinct class separation. Note on uniformity: arXiv:2611.10711 studies DLOGTIME-uniform $\mathbf{FNC}^1$, whereas `Statement.lean` formalizes non-uniform $\mathbf{FNC}^1/\mathrm{poly}$ (a stronger unrelativized separation target) with length-regular output lengths matching circuit families.

## Sources

- [Applicative theories can count](https://arxiv.org/abs/2611.10711)
