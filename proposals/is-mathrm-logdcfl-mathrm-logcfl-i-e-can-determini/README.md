# Is $\mathrm{LOGDCFL}=\mathrm{LOGCFL}$, i.e. can deterministic logspace polynomial-time auxiliary pushdown automata simulate nondeterministic ones?

## Question

$\mathrm{LOGCFL}$ ($\mathrm{LOGDCFL}$) is the class of languages logspace many-one reducible to a context-free (deterministic context-free) language; by Sudborough's theorem these are exactly the languages accepted by nondeterministic (deterministic) auxiliary pushdown automata with $O(\log n)$ work space and polynomial running time. Since $\mathrm{LOGDCFL}\subseteq\mathrm{LOGCFL}$, the question is whether $\mathrm{LOGCFL}\subseteq\mathrm{LOGDCFL}$.

## Known

Kintali, "Realizable Paths and the NL vs L Problem" (arXiv:1011.3840), Section 8: "In the LogCFL setting, we have LogDCFL $\subseteq$ SLogCFL = LogCFL (see Theorem 4.2) ... It is known that LogDCFL $\subseteq$ SC$^2$ [Coo79]. This motivates the study of the relationship between LogDCFL and SLogCFL. It would be interesting to generalize the techniques of [RVW02, Rei08] to prove LogDCFL = SLogCFL. This would imply NL $\subseteq$ SC$^2$." Theorem 4.2 there is Allender and Lange's $\mathrm{SLogCFL}=\mathrm{LogCFL}$ (symmetric auxiliary pushdown automata). Sudborough (1978) proved the auxiliary pushdown characterisations of both classes, and Cook proved $\mathrm{LOGDCFL}\subseteq\mathrm{SC}^2$. Known inclusions: $\mathrm{L}\subseteq\mathrm{LOGDCFL}\subseteq\mathrm{LOGCFL}$, $\mathrm{NL}\subseteq\mathrm{LOGCFL}=\mathrm{SAC}^1\subseteq\mathrm{NC}^2$, and $\mathrm{LOGCFL}$ is closed under complement (Borodin et al.). Related site entries: the weaker non-uniform question $\mathrm{LOGCFL}\subseteq\mathrm{LOGDCFL/poly}$ (CS-F-CPLX-0286), Yamakami's linear space hypothesis, which implies $\mathrm{LOGDCFL}\ne\mathrm{LOGCFL}$ (CS-F-CPLX-0283), and CFL versus two-way DPDA (CS-H-NLP-0030). arXiv and web searches in December 2026 found no resolution (Pavan–Vinodchandran, arXiv:2611.30892, show that $\mathrm{LogCFL}$ equals unambiguous logspace polynomial-time auxiliary pushdown computation, which is not determinism).

## Sources

- [Realizable Paths and the NL vs L Problem](https://arxiv.org/abs/1011.3840)
