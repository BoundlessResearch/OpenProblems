# Is CQ-conservativity for frontier-one TGDs in 2ExpTime, or is it 3ExpTime-complete?

## Question

For sets $T_1,T_2$ of tuple-generating dependencies and schemas $\Sigma_D,\Sigma_Q$, $T_2$ is $\Sigma_D,\Sigma_Q$-CQ-conservative over $T_1$ if for every $\Sigma_D$-database $D$ and every conjunctive query $q$ over $\Sigma_Q$, every answer to $q$ on $D$ under $T_2$ is an answer under $T_1$. A TGD is frontier-one if exactly one variable occurs in both its body and its head. What is the exact complexity of deciding CQ-conservativity for frontier-one TGDs: 2ExpTime-complete or 3ExpTime-complete? In particular, is it in 2ExpTime?

## Known

Jung, Lutz and Marcinkowski (Conservative Extensions for Existential Rules, KR 2022, arXiv:2202.05689) show that CQ- and hom-conservativity are undecidable for linear TGDs and for guarded TGDs (even with $T_1$ empty), and decidable for frontier-one TGDs. Their algorithms give 3ExpTime upper bounds, and 2ExpTime lower bounds come from the description logic $\mathcal{ELI}$; \"The exact complexity remains open.\" Section 7: \"It would be interesting to determine the exact complexity of hom- and CQ-conservativity for frontier-one TGDs. We tend to think that these problems are 3ExpTime-complete.\" For $\mathcal{ELI}$ the problems are 2ExpTime-complete. Searches of arXiv (conservative extensions with existential rules; conservative extensions and rules in the title; authors Jung and Lutz with conservative) and a web search in December 2026 found no later result. Related site entries: CS-E-DB-0018 (other questions about existential rules).

## Sources

- [Conservative Extensions for Existential Rules](https://arxiv.org/abs/2202.05689)
