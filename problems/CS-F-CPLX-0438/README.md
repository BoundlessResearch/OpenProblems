# Is Stochastic Boolean Function Evaluation NP-hard for read-once formulas?

## Question

Stochastic Boolean Function Evaluation (SBFE): given a Boolean function $f$ on $n$ variables, independent probabilities $p_i\in(0,1)$ that $x_i=1$ and test costs $c_i\ge0$, find an adaptive strategy (a decision tree that tests one variable at a time) that always determines $f(x)$ and has minimum expected testing cost. For $f$ given by a read-once formula (an AND/OR formula over literals in which every variable occurs exactly once), with rational probabilities and costs given in binary, is SBFE NP-hard, i.e. is it NP-hard to decide whether some strategy has expected cost at most a given threshold?

## Known

Gkenosis, Grammel, Hellerstein and Kletenik (The Stochastic Score Classification Problem, arXiv:1806.10660v1, ESA 2018), Section 2: "The question of whether the SBFE problem for read-once formulas is NP-hard has been open since the 1970's (cf. [12])." Hellerstein, Kletenik, Liu and Witter (Adaptivity Gaps for the Stochastic Boolean Function Evaluation Problem, arXiv:2208.03810) call it a long-standing open problem whether SBFE for read-once formulas has a polynomial-time algorithm, and note that even polynomial-time constant or $\log n$ approximation of the adaptive version is open. Hellerstein, Plank and Schewior (Approximating Matroid Basis Testing for Partition Matroids using Budget-In-Expectation, arXiv:2601.06723, SODA 2026) restate that SBFE for read-once formulas (equivalently, the series-parallel case of their problem) is "a problem studied since the 1970s whose NP-hardness is still open", and that read-once CNF and DNF formulas are among the very few classes for which SBFE is known to be exactly solvable in polynomial time. A December 2026 arXiv search (abstract query read-once AND stochastic AND evaluation; title queries "stochastic boolean function evaluation", "sequential testing", "read-once") and a web search found no resolution; the 2026 paper of Zong, Lehtonen and Rintanen on cost-optimal decision diagrams concerns general formulas. Related but different site entry: Saks–Wigderson randomized query complexity of read-once formulas.

## Sources

- [The Stochastic Score Classification Problem](https://arxiv.org/abs/1806.10660)
- [Adaptivity Gaps for the Stochastic Boolean Function Evaluation Problem](https://arxiv.org/abs/2208.03810)
- [Approximating Matroid Basis Testing for Partition Matroids using Budget-In-Expectation](https://arxiv.org/abs/2601.06723)
