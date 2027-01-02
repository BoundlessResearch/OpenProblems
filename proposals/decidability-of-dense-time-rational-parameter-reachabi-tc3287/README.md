# Decidability of Dense-Time Rational-Parameter Reachability for Two-Clock Two-Parameter Parametric Timed Automata with Strict Guards

## Question

Resolve the open problem **Decidability of Dense-Time Rational-Parameter Reachability for Two-Clock Two-Parameter Parametric Timed Automata with Strict Guards** in Automata Theory and Verification — Parametric Timed Automata. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch757D4D6.Domain6.TC3287_DenseRationalTwoClockPTAReachability` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3287` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Hu Tan, Xukun Wang (2026-12-23), arXiv:2612.39773v1 [cs.FL], Discrete-Time Reachability in Parametric Timed Automata Is Undecidable with Two Clocks and Two Parameters (https://arxiv.org/abs/2612.39773) in Automata Theory and Verification — Parametric Timed Automata.

Background from the primary source abstract: We prove that discrete-time reachability in parametric timed automata is undecidable with two clocks and two parameters, settling a question left open by Alur, Henzinger and Vardi in 1993. Reducing either count to one restores decidability. Our construction uses a fixed graph whose initial guard alone depends on the integer input $e$. The clocks have separate parameters $R'$ and $G$. Each edge tests one clock for equality and resets only that clock. For every valuation, all runs from the initial configuration terminate and at most one accepts. Given $e,R',G$ in binary, we can check acceptance in quasilinear time. Given $e$ and $k>0$ in binary, deciding whether some accepting valuation satisfies $R'-G=k$ is NP-complete. Given $e$ alone, deciding whether an accepting valuation exists is complete for the recursively enumerable sets. Undecidability carries over to dense time with integer parameters. The clocks verify multiplication using orbit tests on interval exchanges with flips. A common matrix factorization establishes soundness and reduces these tests to permutations of bounded size. For any two-clock, two-parameter automaton in discrete time and any $k>0$, we compute the ultimately periodic set of $G$ for which $(G+k,G)$ is accepting. This yields tight bounds on the number of locations needed to keep the parameters close while retaining undecidability.

Verbatim excerpt from the primary source abstract: "This yields tight bounds on the number of locations needed to keep the parameters close while retaining undecidability."

## Sources

- [Discrete-Time Reachability in Parametric Timed Automata Is Undecidable with Two Clocks and Two Parameters (arXiv:2612.39773)](https://arxiv.org/abs/2612.39773)
