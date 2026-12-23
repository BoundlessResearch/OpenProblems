# Can one decide in polynomial time whether the termination probability of a 1-exit recursive Markov chain (or SCFG) is at least $p$?

## Question

A 1-exit recursive Markov chain consists of finite components, each with one entry node, one exit node and boxes that call components (possibly recursively); probabilistic transitions with rational probabilities lead from non-exit nodes and return ports to nodes and call ports. Its termination probabilities $q^*$ are the least nonnegative solution of the associated monotone polynomial system $x=P(x)$. Given such a chain and a rational $p\in[0,1]$ (in binary), can one decide in polynomial time whether the termination probability from the entry of a given component is at least $p$ (the problem 1-EXIT-DEC, polynomial-time equivalent to SCFG-DEC)?

## Known

Etessami and Yannakakis, "Recursive Markov Chains, Stochastic Grammars, and Monotone Systems of Nonlinear Equations" (J. ACM 56(1), 2009) show all qualitative and quantitative termination problems for RMCs are in PSPACE via the existential theory of the reals, and the qualitative problem for 1-exit RMCs is in P. Conclusions, quoted verbatim: "A number of questions remain open for the problems studied in this paper. The most important of course is, can the problems be solved in polynomial time?" Their Theorem 10 reduces SQRT-SUM in polynomial time to SCFG-DEC and 1-EXIT-DEC (the SCFG built from $(d_1,\dots,d_n),k$ has $\sum_i\sqrt{d_i}\le k$ iff its termination probability is $\ge1-k/(nm)$), so a positive answer puts SQRT-SUM in P (site entry CS-F-CPLX-0042). Their Theorem 12 reduces PosSLP (many-one) to deciding whether the termination probability of a hierarchical 1-exit RMC is greater than $p$ (the strict form); PosSLP is also reducible to the qualitative problem and to any nontrivial approximation for 2-exit RMCs (Theorem 11). Related site entries: CS-F-CPLX-0042 (SQRT-SUM in P), CS-F-ALGC-0030 and CS-F-ALGC-0048 (PosSLP). arXiv queries ("recursive Markov chains" with termination; ti:"square-root sum"; ti:"stochastic context-free" with probability and complexity) and a web search in December 2026 found no resolution.

## Sources

- [Recursive Markov Chains, Stochastic Grammars, and Monotone Systems of Nonlinear Equations](https://homepages.inf.ed.ac.uk/kousha/stacs05_journal_version.pdf)
