# Constant-Time Work-Efficient CRCW PRAM Implementation of PANDA Query Evaluation

## Question

Consider evaluating relational database queries in $O(1)$ parallel time on a Common (or Arbitrary) CRCW PRAM with $O(\log N)$-bit memory words, where $N$ denotes the total input database size and data items either come from a polynomial-size dictionary or sorted relations. A constant-time PRAM algorithm is **weakly work-efficient** with respect to a sequential bound $T$ if it runs in $O(1)$ parallel rounds using $O(T^{1+\varepsilon})$ work and space for every fixed $\varepsilon > 0$.

For general conjunctive queries (CQs) and disjunctive datalog rules (DDRs) with optional degree constraints, the sequential **PANDA** framework of Abo Khamis, Ngo, and Suciu achieves polymatroid / submodular-width runtime $\widetilde{O}(N^{\mathrm{subw}(Q)})$ (and PANDAExpress / Jaguar / Guanaco remove polylogarithmic overhead or match $O(N^{\mathrm{subw}(Q)+\varepsilon})$ sequentially). However, PANDA dynamically inspects exact input statistics such as vertex/value degrees to route intermediate data across submodular tree decompositions, whereas exact counting and parity are impossible in $O(1)$ parallel time on a CRCW PRAM with polynomial work.

**Open Problem (`arXiv:2301.08178` / LMCS 22(2), Section 7):** Can $O(1)$-time parallel (CRCW PRAM) versions of advanced query evaluation algorithms—specifically the **PANDA** algorithm (achieving work $O(N^{\mathrm{subw}(Q)+\varepsilon})$ or matching polymatroid/degree-constraint bounds beyond fractional edge cover)—be implemented in constant parallel time using approximate degree statistics instead of exact statistics?

## Known

- Keppeler, Schwentick, and Spinrath (`arXiv:2301.08178`, LMCS 22(2):27, 2026) established the first weakly work-efficient $O(1)$-time Common CRCW PRAM query evaluation algorithms in the dictionary and ordered settings (`O((IN * OUT)^{1+eps})` for acyclic CQs, `O((IN + OUT)^{1+eps})` for free-connex acyclic CQs, optimal work for semijoin algebra, and `O((agm(q, D) + |D|)^{1+eps})` weakly worst-case optimal evaluation for full natural join queries matching fractional edge cover / AGM bounds).
- In their Conclusion (`Section 7`), the authors note that constant-time parallel versions of PANDA's core logical operations appear implementable, while exact degree-threshold tests cannot be run in $O(1)$ PRAM time due to parity/counting lower bounds; whether Goldberg–Zwick / Ajtai-style approximate statistics suffice to make constant-time parallel PANDA work-efficient remains open.
- Subsequent sequential progress on submodular-width query evaluation—including PANDAExpress (PODS 2026), Jaguar (`arXiv:2603.13624`, Mar 2026), Guanaco (`arXiv:2610.05440`, Oct 2026), and Tornado (`arXiv:2612.09217`, Dec 2026)—operates in sequential RAM rather than $O(1)$-time CRCW PRAMs, leaving the parallel constant-time PANDA question open.

In the primary source ([arXiv:2301.08178](https://arxiv.org/abs/2301.08178)), the authors state verbatim: "The article studies query evaluation in parallel constant time in the CRCW PRAM model."

## Sources

- Jens Keppeler, Thomas Schwentick, and Christopher Spinrath, "Work-Efficient Query Evaluation in Constant Time with PRAMs", Logical Methods in Computer Science 22(2):27 (Jun 12, 2026; prelim. ICDT 2023), [arXiv:2301.08178](https://arxiv.org/abs/2301.08178), Sections 1, 2, 6, and 7.
- Mahmoud Abo Khamis, Hung Q. Ngo, and Dan Suciu, "PANDA: Query Evaluation in Submodular Width", TheoretiCS (2025) / PODS 2017.
