# Algorithmic Characterization of Borel Solutions to Locally Checkable Labeling Problems

## Question

Is there a Borel analogue of Theorem 2.11 of Bernshteyn (2022) for locally checkable labeling (LCL) problems? Equivalently, is there a precise distributed-algorithmic model or complexity counterpart characterizing when an LCL problem admits a Borel solution on Borel graphs of bounded degree, analogous to how $o(\log n)$-round deterministic $\mathsf{LOCAL}$ algorithms correspond to continuous solutions?

The analogous algorithmic characterization questions for measurable solutions and (except on acyclic graphs) for Baire-measurable solutions remain open as well.

## Known

- **Continuous and Baire-measurable baselines**: In Bernshteyn (2022, Theorems 2.11 and 2.12), continuous solutions to LCL problems on bounded-degree Borel graphs correspond to $o(\log n)$-round $\mathsf{LOCAL}$ algorithms, and on acyclic graphs (graphs with no cycles) Baire-measurable solutions likewise admit an algorithmic characterization.
- **Partial Borel connections via ASI and LLL**: Bernshteyn and Weilacher (2023) established Borel versions of the Lovász Local Lemma and connections to $\mathsf{LOCAL}$ algorithms on graphs of finite asymptotic separation index (ASI), building on links between distributed algorithms, computable combinatorics, and descriptive combinatorics (Bernshteyn 2020; Qian and Weilacher 2022).
- **Refinements in the Borel hierarchy (2026)**: Recent work underscores the subtlety of the continuous-to-Borel gap without yielding a general algorithmic equivalence. Weilacher (2026) constructed, for every $n > 1$ and $m \in \omega$, an LCL problem on $\mathbb{F}_n$ that always admits Baire class $m+1$ solutions on free actions but not necessarily Baire class $m$ solutions. Cull (2026) gave a complete classification of LCL problems on $2$-regular Borel forests.
- **Open status (2026)**: Bernshteyn's ICM 2026 survey confirms in Section 7 that finding an exact algorithmic counterpart characterizing Borel LCL solvability (as well as measurable and general Baire-measurable LCL solvability on graphs with cycles) remains open.

In the primary source ([arXiv:2208.02903](https://arxiv.org/abs/2208.02903)), the authors state verbatim: "The second part is devoted to an overview of some of the results concerning the interactions between descriptive combinatorics and distributed algorithms, as well as a few open problems."

## Sources

- Anton Bernshteyn, *"Descriptive combinatorics and distributed algorithms"*, *Notices of the AMS* (October 2022), [arXiv:2208.02903](https://arxiv.org/abs/2208.02903), Section 2.6, Problem 2.13.
- Anton Bernshteyn, *"Descriptive Combinatorics and Distributed Algorithms"*, ICM 2026 Proceedings / SIAM ([DOI: 10.1137/25M1807563](https://epubs.siam.org/doi/full/10.1137/25M1807563)), Section 7.
- Anton Bernshteyn and Felix Weilacher, *"Borel versions of the Local Lemma and LOCAL algorithms for graphs of finite asymptotic separation index"* (2023), [arXiv:2308.14941](https://arxiv.org/abs/2308.14941).
- Felix Weilacher, *"LCLs in the Borel Hierarchy"* (2026), [arXiv:2601.19046](https://arxiv.org/abs/2601.19046).
- Atticus Cull, *"LCL Problems on 2-Regular Borel Forests"* (2026), [arXiv:2612.02785](https://arxiv.org/abs/2612.02785).
