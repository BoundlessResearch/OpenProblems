# Decidability of Round-Bounded Verification for Distributed Ring Algorithms against Full DataPDL

## Question

Consider parameterized synchronous distributed algorithms $\mathcal{D} = (S, s_0, \mathit{Reg}, \Delta)$ executing on arbitrary finite bidirectional rings $\mathcal{R} = (n : p_1, \dots, p_n)$ whose processes carry unique identifiers (pids) from an infinite totally ordered domain. In each synchronous round, every process chooses an enabled transition from $\Delta$ that can send register pids left/right or forward incoming pids (`fwd`), receive pids into registers, test register guards ($r < r'$, $r = r'$), update registers simultaneously, and change local state.

Specifications are expressed in $\mathrm{DataPDL}$ over the $(n \times (k + 1))$ configuration cylinder of a $k$-round run $\chi$, using local state predicates, a distinguished marked-process predicate $\mathsf{m}$, regular path expressions $\pi$ over $\{\epsilon, \leftarrow, \rightarrow, \uparrow, \downarrow\}$ and tests $\{\varphi\}?$, box/diamond modalities $[\pi]\varphi$, and register comparisons $\langle\pi\rangle r \bowtie \langle\pi'\rangle r'$ for $\bowtie \in \{=, \neq, <, \le\}$. Given $(\mathcal{D}, b, \varphi)$ with round bound $b \ge 1$, the round-bounded verification problem asks whether $\mathcal{D} \models_b \forall_{\text{rings}}\forall_{\text{runs}}\forall_{\mathsf{m}}\,\varphi$ holds across all rings $\mathcal{R}$, all valid $\mathcal{R}$-runs of length $1 \le k \le b$, and all marked processes $\mathsf{m}$.

**Open Problem (`arXiv:1504.06534v1`, Section 4 & Section 5 Conclusion):** Can round-bounded model checking handle full $\mathrm{DataPDL}$ (without restricting path expressions in register comparisons or negations), and can it also handle branching-time specifications of the form $\forall_{\text{rings}}\exists_{\text{runs}}\,\varphi$?

## Known

From the source abstract (arXiv:1504.06534):

> "We introduce an automata-theoretic method for the verification of distributed algorithms running on ring networks."


- Unbounded-round parameterized verification of such distributed ring algorithms is undecidable even for reachability of a local control state (Aiswarya, Bollig, and Gastin, Theorem 2).
- Aiswarya, Bollig, and Gastin (`arXiv:1504.06534v1`, Section 4) proved that round-bounded verification against the restricted fragment $\mathrm{DataPDL}^\ominus$—where path formulas $\pi, \pi'$ inside $\langle\pi\rangle r \bowtie \langle\pi'\rangle r'$ must be *unambiguous* (identifying at most one target position per starting coordinate)—is $\mathsf{PSPACE}$-complete by reducing both feasible symbolic runs and specifications to satisfiability of $\mathsf{ICPDL}$ over tables.
- Lifting the unambiguity restriction to full $\mathrm{DataPDL}$ (or moving from universal path quantification over runs to $\forall_{\text{rings}}\exists_{\text{runs}}$) breaks their direct translation into $\mathsf{ICPDL}$ loops, leaving decidability open.

## Sources

- C. Aiswarya, Benedikt Bollig, and Paul Gastin, "An Automata-Theoretic Approach to the Verification of Distributed Algorithms", [arXiv:1504.06534v1](https://arxiv.org/abs/1504.06534), Apr 2015, Sections 2–5.
