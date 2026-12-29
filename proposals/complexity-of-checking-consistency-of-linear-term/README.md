# Complexity of Checking Consistency of Linear Term Rewriting Rules with Minimal DFTAs

## Question

Given a finite ranked signature $\Sigma$ containing at least one constant, a minimal bottom-up deterministic finite tree automaton (DFTA) $\mathcal{A} = (\Sigma, Q, Q_F, \delta)$ recognizing a regular tree language $L(\mathcal{A})$, and a finite term rewriting system (TRS) $\mathcal{R}$ consisting of **linear** rewrite rules $l \to r$ (meaning every variable occurs at most once in $l$ and at most once in $r$, with no restriction that $\mathrm{Vars}(r) \subseteq \mathrm{Vars}(l)$), what is the exact computational complexity of deciding whether $\mathcal{R}$ is fully consistent with $L(\mathcal{A})$—and in particular, is this problem solvable in deterministic polynomial time ($\mathrm{P}$)?

Formally, $\mathcal{R}$ is consistent with $L(\mathcal{A})$ iff for every rule $(l \to r) \in \mathcal{R}$, every ground substitution $\sigma$, and every context $c$, we have $c[\sigma(l)] \in L(\mathcal{A}) \iff c[\sigma(r)] \in L(\mathcal{A})$; because $\mathcal{A}$ is minimal, this holds iff the induced state transformations $\hat{\delta}_{\mathcal{A}}(l)$ and $\hat{\delta}_{\mathcal{A}}(r)$ coincide on all state tuples.

## Known

- Kopystiański and Otop (*Learning Tree Automata with Term Rewriting*, IJCAI 2026 / `arXiv:2605.07710v2`, Section 7) write verbatim: *"While we have established several complexity bounds, the complexity of checking consistency of linear rules remains an open problem."* Earlier, Section 3.1 (`full.tex`) states: *"Therefore, a natural question is what is the complexity of checking consistency of rules $l \to r$, in which both terms are linear. We leave this as an open problem and propose a simple heuristic"*, and remarks that the state-counting heuristic can serve as a filter even if consistency turns out to be decidable in *"polynomial but superlinear time."*
- For arbitrary (possibly non-linear) rules, checking consistency with a minimal DFTA is $\mathrm{coNP}$-complete, even for a fixed DFTA (Section 3.1).
- The problem is trivially in $\mathrm{coNP}$ for linear rules, and becomes linear-time decidable in $O((|l| + |r|) \cdot |\mathcal{A}|)$ when $l$ is linear and $r$ is ground (Corollary in Section 3.1), or polynomial-time when the number of variables per rule is bounded by a constant $N$.
- By contrast, checking *positive* (one-sided) consistency or *negative* consistency with a given DFTA is already $\mathrm{coNP}$-complete even when both $l$ and $r$ are linear (Section 3.2), whereas Section 3.2 explicitly notes: *"When $l, r$ are both linear terms, the complexity of checking consistency of $l \to r$ is left open."*

## Sources

- **Primary source:** Jakub Kopystiański and Jan Otop (2026), *Learning Tree Automata with Term Rewriting*, IJCAI 2026 / `arXiv:2605.07710v2`, Sections 3.1, 3.2, and 7 ([arXiv:2605.07710](https://arxiv.org/abs/2605.07710), [IJCAI 2026](https://ijcai.org/proceedings/2026/437)).
