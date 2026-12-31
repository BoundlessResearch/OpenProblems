# Decidability of the Persistent Intuitionistic Temporal Logic ITLp

## Question

Let $(W, \preceq)$ be a partially ordered set and $S : W \to W$ be a temporal transition function. The pair $(W, \preceq, S)$ is **forward confluent** if $w \preceq v \implies S(w) \preceq S(v)$, **backward confluent** if whenever $S(w) \preceq u$ there exists $v \in W$ such that $w \preceq v$ and $S(v) = u$, and **persistent** if it is both forward and backward confluent.

Let $\mathrm{ITL}^p$ denote the propositional intuitionistic temporal logic (over $\bot$, $\wedge$, $\vee$, $\to$, $\bigcirc$, $\Diamond$, $\Box$ with upward-monotone atomic valuations) defined as the set of formulas valid across all persistent intuitionistic temporal frames $(W, \preceq, S)$.

Is $\mathrm{ITL}^p$ decidable?

## Known

- **Decidability of expanding-domain $\mathrm{ITL}^e$:** Boudou, Diéguez, and Fernández-Duque (CSL 2017) introduced expanding intuitionistic temporal frames (requiring only forward confluence) and proved that $\mathrm{ITL}^e$ has the strong finite model property, rendering both validity and satisfiability in $\mathrm{ITL}^e$ decidable.
- **Failure of the finite model property for $\mathrm{ITL}^p$ (Theorem 12):** In contrast, the formula $\varphi = \neg\neg \Diamond p \to \Diamond \neg\neg p$ is valid over all finite persistent models (Lemma 11) yet falsifiable on an infinite persistent model over $\mathbb{Z} \cup \{r\}$ (Lemma 10). Consequently, finite-model-property decidability arguments fail for $\mathrm{ITL}^p$.
- **Status through 2026:** Follow-up work including Boudou, Diéguez, Fernández-Duque, and Kremer (TPLP 2021, `arXiv:1912.12895v2`) and Cabalar, Diéguez, Fernández-Duque, Laferrière, and Schaub (`arXiv:2603.14692v1`, March 2026) shows that $\mathrm{ITL}^p$ consistency does not reduce to classical $\mathrm{LTL}$ and continues to leave decidability of $\mathrm{ITL}^p$ open in Section 7 (*Future Work*), establishing reductions only for bounded-depth fragments $\mathrm{ITL}^{\mathrm{BD}_n}$.

In the primary source ([arXiv:1704.02847](https://arxiv.org/abs/1704.02847)), the authors state verbatim: "Our main result is that the satisfiability and validity problems for $\sf ITL^e$ are decidable."

## Sources

- Joseph Boudou, Martín Diéguez, and David Fernández-Duque, *A Decidable Intuitionistic Temporal Logic*, 26th EACSL Annual Conference on Computer Science Logic (CSL 2017), LIPIcs Vol. 82, Article 14, pp. 14:1–14:17, Section 3.2 (p. 14:7): https://drops.dagstuhl.de/storage/00lipics/lipics-vol082-csl2017/LIPIcs.CSL.2017.14/LIPIcs.CSL.2017.14.pdf
- Joseph Boudou, Martín Diéguez, and David Fernández-Duque, *A Decidable Intuitionistic Temporal Logic (Preprint)*, `arXiv:1704.02847`: https://arxiv.org/abs/1704.02847
- Pedro Cabalar, Martín Diéguez, David Fernández-Duque, François Laferrière, and Torsten Schaub, *An LTL Interpretation of Intuitionistic Temporal Logic*, `arXiv:2603.14692v1` (March 2026), Section 7: https://arxiv.org/abs/2603.14692
