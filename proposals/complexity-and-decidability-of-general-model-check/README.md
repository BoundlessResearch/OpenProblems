# Complexity and Decidability of General Model Checking for Synchronous TeamLTL with Splitjunctions

## Question

What is the exact computational complexity—and even decidability status—of the general model checking problem for linear-time temporal logic under synchronous team semantics ($\mathrm{TeamLTL}$, including the splitjunction operator $\vee$)?

Formally, given a finite Kripke structure $K = (W, R, \eta, w_I)$ inducing the trace team $T(K) \subseteq (2^{\mathrm{AP}})^\omega$ and a $\mathrm{TeamLTL}$ formula $\varphi$, decide whether $(T(K), 0) \models \varphi$, where disjunction $\psi_1 \vee \psi_2$ holds on a team $T$ at time $i$ iff $T$ can be partitioned as $T_1 \cup T_2$ with $(T_1, i) \models \psi_1$ and $(T_2, i) \models \psi_2$, and $\mathrm{G}\psi$ holds iff $(T, j) \models \psi$ for all $j \ge i$.

## Known

- Krebs, Meier, Virtema, and Zimmermann (*ACM Trans. Comput. Logic*, 2026; arXiv:2409.18667v3, Section 4.2) show that general $\mathrm{TeamLTL}$ model checking is trivially $\mathrm{PSPACE}$-hard (since finite teams of ultimately periodic traces can be represented by Kripke structures and single-trace $\mathrm{LTL}$ model checking reduces to it).
- However, they remark that general model checking is potentially much harder than $\mathrm{PSPACE}$ because evaluating splitjunctions under the scope of a globally operator $\mathrm{G}$ requires reasoning over infinitely many splits of possibly uncountable teams containing non-periodic traces.
- For $\vee$-free fragments, model checking is in $\mathrm{PSPACE}$ (and even in $\mathrm{NC}^1$ under further restrictions); for left-flat formulas (where $\mathrm{G}$ does not appear above splitjunctions) or finite teams, complexity collapses to $\mathrm{PSPACE}$-completeness or $\mathrm{EXPSPACE}$.
- Bozzelli, Litak, Mittelmann, and Murano (*Inquisitive Team Semantics of LTL*, arXiv:2505.10700v2, updated November 2026) confirm that even the decidability status of model checking $\mathrm{TeamLTL}$ (without Boolean negation) remains open.

In the primary source ([arXiv:2409.18667](https://arxiv.org/abs/2409.18667)), the authors state verbatim: "We study basic properties of the logic and classify the computational complexity of its satisfiability, path, and model checking problem."

## Sources

- **Primary source:** Andreas Krebs, Arne Meier, Jonni Virtema, and Martin Zimmermann, *Synchronous Team Semantics for Temporal Logics*, ACM Transactions on Computational Logic (2026), arXiv:2409.18667v3, Section 4.2 ([arXiv:2409.18667](https://arxiv.org/abs/2409.18667)).
- **Follow-up confirmation:** Laura Bozzelli, Tadeusz Litak, Munyque Mittelmann, and Aniello Murano, *Inquisitive Team Semantics of LTL*, arXiv:2505.10700v2, November 2026 ([arXiv:2505.10700](https://arxiv.org/abs/2505.10700)).
