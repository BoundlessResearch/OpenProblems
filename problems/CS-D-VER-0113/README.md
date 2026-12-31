# Final Coalgebra Semantics for Behavioural epsilon-Distance via Levy-Prokhorov Lifting

## Question

Let $\tau : S \to (\mathcal{D}S)^A$ be a reactive labelled Markov process (LMP) over a discrete state space $S$ and action alphabet $A$, where $\mathcal{D}$ denotes the discrete subdistribution/distribution functor. For $\varepsilon \ge 0$, a symmetric relation $R \subseteq S \times S$ is an **$\varepsilon$-bisimulation** if whenever $s \mathrel{R} t$, every action $a \in A$ and measurable subset $X \subseteq S$ satisfy $\tau_a(s)(X) \le \tau_a(t)(R(X)) + \varepsilon$. The **$\varepsilon$-distance** between states is $d^*(s, t) := \inf \{\varepsilon \ge 0 \mid \exists \text{ $\varepsilon$-bisimulation } R \text{ with } s \mathrel{R} t\}$.

Lifting a $1$-bounded pseudometric space $\langle S, d \rangle \in \mathrm{PMet}_1$ via the Lévy–Prokhorov metric $d^{LP}$ yields a behavioral functor $\mathcal{D}_{LP}$ and a monotone functional $\Delta_{LP}$ on $\mathrm{PMet}_1$ whose greatest fixpoint equals $d^*$.

**Open Problem (`LIPIcs.CSL.2026.26` / `arXiv:2507.10732v3`, Section 6):** *"Whether the $\varepsilon$-distance is obtained by finality is still open, but the results on the Kantorovich distance do not seem to directly apply here."*

## Known

From the source abstract (arXiv:2507.10732):

> "The most studied and accepted pseudometric for probabilistic processes is one based on the Kantorovich distance between distributions."


- Desharnais and Sokolova (`LIPIcs.CSL.2026.26`; extended revision `arXiv:2507.10732v3`, Nov 14, 2026) proved that the $\varepsilon$-distance $d^*$ coincides with the greatest fixpoint of the Lévy–Prokhorov functional $\Delta_{LP}$, showed that $\mathcal{D}_{LP}$ defines an endofunctor on $\mathrm{PMet}_1$, and established coalgebraic characterizations of $\varepsilon$-couplings and $\varepsilon$-bisimulations.
- By contrast, the classical Kantorovich behavioral pseudometric $d_K$ is known to arise directly from a final coalgebra semantics in the category of complete $1$-bounded pseudometric spaces (van Breugel and Worrell).
- Because $\varepsilon$-distance is incomparable to both discounted and undiscounted Kantorovich distances and relies on discrete Lévy–Prokhorov lifting rather than Kantorovich duality, whether $d^*$ is induced by a final coalgebra in $\mathrm{PMet}_1$ remains explicitly open in the November 2026 revision of the paper.

## Sources

- Josée Desharnais and Ana Sokolova, "$\varepsilon$-Distance via Lévy–Prokhorov Lifting", *34th EACSL Annual Conference on Computer Science Logic (CSL 2026)*, LIPIcs Vol. 363, pp. 26:1–26:21, [doi:10.4230/LIPIcs.CSL.2026.26](https://doi.org/10.4230/LIPIcs.CSL.2026.26); extended version [arXiv:2507.10732v3](https://arxiv.org/abs/2507.10732), Nov 14, 2026, Section 6.
