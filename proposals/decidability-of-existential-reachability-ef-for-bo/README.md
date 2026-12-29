# Decidability of Existential Reachability (EF) for Bounded 1-Clock Parametric Timed Broadcast Protocols

## Question

Are existential reachability ($\exists$-$\mathrm{EF}$-existence and $\exists$-$\mathrm{EF}$-universality) problems decidable for **bounded 1-clock parametric timed broadcast protocols** (PTBPs) under reconfigurable (and closed-bounded clique) broadcast semantics?

Specifically, given a 1-clock PTBP $\mathcal{P} = (L, \{x\}, \Sigma, P, q_0, E)$—whose edges carry conjunctions of clock constraints $x \bowtie a$ ($\bowtie \in \{<, \le, =, \ge, >\}$, $a \in \mathbb{Q}_{\ge 0} \cup P$), clock reset/retention updates, and internal ($\varepsilon$), broadcast ($!!m$), or non-blocking reception ($??m$) actions—together with a bounded parameter domain $\mathrm{bounds} : P \to \{[\inf, \sup], (\inf, \sup], [\inf, \sup), (\inf, \sup)\}$ ($\inf, \sup \in \mathbb{N}$) and a target location $q_f \in L$:

$$\exists N \in \mathbb{N},\; \exists p \in \mathrm{bounds},\; \exists \rho \in \mathrm{Execs}(\mathcal{P}, N, p),\; \rho \models \Diamond q_f$$

is this $\exists$-$\mathrm{EF}$-existence problem decidable (and likewise for $\exists$-$\mathrm{EF}$-universality under closed bounds or reconfigurable semantics)?

## Known

- André, Delahaye, Fournier, and Lime (*Parametric Timed Broadcast Protocols*, arXiv:1811.12576v2, Section 6) show that without timing parameters $\exists$-$\mathrm{EF}$ is decidable with $1$ clock per process and undecidable from $2$ clocks, whereas with **unbounded** general timing parameters even $1$-clock $\exists$-$\mathrm{EF}$-existence and $\exists$-$\mathrm{EF}$-universality become undecidable in both the reconfigurable and clique semantics (Theorem 2 / Lemma 2).
- Under the lower/upper-bound restriction ($1$-c $\mathrm{L/U}$-PTBP), $\exists$-$\mathrm{EF}$-existence becomes decidable when parameters are bounded (both closed and open bounds, in both semantics), while $\exists$-$\mathrm{EF}$-universality is decidable for closed bounds and undecidable in the clique semantics for open bounds.
- In contrast, **all** $\mathrm{EF}$ problems for general **bounded** $1$-clock PTBPs (where parameters may appear as both lower and upper bounds, as in Theorem 2's construction except with bounded parameter intervals) remain open (Section 6: *"In addition, EF problems are still open for bounded 1-clock PTBP (Theorem 2 requires unbounded parameters)"*). Note that CSL 2026 (`arXiv:2512.04991`, *Parametric Disjunctive Timed Networks*) studies a different location-guard communication primitive and explicitly confirms the bounded $1$-clock PTBP gap remains unresolved.

## Sources

- **Primary source:** Étienne André, Benoît Delahaye, Paulin Fournier, and Didier Lime, *Parametric Timed Broadcast Protocols*, arXiv:1811.12576v2, Section 6 ([arXiv:1811.12576](https://arxiv.org/abs/1811.12576)).
- **Related follow-up:** Étienne André, Paulin Fournier, and Didier Lime, *Parametric Disjunctive Timed Networks*, CSL 2026 / LIPIcs 363 ([arXiv:2512.04991](https://arxiv.org/abs/2512.04991)).
