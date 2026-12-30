# FPT Solvability of Non-Binary Monotone Unbounded-Domain CSPs With the Connector Property

## Question

In the unbounded-domain constraint satisfaction framework $\textsc{udCSP}(\Gamma, \mathrm{Mo}) = \textsc{Monotone-CSP}(\Gamma)$ introduced by Jonsson, Lagerkvist, de Vlas, and Wahlström (`arXiv:2508.16389v1`), fix a finite non-binary constraint language $\Gamma$ over a finite ordered base domain $D_d = \{0, \dots, d-1\}$. An instance specifies a domain size $n \ge 1$ (in unary), a finite set of $k$ variables (the parameter), and a list of constraints applying relations $R \in \Gamma$ to monotone unary images $m_j : \{0, \dots, n-1\} \to D_d$ of variables.

The language $\Gamma$ has the *connector property* if every $R \in \Gamma$ is $(\mathrm{Mo} \cup \mathrm{Mo}')$-preserved by the 5-ary ordered polymorphism pattern $\mathsf{con}(0,0,1,2,2) = 0$, $\mathsf{con}(0,2,1,0,2) = 1$ on $D_3$ (equivalently, by Lemma 7.9, the fgpp-closure $\langle \Gamma \rangle^{\mathrm{Mo}\cup\mathrm{Mo}'}_{\mathrm{fgpp}}$ has bounded *projected grid-rank*).

Is $\textsc{udCSP}(\Gamma, \mathrm{Mo})$, parameterized by the number of variables $k$, fixed-parameter tractable (FPT) for every finite non-binary constraint language $\Gamma$ having the connector property (for instance, $\Gamma = \{R_{1/3}\}$ with $R_{1/3} = \{001, 010, 100\}$)?

> "For non-binary languages, where twin-width does not apply, the polymorphism coincides with a notion of bounded projected grid-rank; however, we leave the FPT question for this case open."
> — Peter Jonsson, Victor Lagerkvist, Jorke M. de Vlas, and Magnus Wahlström, *Going Beyond Twin-width? CSPs with Unbounded Domain and Few Variables* (`arXiv:2508.16389v1`, Abstract; Conjecture 1.9 & Section 8).

The formalization in [SE969.lean](../../Boundless/Problems/Curated/SE969.lean) defines satisfiability [`MonotoneUdCSPInstance.IsSatisfiable`](../../Boundless/Problems/Curated/SE969.lean#L126), the exact connector ordered polymorphism [`MatchesConnectorCoord`](../../Boundless/Problems/Curated/SE969.lean#L144) and [`HasConnectorProperty`](../../Boundless/Problems/Curated/SE969.lean#L161), full prefix-free encoding [`encodeMonotoneUdCSP`](../../Boundless/Problems/Curated/SE969.lean#L167) (with unary domain size and serialized constraints), deterministic Turing machine FPT decidability [`IsFPTDecidable`](../../Boundless/Problems/Curated/SE969.lean#L182), and Conjecture 1.9 [`NonBinaryMonotoneUdCSPFPT`](../../Boundless/Problems/Curated/SE969.lean#L192), together with sanity theorems [`sanity_empty_constraints_sat`](../../Boundless/Problems/Curated/SE969.lean#L202) and [`sanity_R1in3_hasConnector`](../../Boundless/Problems/Curated/SE969.lean#L246) proving that the canonical open test relation $R_{1/3}$ satisfies the connector property.

## Known

- Jonsson, Lagerkvist, de Vlas, and Wahlström (ICALP 2026 / `arXiv:2508.16389v1`) establish a complete $\mathsf{P}$ vs. $\mathsf{NP}$-hard dichotomy for $\textsc{udCSP}(\Gamma, \mathrm{Mo})$ (Theorem 8: $\mathsf{P}$ if fg-preserved by $\min$, $\max$, or median, $\mathsf{NP}$-hard otherwise) and prove that without the connector property (and without $\min$/$\max$), $\textsc{udCSP}(\Gamma, \mathrm{Mo})$ is $\mathsf{W}[1]$-hard (Theorem 10).
- For *binary* constraint languages $\Gamma$, the connector property implies bounded twin-width, yielding an FPT algorithm via Bonnet et al. (JACM 2024). For *non-binary* languages (starting with $\Gamma = \{R_{1/3}\}$), bounded projected grid-rank guarantees bounded twin-width of all binary projections, but whether this suffices for an FPT algorithm remains open (Conjecture 1.9).

From the abstract of arXiv:2508.16389: "We study a model of constraint satisfaction problems geared towards instances with few variables but with domain of unbounded size (udCSP)."

## Sources

- Peter Jonsson, Victor Lagerkvist, Jorke M. de Vlas, and Magnus Wahlström, *Going Beyond Twin-width? CSPs with Unbounded Domain and Few Variables*, ICALP 2026 (LIPIcs Vol. 374, Art. 120) / `arXiv:2508.16389v1` [cs.DS], 22 Aug 2025, https://arxiv.org/abs/2508.16389.
