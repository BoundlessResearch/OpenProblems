# Is generalised soundness decidable for reset workflow nets with fewer than four resetting transitions?

## Question

A reset workflow net is a tuple $(P, T, F, R, i, f)$ with finite, disjoint sets of places $P$ and transitions $T$, an unweighted flow relation $F \subseteq (P \times T) \cup (T \times P)$, a set of reset arcs $R \subseteq P \times T$ satisfying $(f, t) \notin R$ for all $t \in T$, and distinct source and sink places $i, f \in P$ ($i \neq f$) such that $i$ has empty preset (${}^\bullet i = \emptyset$), $f$ has empty postset ($f^\bullet = \emptyset$), and every node in $P \cup T$ lies on a directed path from $i$ to $f$ in the unweighted graph $(P \cup T, F)$ (ignoring $R$).

Under standard marking semantics ($\mathbf{m} \in \mathbb{N}^P$), let ${}^\bullet t, t^\bullet \in \{0, 1\}^P$ denote the indicator vectors of the preset and postset of $t \in T$ under $F$. A transition $t$ is enabled at $\mathbf{m}$ iff $\mathbf{m} \ge {}^\bullet t$; firing $t$ consumes ${}^\bullet t$, then resets to $0$ every place $p$ with $(p, t) \in R$, and finally produces $t^\bullet$, yielding $\mathbf{m}' = \mathrm{Reset}_t(\mathbf{m} - {}^\bullet t) + t^\bullet$. Write $\to^*$ for reflexive-transitive reachability, and let $\{i : k\}$ (resp. $\{f : k\}$) denote the marking placing $k$ tokens on $i$ (resp. $f$) and $0$ on all other places. The net is $k$-sound if every marking $\mathbf{m}$ with $\{i : k\} \to^* \mathbf{m}$ satisfies $\mathbf{m} \to^* \{f : k\}$, and *generalised sound* if it is $k$-sound for all $k \ge 1$.

Is generalised soundness decidable when restricted to reset workflow nets in which fewer than four transitions reset at least one place (i.e., $|\{t \in T : \exists p \in P,\; (p, t) \in R\}| < 4$)?

## Known

For reset-free workflow nets, generalised soundness is $\mathsf{PSPACE}$-complete (Blondin, Mazowiecki, and Offtermatt, LICS 2022). For reset workflow nets, van der Aalst, van Hee, ter Hofstede, Sidorova, Verbeek, Voorhoeve, and Wynn (*Transactions on Petri Nets and Other Models of Concurrency III*, LNCS 5800, 2009, doi:10.1007/978-3-642-04856-2_3; journal version *Formal Aspects of Computing* 23(3):333–363, 2011) showed that 1-soundness, $k$-soundness, structural soundness, and classical soundness are all undecidable, leaving generalised soundness open.

Michael Blondin, Alain Finkel, Piotr Hofman, Filip Mazowiecki, and Philip Offtermatt ("Soundness of reset workflow nets", LICS '24, 14 pp., doi:10.1145/3661814.3662086; full version `arXiv:2503.04440v1`, March 2025) proved generalised soundness undecidable in general (Theorem 3.1) and introduced decidable approximation families $P_k$ (Theorem 4.1). In Section 3 (Propositions 3.2–3.3, Figure 4), their general reduction from a two-counter Minsky machine introduces three outer resetting transitions ($t_1, t_2, t_3$) together with one resetting transition per zero-test transition $(p, x_i = 0?, q) \in \Delta$; in Section 5.1 (*Other future work*), they observe verbatim: *"The reachability problem for Minsky machines is already undecidable for two transitions that test counters for zero. Thus, our proof of the undecidability of generalised soundness only requires four transitions that reset some places."* Immediately following this, Section 5.1 states the open problem verbatim: *"The question about decidability of generalised soundness for reset workflow nets with fewer than four transitions that reset some places, remains open."* The immediately following sentence reads verbatim: *"We conjecture decidability for reset workflow net with only one such transition."*

arXiv and Crossref searches conducted in December 2026 found no resolution of the $< 4$ resetting-transitions case (subsequent 2026 work studies weighted soundness and related models rather than settling fewer than four resetting transitions).

## Sources

- [Soundness of reset workflow nets (arXiv:2503.04440v1)](https://arxiv.org/abs/2503.04440)
- [LICS '24 Proceedings Version (doi:10.1145/3661814.3662086)](https://doi.org/10.1145/3661814.3662086)
- [van der Aalst, van Hee et al., Soundness of Workflow Nets: Classification, Decidability, and Analysis (ToPNoC III, LNCS 5800, 2009)](https://doi.org/10.1007/978-3-642-04856-2_3)
