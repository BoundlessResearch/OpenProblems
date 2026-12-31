# Existence of a Maximum Simulation in Collaborative Access Control for Distributed Datalog

## Question

Let $\sigma$ be a distributed Datalog (`d-datalog`) schema over a finite set of peers $\mathrm{dom}(\sigma)$, associating extensional relations $\mathrm{ext}(p)$ and intensional relations $\mathrm{int}(p)$ (including binary access-control relations $\mathrm{acl}@p$) to each peer $p \in \mathrm{dom}(\sigma)$. A `d-datalog^{ac}` program $P_{\mathrm{pol}} \cup P_{\mathrm{app}}$ separates access-control rules (local `acl@p(Z, z)` rules at peer $p$) from application rules, and its **state semantics** $[P_{\mathrm{pol}} \cup P_{\mathrm{app}}]$ (`LIPIcs.ICDT.2016.10`, Definition 5) restricts derivations so a tuple derived via an application rule at peer $p$ and stored at peer $z$ is visible to $z$ (and future readers $y$) only if both have access to every body tuple of the derivation step.

Given an access-control policy $P_{\mathrm{pol}}$ and a `d-datalog` goal program $P$, a `d-datalog` application program $P_{\mathrm{app}}$ without `hide` (possibly introducing auxiliary intensional relations) is a **simulation** of $P$ under $P_{\mathrm{pol}}$ if $[(P_{\mathrm{pol}} \cup P_{\mathrm{app}})] \subseteq P$ on the intensional relations of $P$, and a **maximum simulation** if it additionally satisfies $[(P_{\mathrm{pol}} \cup P'_{\mathrm{app}})] \subseteq [(P_{\mathrm{pol}} \cup P_{\mathrm{app}})]$ for every simulation $P'_{\mathrm{app}}$ of $P$ under $P_{\mathrm{pol}}$.

**Open Problem (`LIPIcs.ICDT.2016.10`, Section 5, p. 10:11):** Does a maximum simulation without `hide` always exist for every `d-datalog` goal program $P$ and every `d-datalog^{ac}` policy $P_{\mathrm{pol}}$?

## Known

From the source abstract (DOI:10.4230/LIPIcs.ICDT.2016.10):

> "We formalize and study a declaratively specified collaborative access control mechanism for data dissemination in a distributed environment."


- Abiteboul, Bourhis, and Vianu (`LIPIcs.ICDT.2016.10`, Theorem 22) proved that it is undecidable whether there exists a `d-datalog` program $P_{\mathrm{app}}$ without `hide` that exactly simulates $P$ under $P_{\mathrm{pol}}$, even when $P_{\mathrm{pol}}$ is static.
- Theorem 23 establishes that even when a maximum simulation without `hide` exists, no algorithm can compute it given $P$ and $P_{\mathrm{pol}}$, even for local policies.
- For **static** policies $P_{\mathrm{pol}}$, the local-collection simulation program $\mathrm{mac}(P_{\mathrm{pol}}, P)$ (Definition 24) is always a maximum simulation of $P$ under $P_{\mathrm{pol}}$ (`LIPIcs.ICDT.2016.10`, Theorem 25(ii)), whereas for general local policies it is undecidable whether $\mathrm{mac}(P_{\mathrm{pol}}, P)$ is maximum (Theorem 25(i)).
- When declassification via `[hide ...]` is permitted under mild schema assumptions $(\dagger)$, every goal $P$ can always be simulated while declassifying no more facts than necessary (`LIPIcs.ICDT.2016.10`, Theorem 26).
- Follow-up work on Webdamlog explanations (`PODS 2018`) and subsequent database theory literature through 2026 do not resolve whether a maximum simulation without `hide` always exists for non-static `d-datalog^{ac}` policies.

## Sources

- Serge Abiteboul, Pierre Bourhis, and Victor Vianu, "A Formal Study of Collaborative Access Control in Distributed Datalog", *19th International Conference on Database Theory (ICDT 2016)*, LIPIcs Vol. 48, Article 10, pp. 10:1–10:17, [DOI:10.4230/LIPIcs.ICDT.2016.10](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICDT.2016.10), Sections 2, 3, and 5.
