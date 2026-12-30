# Early/Late LTS Coinductive Characterization of Fair Asynchronous Multiparty Session Subtyping

## Question

In asynchronous session types, processes communicate over unbounded FIFO buffers, allowing outputs to be anticipated ahead of inputs provided the outputs do not depend on unreceived messages. For binary sessions, Padovani and Zavattaro (`LIPIcs.ECOOP.2025.24`) gave a fair asynchronous semantics of session types via a labelled transition system (LTS) defined by bounded coinduction using **immediate** transitions (`[must-*]`) alongside **early output** and **late input** transitions (`[may-*]` with fairness corules `[fair-*]`). Using this early/late LTS, they proved a sound and complete coinductive characterization of fair asynchronous binary session subtyping that is structurally analogous to Gay–Hole synchronous subtyping and closed under duality.

In multiparty session types, protocols involve three or more participants communicating across pairwise asynchronous FIFO channels, where fair asynchronous subtyping and correct composition are substantially subtler due to multi-role dependencies and orphan-message liveness constraints.

**Open Problem (`LIPIcs.ECOOP.2025.24`, Section 9):** Does the semantic approach to asynchronous subtyping based on a labelled transition system (LTS) with early output and late input transitions scale to the multiparty session setting to yield simpler sound and complete (coinductive) characterizations of fair (and ordinary) asynchronous multiparty session subtyping?

## Known

- Padovani and Zavattaro (`LIPIcs.ECOOP.2025.24`, ECOOP 2025; full version `arXiv:2503.07273v2`; journal version ACM TOPLAS 2026) introduced an early/late-transition LTS via generalized inference systems (bounded coinduction) for binary asynchronous sessions, obtaining a sound and complete coinductive fair asynchronous subtyping relation closed under duality, together with a linear-logic-based type system guaranteeing fair session termination, starvation freedom, and orphan-message freedom.
- In binary session types, Bravetti, Padovani, and Zavattaro (`arXiv:2506.06078`, Jun 2025) closed the earlier open problem of giving a sound and complete coinductive characterization of Bravetti–Lange–Zavattaro fair asynchronous binary session refinement, also limited to two-party sessions.
- Subsequent multiparty work such as Bocchi, Hu, Voinea, and Thompson (`arXiv:2602.23927v2`, Sep 2026) investigates asynchronous mixed choice in multiparty session types rather than early/late-transition LTS coinductive characterizations of fair asynchronous multiparty subtyping, leaving Padovani and Zavattaro's multiparty conjecture open.

In the primary source ([arXiv:2503.07273](https://arxiv.org/abs/2503.07273)), the authors state verbatim: "We study a theory of asynchronous session types ensuring that well-typed processes terminate under a suitable fairness assumption."

## Sources

- Luca Padovani and Gianluigi Zavattaro, "Fair Termination of Asynchronous Binary Sessions", *ECOOP 2025*, [LIPIcs.ECOOP.2025.24](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2025.24) ([arXiv:2503.07273](https://arxiv.org/abs/2503.07273)), Section 3, Section 4, and Section 9.
- Mario Bravetti, Luca Padovani, and Gianluigi Zavattaro, "A Sound and Complete Characterization of Fair Asynchronous Session Subtyping", [arXiv:2506.06078](https://arxiv.org/abs/2506.06078) (2025).
