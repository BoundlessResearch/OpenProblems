# EXPSPACE Membership of Structural Liveness for General Petri Nets

## Question

Does the structural liveness problem for general Petri nets — deciding, given a finite Petri net $N = (P, T, \text{pre}, \text{post})$, whether there exists an initial marking $M_0 \in \mathbb{N}^P$ that is live (meaning that for every marking $M$ reachable from $M_0$ and every transition $t \in T$, there exists a marking $M'$ reachable from $M$ at which $t$ is fireable) — belong to deterministic exponential space ($\mathsf{EXPSPACE}$)?

## Known

- Jančar and Purser (2019) proved that structural liveness for general Petri nets is decidable and $\mathsf{EXPSPACE}$-hard. By recent results on the home-space problem (Jančar and Leroux, 2023/2024), structural liveness admits an Ackermannian upper bound, leaving a vast complexity gap between $\mathsf{EXPSPACE}$ and Ackermannian time/space.
- Jančar, Leroux, and Valůšek (*FoSSaCS 2025* / *Logical Methods in Computer Science* Vol. 22, Issue 4, pp. 4:1–4:47, October 2026; `arXiv:2503.11590v4`) proved that for structurally live **conservative** (equivalently, structurally bounded) Petri nets, the minimal live markings have values at most doubly exponential in the size of the net. This implies $\mathsf{EXPSPACE}$-completeness for structural liveness of conservative and structurally bounded Petri nets, while strengthening the $\mathsf{EXPSPACE}$-hardness lower bound to a simple conservative subclass (population-protocol-like nets).
- For general (unrestricted) Petri nets, whether structural liveness lies in $\mathsf{EXPSPACE}$ (or whether a non-elementary / Ackermannian lower bound holds) remains open.

From the abstract of arXiv:2503.11590: "The result also applies to structurally bounded Petri nets, whereas the complexity of the general case remains open."

## Lean statement

Formalized in [SE954.lean](../../Boundless/Problems/Curated/SE954.lean) via:

- [`TM`](../../Boundless/Problems/Curated/SE954.lean#L97-L103), [`runWithTrace`](../../Boundless/Problems/Curated/SE954.lean#L108-L120), and [`InEXPSPACE`](../../Boundless/Problems/Curated/SE954.lean#L131-L137) for standalone deterministic one-tape Turing machines over binary strings tracking maximum tape footprint `t.left.length + 1 + t.right.length` across all visited configurations up to halting within $2^{c \cdot (|x| + 1)^d}$ space (without bounding execution time);
- [`PetriNet`](../../Boundless/Problems/Curated/SE954.lean#L215-L219), [`Enabled`](../../Boundless/Problems/Curated/SE954.lean#L225-L226), [`Fires`](../../Boundless/Problems/Curated/SE954.lean#L230-L232), [`Reachable`](../../Boundless/Problems/Curated/SE954.lean#L235-L239), [`IsLive`](../../Boundless/Problems/Curated/SE954.lean#L249-L252), and [`IsStructurallyLive`](../../Boundless/Problems/Curated/SE954.lean#L255-L256) matching the standard Petri net structural liveness definition (`arXiv:2503.11590v4` §2);
- [`encodePetriNetBin`](../../Boundless/Problems/Curated/SE954.lean#L259-L263) providing a canonical self-delimiting binary encoding of `(numPlaces, numTrans, pre, post)` proved injective in [`encodePetriNetBin_injective`](../../Boundless/Problems/Curated/SE954.lean#L282-L287);
- [`PetriStructuralLivenessLang`](../../Boundless/Problems/Curated/SE954.lean#L290-L291) and [`GeneralPetriStructuralLivenessInEXPSPACE`](../../Boundless/Problems/Curated/SE954.lean#L298-L299) stating `InEXPSPACE PetriStructuralLivenessLang`.
- Sanity theorems verify [`liveLoopNet_structurallyLive`](../../Boundless/Problems/Curated/SE954.lean#L321-L327) (a 1-place, 1-transition conservative loop is structurally live), [`nonLiveConsumeNet_not_structurallyLive`](../../Boundless/Problems/Curated/SE954.lean#L378-L387) (a 1-place, 1-transition token-consuming net has no live initial marking), and [`alwaysTrue_inEXPSPACE`](../../Boundless/Problems/Curated/SE954.lean#L397-L416).

## Sources

- Petr Jančar, Jérôme Leroux, and Jiří Valůšek, *Structural Liveness of Conservative Petri Nets*, FoSSaCS 2025 / *Logical Methods in Computer Science* 22(4):4:1–4:47 (October 2026), [arXiv:2503.11590](https://arxiv.org/abs/2503.11590) (Abstract, Sections 1–2).
