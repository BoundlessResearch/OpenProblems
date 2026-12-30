# Consistency and Independence from Univalent Foundations of Rezk Completion Commuting with Functor Categories

## Question

In Univalent Foundations (`UF`), let $\mathrm{RC}(C)$ denote the Rezk completion (univalent completion) of a precategory $C$, and let $[A, C]$ denote the functor category from $A$ to $C$. While univalence is preserved by taking functor categories into a univalent codomain, the commutation principle $\prod_{A, C} \mathrm{RC}([A, C]) \simeq [A, \mathrm{RC}(C)]$ is known not to be provable in `UF`. Is the universal commutation statement $\prod_{A, C} \mathrm{RC}([A, C]) \simeq [A, \mathrm{RC}(C)]$ consistent with `UF` (and hence independent of `UF`)?

**Open Problem (`LIPIcs.TYPES.2025.8`, Section 2, Example 11, p. 8:7):** *"It remains an open problem whether the statement $\prod_{A,C} \mathrm{RC}([A, C]) \simeq [A, \mathrm{RC}(C)]$ is consistent, and is hence independent from UF."*

## Known

- Ahrens, Kapulkin, and Shulman (2015) proved that if $C$ is univalent, then the functor category $[A, C]$ is univalent.
- Wullaert and van der Weide (`LIPIcs.TYPES.2025.8`, Example 11) observed that specializing $A$ to a discrete category on a set $X$ and $C$ to the one-object groupoid $B(\mathbb{Z}/2\mathbb{Z})$ allows $\mathrm{RC}([A, C]) \simeq [A, \mathrm{RC}(C)]$ to derive a slight generalization of the *World's Simplest Axiom of Choice*, namely $\prod_{X:\mathrm{Set}} \prod_{P:X\to\mathrm{Set}} (\prod_{x:X} \|P(x) \simeq 2\|) \to \|\prod_{x:X} P(x)\|$, which can fail in a sheaf topos, establishing unprovability in `UF`.
- Subsequent work on lifting Rezk completions (e.g., enriched Rezk completions `arXiv:2401.11752v7` and polynomial universe Rezk completions `arXiv:2612.16604v1`) leaves the consistency and independence of functor-category commutation open.

In the primary source ([arXiv:2601.04814](https://arxiv.org/abs/2601.04814)), the authors state verbatim: "To deal with that problem, one uses the Rezk completion, which completes a category into a univalent one."

## Sources

- Kobe Wullaert and Niels van der Weide, "The Rezk Completion for Elementary Topoi", *31st International Conference on Types for Proofs and Programs (TYPES 2025)*, LIPIcs Vol. 384, pp. 8:1–8:23, [doi:10.4230/LIPIcs.TYPES.2025.8](https://doi.org/10.4230/LIPIcs.TYPES.2025.8), Section 2, Example 11 (p. 8:7).
- Kobe Wullaert and Niels van der Weide, "The Rezk Completion for Elementary Topoi", [arXiv:2601.04814v1](https://arxiv.org/abs/2601.04814), January 2026.
