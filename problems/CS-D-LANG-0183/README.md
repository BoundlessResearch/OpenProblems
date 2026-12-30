# Engelfriet's conjecture: is every macro tree translation with linearly many distinct output subtrees realised by an attributed tree transducer with look-around?

## Question

Let $M$ be a total deterministic macro tree transducer with regular look-ahead, and suppose its translation has linear increase of the number of distinct output subtrees: there is a constant $c$ such that for every input tree $t$ the output $M(t)$ has at most $c\cdot|t|$ pairwise distinct subtrees. Is the translation of $M$ then realised by a (noncircular, deterministic) attributed tree transducer with regular look-around?

## Known

Maneth (Definability Results for Tree Transducers, Dagstuhl Seminar 23202 Regular Transformations, Dagstuhl Reports 13(5), 2023) presents "preliminary results concerning the conjecture (of Joost Engelfriet), that a macro tree translation can be realised by an attributed transducer (with look-around) if and only if the translation has linear increase of the number of distinct output subtrees with respect to the input tree size." Gallot, Maneth, Nakano and Peyrat (Deciding Linear Height and Linear Size-to-Height Increase for Macro Tree Transducers, arXiv:2307.16500v4, 2024, conclusion) call proving this conjecture "one major open problem in the field". The direction from attributed transducers to linear increase is elementary: each output node is produced by a right-hand-side position of a rule instance at an input node, so there are at most a constant times $|t|$ distinct output subtrees; the open content is the converse, stated here. arXiv and web searches (December 2026) found no resolution. Related entries: equivalence of deterministic attributed tree transducers, functionality of nondeterministic attributed tree transducers (CS-D-LANG-0106) and top-down definability of macro tree translations (CS-F-LOG-0055).

## Sources

- [Definability Results for Tree Transducers (Maneth), in Regular Transformations (Dagstuhl Seminar 23202), Dagstuhl Reports 13(5)](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume13/issue05/23202/html/DagRep.13.5.96/DagRep.13.5.96.html)
- [Deciding Linear Height and Linear Size-to-Height Increase for Macro Tree Transducers](https://arxiv.org/abs/2307.16500)
