# Sound and Complete Finite Schematic Axiomatization for the Expanding-Domain Intuitionistic Temporal Logic ITLe

## Question

Does there exist a sound and complete finite schematic deductive calculus (with finitely many axiom schemas and finitely many schematic inference rules closed under uniform substitution) for the full expanding-domain intuitionistic linear temporal logic $\mathrm{ITL}^{\mathrm{e}}$ over the signature $\{\bot, \land, \lor, \to, \bigcirc, \Diamond, \Box\}$?

In $\mathrm{ITL}^{\mathrm{e}}$, formulas are evaluated at worlds $w$ of intuitionistic dynamic posets $(W, \le, S, V)$ satisfying forward confluence ($w \le v \implies S(w) \le S(v)$) and monotone atomic valuations ($w \le v \implies V(w) \subseteq V(v)$), where $\bigcirc$, $\Diamond$, and $\Box$ quantify over forward iterates $S^k(w)$ ($k \ge 0$).

## Known

- Boudou, Diéguez, and Fernández-Duque (*A Decidable Intuitionistic Temporal Logic*, CSL 2017 / `arXiv:1704.02847v1`, Section 7) prove the finite model property and decidability for $\mathrm{ITL}^{\mathrm{e}}$, and write verbatim: *"Finally, we leave open the problem of finding a sound and complete axiomatization for $\mathrm{ITL}^{\mathrm{e}}$."*
- Subsequent work by the authors resolved only fragments or topological restrictions: Boudou and Diéguez (`arXiv:1804.03217v1`) and Boudou, Diéguez, and Fernández-Duque (`arXiv:1910.00907v1`) axiomatized the $\Box$-free fragment $\mathrm{ITL}^{\mathrm{e}}_{\Diamond}$ and dynamic topological logics without $\Box$, noting that extending completeness to full $\Box$ (*henceforth*) remains open.
- In *Exploring the Jungle of Intuitionistic Temporal Logics* (TPLP 2021 / `arXiv:1912.12895v2`, Section 9, Question 1(b)), Boudou, Diéguez, Fernández-Duque, and Kremer study the natural candidate axiom system $\mathsf{CDTL}_{\Diamond\Box}$ (formerly $\mathsf{ITL}^{\mathsf{CD}}$, sound for expanding posets) and explicitly keep its completeness for $\mathrm{ITL}^{\mathrm{e}}$ open: *"Specifically, the following are left open. Question 1: Are the logics ... (b) $\mathsf{CDTL}_{\Diamond\Box}$ and $\mathsf{CDTL}_{\Box}$ complete for the class of expanding posets?"*

## Sources

- **Primary source:** Joseph Boudou, Martín Diéguez, and David Fernández-Duque (2017), *A Decidable Intuitionistic Temporal Logic*, CSL 2017 / `arXiv:1704.02847v1`, Sections 2 and 7 ([arXiv:1704.02847](https://arxiv.org/abs/1704.02847)).
- **Status confirmation:** Joseph Boudou, Martín Diéguez, David Fernández-Duque, and Philip Kremer (2021), *Exploring the Jungle of Intuitionistic Temporal Logics*, TPLP 21(4):459–492 / `arXiv:1912.12895v2`, Section 9 Question 1(b) ([arXiv:1912.12895](https://arxiv.org/abs/1912.12895)).
- **Related fragment results:** `arXiv:1804.03217v1` and `arXiv:1910.00907v1` (axiomatization of the $\Box$-free fragment).
