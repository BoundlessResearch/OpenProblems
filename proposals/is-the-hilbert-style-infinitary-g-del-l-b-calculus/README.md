# Is the Hilbert-style infinitary Gödel–Löb calculus $\mathsf{HGL}_{\omega_1}$ complete for transitive conversely well-founded Kripke models?

## Question

Formulas of $L_{\omega_1}$ modal logic are built from propositional atoms by $\to$, $\neg$, $\Box$ and conjunctions $\bigwedge X$ and disjunctions $\bigvee X$ of countable sets $X$ of formulas. $\mathsf{HGL}_{\omega_1}$ is the infinitary classical calculus $\mathsf{HCL}_{\omega_1}$ (propositional axioms, modus ponens, $\bigwedge X\to A$ and $A\to\bigvee X$ for $A\in X$, and the infinitary rules: from $A\to B$ for all $B\in X$ infer $A\to\bigwedge X$, and dually for $\bigvee$) extended by necessitation, Barcan's formula $\bigwedge\{\Box A:A\in X\}\to\Box\bigwedge X$, $\mathsf K$, $\Box A\to\Box\Box A$ and Löb's axiom $\Box(\Box A\to A)\to\Box A$; proofs are well-founded, possibly infinitely branching trees. Question 3.3 of the source: is every $L_{\omega_1}$ modal formula that is true at every world of every Kripke model with transitive and conversely well-founded accessibility relation provable in $\mathsf{HGL}_{\omega_1}$?

## Known

Mojtahedi, Pakhomov and Soldà, "Infinitary provability logic" (arXiv:2609.24795v1, Sep 2026), prove that $\mathsf{HK}_{\omega_1}$ and $\mathsf{HK4}_{\omega_1}$ are sound and complete for all, respectively all transitive, Kripke frames, and that a non-well-founded deep-inference calculus $\mathsf{SGL}^\infty_{\omega_1}$ is sound and complete for transitive conversely well-founded Kripke frames; $\mathsf{HGL}_{\omega_1}$ is shown sound for these frames and for provability over admissible sets (via Kripke–Platek set theory). They state that "a complete Hilbert-style axiomatization for infinitary GL remains open" and ask in Question 3.3: "Is the Hilbert-style system $\mathsf{HGL}_{\omega_1}$ complete for conversely well-founded transitive Kripke models?" Equivalently, whether $\mathsf{SGL}^\infty_{\omega_1}$ proves anything beyond $\mathsf{HGL}_{\omega_1}$. For finitary $\mathsf{GL}$ completeness holds (Segerberg). The question is freshly posed and has a single source. arXiv and web searches in December 2026 found no resolution. Nearest site entry: CS-F-LOG-0122 (uniform interpolants for $\mathsf{GL}$ and $\mathsf{Grz}$).

## Sources

- [Infinitary provability logic](https://arxiv.org/abs/2609.24795)
