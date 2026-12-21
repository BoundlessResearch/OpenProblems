# Is finite-state satisfiability decidable for the temporal-depth-one fragment $\mathrm{HyperLTL}^1(\mathbf{F},\mathbf{G})$?

## Question

$\mathrm{HyperLTL}^1(\mathbf{F},\mathbf{G})$ is the hyperlogic fragment whose formulas consist of an arbitrary trace-quantifier prefix over a Boolean combination of the temporal operators $\mathbf{F}$ (eventually) and $\mathbf{G}$ (always) applied to purely propositional subformulas (temporal depth one). Finite-state satisfiability asks, given such a sentence $\varphi$, whether some finite Kripke structure satisfies $\varphi$. Is this problem decidable?

## Known

Mascle and Zimmermann ("The Keys to Decidable HyperLTL Satisfiability: Small Models or Very Simple Formulas", CSL 2020, arXiv:1907.05070) classify which syntactic restrictions make HyperLTL satisfiability decidable. For the temporal-depth-one fragment they prove a Tower lower bound and leave decidability over Kripke structures open: "another interesting problem left open is the decidability of $\mathrm{HyperLTL}^1(\mathbf{F},\mathbf{G})$ over Kripke structures." This concerns finite-state (Kripke-structure) satisfiability specifically, not general HyperLTL satisfiability. A distinct site entry on a related hyperlogic is CS-F-INFO-0058 (an exact threshold for quantitative HyperLTL). arXiv and web searches through December 2026 found no resolution.

## Sources

- [The Keys to Decidable HyperLTL Satisfiability: Small Models or Very Simple Formulas](https://arxiv.org/abs/1907.05070)
