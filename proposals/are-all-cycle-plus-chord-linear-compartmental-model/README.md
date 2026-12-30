# Are all cycle-plus-chord linear compartmental models generically locally identifiable (Conjecture 3.18)?

## Question

A linear compartmental model is a directed graph on compartments with positive edge rates; the model studied here has input and output at a single compartment and no leaks. Its input-output behaviour is captured by the coefficients of the transfer function, equivalently the characteristic polynomials of the compartmental matrix $A(a)$ and of its $(0,0)$-minor. Start from the directed $n$-cycle ($n\ge 3$) and add either a nonempty set of incoming chords $v\to 0$ (the "cycle" models) or a nonempty set of outgoing chords $0\to v$ (the "wing" models). Is every such model generically locally identifiable, i.e. for a generic choice of positive rates only finitely many rate vectors yield the same transfer function?

## Known

Gerberding, Obatake and Shiu (Identifiability of Linear Compartmental Models: The Effect of Moving Inputs, Outputs, and Leaks, arXiv:1910.13549, October 2019; v2) prove generic local identifiability when all incoming or all outgoing chords are present (Theorem 3.14) and when 1 incoming chord or 1 or 2 outgoing chords are added (Theorem 3.19; not 2 incoming chords), and pose the general case as Conjecture 3.18 ("Despite much progress, the following basic question remains open: Which linear compartmental models are identifiable?"). The adjacent work of Ahmed et al. (arXiv:2412.05283, 2024-2025) characterises pure directed-cycle models only, not cycle-plus-chord models, so Conjecture 3.18 is open. Related singular-locus questions for compartmental-model identifiability are catalogued as CS-J-CB-0033 and CS-J-CB-0037.

## Sources

- [Identifiability of Linear Compartmental Models: The Effect of Moving Inputs, Outputs, and Leaks](https://arxiv.org/abs/1910.13549)
