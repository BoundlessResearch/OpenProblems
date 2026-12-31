# Formalization of the Ordinary Lovász Local Lemma in PV_1 and Deterministic Polynomial-Time Search Witnessing

## Question

Can the ordinary (variable-model / Moser–Tardos) Lovász Local Lemma (LLL) be formalized in Cook's bounded arithmetic theory $\mathsf{PV}_1$? By $\mathsf{PV}_1$ witnessing, such a formalization would unconditionally yield a deterministic polynomial-time algorithm for the corresponding LLL good-assignment search problem (such as finding a satisfying assignment for $k$-CNF instances satisfying the standard LLL threshold), and would therefore carry major algorithmic consequences beyond Bounded Arithmetic.

## Known

From the source abstract (arXiv:2612.04782):

> "We study feasible proofs of the Lovász Local Lemma (LLL) in the framework of Bounded Arithmetic."


- In *Feasible Proofs of the Lovász Local Lemma* (`arXiv:2612.04782v1`, December 2026, Section 1), Om Swostik Mishra and Dimitrios Tsintsilidas formalize the Moser–Tardos theorem in $\mathsf{APC}_1$ under the standard LLL condition whenever conditional probabilities of bad events are efficiently computable (e.g., $k$-CNF), yielding a deterministic polynomial-time many-one reduction of the LLL search problem to $\mathsf{LossyCode}$, and formalize the general circuit-indicator LLL in $\mathsf{APC}_2$ via Jeřábek's approximate counting by hashing.
- Within weaker bounded arithmetic theories ($\mathsf{PV}_1$), Mishra and Tsintsilidas formalize only strengthened or restricted LLL regimes: the Chandrasekaran–Goyal–Haeupler algorithm under constant exponent slack, and the deterministic Moser–Tardos construction for bounded dependency degree $d$ and fixed multiplicative slack $\varepsilon > 0$. They also formalize the Haeupler–Harris parallel construction in $\mathsf{VNC}^2$ in the symmetric atomic-event setting with constant multiplicative slack.
- By witnessing theorems for $\mathsf{PV}_1$ (whose $\Sigma^b_1$-definable functions coincide with $\mathsf{FP}$), a proof of the ordinary (slack-free) LLL in $\mathsf{PV}_1$—even for $k$-CNF bad events—would immediately establish a deterministic polynomial-time algorithm for the Moser–Tardos search problem without slack, which remains open. (Earlier algorithmic LLL constructions by Beck, Moser–Tardos, and Chandrasekaran–Goyal–Haeupler require either exponential slack, randomized resamplings, or constant/super-constant slack for deterministic polynomial-time search.)

## Sources

- Om Swostik Mishra and Dimitrios Tsintsilidas (2026), *Feasible Proofs of the Lovász Local Lemma* ([arXiv:2612.04782v1](https://arxiv.org/abs/2612.04782)), Section 1 and Section 6.
