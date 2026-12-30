# Decidability of Coverability for Petri Nets with One Reset Arc and One Inhibitor Arc

## Question

Is the coverability problem decidable for Petri nets augmented with at most one reset arc and at most one inhibitor arc (without any hierarchical constraint between the reset and inhibitor places)? Formally, given a Petri net $N = (P, T, F, \mathrm{post})$ with $|T \times P \cap F^{-1}(\{R\})| \le 1$ and $|T \times P \cap F^{-1}(\{I\})| \le 1$, an initial marking $M_0 \in \mathbb{N}^P$, and a target marking $M_t \in \mathbb{N}^P$, is it decidable whether there exists a reachable marking $M$ such that $M(p) \ge M_t(p)$ for all $p \in P$?

## Known

- In *On Petri Nets with Hierarchical Special Arcs* (CONCUR 2017 / `arXiv:1707.01157v1`, Sections 6 and 7), S. Akshay, Supratik Chakraborty, Ankush Das, Vishal Jagannath, and Sai Sandeep introduce a strict total-order hierarchy condition on the set of places incident to special (reset, transfer, and inhibitor) arcs, proving that coverability is decidable for hierarchical Petri nets with reset, transfer, and inhibitor arcs (and boundedness is decidable for hierarchical nets with reset and transfer arcs).
- Without hierarchy, the boundary between decidable and undecidable special-arc combinations is razor-thin: coverability is decidable for Petri nets with arbitrary reset arcs alone and for Petri nets with one inhibitor arc alone (and reachability is decidable for one inhibitor arc), whereas coverability becomes undecidable once a net has either two inhibitor arcs or one reset arc and two inhibitor arcs (`arXiv:1707.01157v1`, Section 6).
- Even boundedness is already undecidable for Petri nets with one reset arc and one inhibitor arc without hierarchy (`arXiv:1707.01157v1`, Section 6, Problem 1 discussion), and coverability for non-hierarchical Petri nets with one reset arc and one inhibitor arc remains open.

In the primary source ([arXiv:1707.01157](https://arxiv.org/abs/1707.01157)), the authors state verbatim: "For both these combinations, we show that the termination problem is as hard as deciding positivity for linear recurrent sequences -- a long-standing open problem."

## Sources

- S. Akshay, Supratik Chakraborty, Ankush Das, Vishal Jagannath, and Sai Sandeep (2017), *On Petri Nets with Hierarchical Special Arcs*, CONCUR 2017 ([arXiv:1707.01157v1](https://arxiv.org/abs/1707.01157)), Section 6 (Problem 1) and Section 7.
