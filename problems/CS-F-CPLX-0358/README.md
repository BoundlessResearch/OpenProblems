# Does regular resolution strictly effectively simulate resolution?

## Question

A strict effective simulation of resolution by regular resolution is a polynomial-time computable map $f$ on CNF formulas such that $f(\Gamma)$ is satisfiable iff $\Gamma$ is, and whenever $\Gamma$ has a resolution refutation of size $s$, $f(\Gamma)$ has a regular resolution refutation of size polynomial in $|\Gamma|+s$. Does such an $f$ exist?

## Known

Buss and Yolcu (Regular resolution effectively simulates resolution, Information Processing Letters 2024, arXiv:2402.15871) prove that regular resolution effectively simulates resolution in the sense of Pitassi and Santhanam, where $f(\Gamma,s)$ also receives a size parameter (their construction needs the proof height). Remark 1.2 defines strict effective simulation by omitting the parameter, and Section 1 states: "It is an open question whether regular resolution strictly effectively simulates resolution"; it is Question 3.2 of the paper. Regular resolution and resolution are separated under ordinary p-simulation (Alekhnovich, Johannsen, Pitassi and Urquhart; Urquhart; Vinyals et al.). Effective simulations are tied to weak automatability; see the entry on weak automatability of Resolution (CS-F-CPLX-0245). arXiv searches (titles with "regular resolution"; abstracts with "effective simulation" and resolution) and a web search in December 2026 found no resolution.

## Sources

- [Regular resolution effectively simulates resolution](https://arxiv.org/abs/2402.15871)
