# Does extensional existential second-order logic capture an NP-intermediate problem?

## Question

Following Bodirsky and Guzmán Pro (arXiv:2511.08515, §§1 & 3), an existential second-order (ESO) sentence $\Psi$ over a finite relational signature $\tau$ is **syntactically extensional** if every existentially quantified relation symbol $R$ extends a distinct input relation symbol $R' \in \tau$ via a conjunct $\forall \bar{x}\,(R'(\bar{x}) \Rightarrow R(\bar{x}))$ with $R'$ appearing nowhere else in $\Psi$. (This is strictly more restrictive than hereditary ESO / closure under induced substructures, which contains all of SNP and hence already contains NP-intermediate problems under $\mathsf{P}\neq\mathsf{NP}$ by Feder–Vardi 1998 and Ladner's theorem.) Assuming $\mathsf{P}\neq\mathsf{NP}$, is there an extensional ESO sentence $\Psi$ whose finite-structure model-checking problem is NP-intermediate, i.e. in $\mathsf{NP}$ but neither in $\mathsf{P}$ nor $\mathsf{NP}$-complete?

## Known

Posed by Bodirsky and Guzmán Pro, *"On the Computational Power of Extensional ESO"* (arXiv:2511.08515, November 2025; LICS 2026). The abstract states: *"we conjecture that extensional ESO captures NP-intermediate problems."* By Theorem 4.6, extensional ESO corresponds in expressive power to the **complement** of hereditary first-order logic $\mathrm{HerFO}$; graph isomorphism and monotone dualization are discussed as candidate problems. By Ladner's theorem NP-intermediate problems exist if $\mathsf{P}\neq\mathsf{NP}$, but whether any such problem is definable in extensional ESO remains open. Related but distinct site entries: CS-F-LOG-0131 (whether every CSP in $\mathrm{HerFO}$ is of the form $\mathrm{Her}(\psi)$) and CS-F-CPLX-0168 (promise-CSP dichotomy).

## Sources

- [On the Computational Power of Extensional ESO](https://arxiv.org/abs/2511.08515)
