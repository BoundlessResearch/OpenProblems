# Full Conservativity of the Dedukti Encoding of the Cumulative Calculus of Constructions

## Question

Consider the encoding of the Cumulative Calculus of Constructions ($\mathrm{CC}$, featuring impredicativity, universe cumulativity, and dependent product covariance) in the $\lambda\Pi$-calculus modulo rewriting (Dedukti) constructed by Felicissimo and Winterhalter (FSCD 2024, Section 4), with inverse translation functions $\|\Gamma\| : \mathrm{Ctx}_o \to \mathrm{Ctx}_{\mathrm{CC}}$ and $|{-}| : \Lambda_o \to \Lambda_{\mathrm{CC}}$ on object terms $\Lambda_o$ and object contexts $\mathrm{Ctx}_o$.

Does this encoding satisfy **full conservativity** without restricting the Dedukti witness term $t$ to lie in the set of object terms $\Lambda_o$? Specifically, for every $\Gamma \in \mathrm{Ctx}_o$ and $A \in \Lambda_o$ such that $\|\Gamma\| \vdash_{\mathrm{CC}} |A| : n$ for some universe level $n$, if $\Gamma \vdash t : \mathrm{El}_n\, A$ is derivable in the Dedukti encoding for an *arbitrary* (possibly non-object) Dedukti term $t$, does there necessarily exist a term $t' \in \Lambda_{\mathrm{CC}}$ such that $\|\Gamma\| \vdash_{\mathrm{CC}} t' : |A|$? Equivalently, can Assaf's (TLCA 2015) logical relations technique be adapted to establish full conservativity for this $\beta R_1$ encoding?

## Known

From the source abstract (arXiv:2609.24604):

> "The Lean proof assistant has a rich library of mathematical formalizations that are interesting to users of other proof assistants."


- **Confluence and soundness (Felicissimo and Winterhalter, FSCD 2024, Sections 5 and 7):** The rewrite system $\beta R_1$ (combining $\beta$-reduction with the encoding's universe-lifting, decoding, and guarded product rules) is proved confluent, preserves typing, and is sound with respect to $\mathrm{CC}$ via the inverse translation $|{-}|$ and its extension $|{-}|_\bullet$ on extended object terms $\Lambda_o^\bullet$: if $\Gamma \vdash_{\mathrm{CC}} t : A$, then there exist $\Gamma' \in \mathrm{Ctx}_o$ and $t', A' \in \Lambda_o$ with $\|\Gamma'\| = \Gamma$, $|t'| = t$, $|A'| = A$, and $\Gamma' \vdash t' : \mathrm{El}_n\, A'$.
- **Conservativity for object terms (Felicissimo and Winterhalter, FSCD 2024, Theorem 33):** When the Dedukti witness $t$ is assumed to lie in $\Lambda_o$ (and $\Gamma \in \mathrm{Ctx}_o$, $A \in \Lambda_o$ with $\|\Gamma\| \vdash_{\mathrm{CC}} |A| : n$), $\Gamma \vdash t : \mathrm{El}_n\, A$ implies $\|\Gamma\| \vdash_{\mathrm{CC}} |t| : |A|$. Extending this to arbitrary Dedukti terms $t$ (full conservativity) is left open as a conjecture in Section 10.
- **Logical relations vs. arrow-free encodings (Assaf 2015; Felicissimo 2024, 2026):** Assaf (TLCA 2015; PhD thesis, 2015) used logical relations to prove full conservativity for Cousineau--Dowek embeddings of functional Pure Type Systems without cumulativity/product covariance. Felicissimo (FSCD 2022; PhD thesis, Sept. 2024; *Conservativity Made Easy*, 2026) developed an alternative Dedukti encoding methodology that bans arrow-producing rewrite rules to simplify full conservativity proofs for functional PTSs (and bidirectional variants), rather than proving full conservativity for the FSCD 2024 cumulative $\mathrm{CC}$ encoding. Blanqui and Vaishnav (`arXiv:2609.24604v1`, Sept. 2026) encode Lean's type theory in Dedukti, leaving conservativity of their encoding as future work.
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`DeduktiCCEncoding`, `se1113_open_problem`) treats `ccTyped`, `dkTyped`, `encCtx`, `encTy`, and `encTerm` as unconstrained abstract fields rather than encoding Felicissimo--Winterhalter's concrete $\mathrm{CC}$ rules and $\beta R_1$ Dedukti rewrite system.

## Sources

- Thiago Felicissimo and Théo Winterhalter, *Impredicativity, Cumulativity and Product Covariance in the Logical Framework Dedukti*, 9th International Conference on Formal Structures for Computation and Deduction (FSCD 2024), LIPIcs Vol. 299, Article 21, pp. 21:1--21:23, DOI [`10.4230/LIPIcs.FSCD.2024.21`](https://doi.org/10.4230/LIPIcs.FSCD.2024.21), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol299-fscd2024/LIPIcs.FSCD.2024.21/LIPIcs.FSCD.2024.21.pdf), [HAL `hal-04470850`](https://hal.science/hal-04470850).
- Ali Assaf, *Conservativity of Embeddings in the $\lambda\Pi$ Calculus Modulo Rewriting*, 13th International Conference on Typed Lambda Calculi and Applications (TLCA 2015), LIPIcs Vol. 38, pp. 31--44, DOI [`10.4230/LIPIcs.TLCA.2015.31`](https://doi.org/10.4230/LIPIcs.TLCA.2015.31).
- Thiago Felicissimo, *Adequate and Computational Encodings in the Logical Framework Dedukti*, FSCD 2022, LIPIcs Vol. 228, pp. 25:1--25:18, [`arXiv:2205.02883v1`](https://arxiv.org/abs/2205.02883), and *Conservativity Made Easy: Revising the Dedukti Methodology*, Tribute to Gilles Dowek (2026), [PDF](https://deducteam.gitlabpages.inria.fr/tribute-to-gilles/felicissimo.pdf).
- Frédéric Blanqui and Rishikesh Vaishnav, *Encoding Lean's Type Theory in Dedukti*, [`arXiv:2609.24604v1`](https://arxiv.org/abs/2609.24604) (2026).
