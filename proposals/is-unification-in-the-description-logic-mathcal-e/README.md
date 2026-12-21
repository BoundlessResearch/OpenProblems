# Is unification in the description logic $\mathcal{EL}$ with respect to unrestricted general TBoxes (GCIs) decidable?

## Question

An $\mathcal{EL}$ concept description is built from concept names, concept variables, $\top$, conjunction $\sqcap$ and existential restrictions $\exists r.C$. A general TBox is a finite set of general concept inclusions (GCIs) $C\sqsubseteq D$ between ground concepts, with semantic consequence $\sqsubseteq_T$ taken over all models. An $\mathcal{EL}$-unification problem is a finite set of subsumption constraints $C\sqsubseteq^? D$, and it is unifiable with respect to $T$ if some substitution of ground $\mathcal{EL}$ concepts for the variables makes every constraint hold modulo $T$. Is unifiability in $\mathcal{EL}$ with respect to arbitrary (unrestricted) general TBoxes decidable?

## Known

Baader, Borgwardt and Morawska (KR 2012) show decidability of $\mathcal{EL}$-unification with respect to cycle-restricted general TBoxes, and Baader and Fernández Gil (DL 2024, CEUR-WS Vol. 3739) extend the cycle-restricted case; the unrestricted general-TBox case is stated as still an open problem, and no 2025–2026 resolution was found. $\mathcal{EL}$ underlies the OWL 2 EL profile and SNOMED CT. The site entry CS-H-KR-0029 is decidability of DISunification in $\mathcal{EL}$ (a different question), and CS-D-LANG-0053 is algebraic intersection-type unification; the problem also fits logic/verification. Caveat: the exact "still an open problem" sentence sits in a CID-font CEUR PDF that could not be extracted verbatim, so the open status was corroborated from the surrounding literature.

## Sources

- [Unification in the Description Logic $\mathcal{EL}$ without the Top Concept modulo Cycle-Restricted Ontologies (DL 2024)](https://ceur-ws.org/Vol-3739/abstract-5.pdf)
