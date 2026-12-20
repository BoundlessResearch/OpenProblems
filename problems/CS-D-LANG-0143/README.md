# Is full concurrent Kleene algebra, with parallel star and the exchange law, complete for downward-closed pomset languages?

## Question

CKA terms over a finite alphabet are built from $0$, $1$, letters, $+$, sequential composition $\cdot$, parallel composition $\parallel$, the sequential star $e^*$ and the parallel star $e^{(*)}$. The CKA axioms (Hoare, Möller, Struth and Wehrman) say that $(+,\cdot,0,1)$ with $^*$ is a Kleene algebra, $(+,\parallel,0,1)$ with $^{(*)}$ is a commutative Kleene algebra, and the exchange law $(e\parallel f)\cdot(g\parallel h)\le(e\cdot g)\parallel(f\cdot h)$ holds. A term denotes the set of series-parallel pomsets it generates, closed downward under Gischer's subsumption order. Is CKA complete for this semantics: if two terms denote the same downward-closed pomset language, is their equality derivable from the CKA axioms?

## Known

Kappé (An Elementary Proof of the FMP for Kleene Algebra, arXiv:2212.10931v4, January 2026, Section 6) writes: "Completeness for the full calculus of CKA, including both the parallel star operator and the exchange law, remains an open question, and it is known that existing techniques do not generalize to that setting." CKA was introduced by Hoare, Möller, Struth and Wehrman (CONCUR 2009). Laurence and Struth (2014) proved completeness of bi-Kleene algebra (parallel star, no exchange law) for series-parallel-rational pomset languages; Kappé, Brunet, Silva and Zanasi (Concurrent Kleene Algebra: Free Model and Completeness, ESOP 2018, arXiv:1710.02787) proved completeness of weak CKA (exchange law, no parallel star) via a syntactic downward closure, and their technique does not extend to the parallel star. Related entries: Kleene algebra with complements (CS-D-LANG-0101), completeness of GKAT axioms under word hypotheses (CS-D-SWE-0037), and completeness of the Lambek calculus for regular-language models (CS-H-NLP-0008). arXiv searches (titles with "concurrent Kleene algebra"; abstracts with "parallel star" and "exchange law") and a web search in December 2026 found no resolution.

## Sources

- [An Elementary Proof of the FMP for Kleene Algebra](https://arxiv.org/abs/2212.10931)
- [Concurrent Kleene Algebra: Free Model and Completeness](https://arxiv.org/abs/1710.02787)
