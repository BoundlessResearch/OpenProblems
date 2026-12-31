# Decidability of Finitely-Supported Data $\omega$-Language Inclusion for Büchi RNNAs

## Question
Given two Büchi regular nondeterministic nominal automata (Büchi RNNAs) $A$ and $B$ over an infinite alphabet of data names $\mathbb{A}$, is the finitely-supported data $\omega$-language inclusion problem
$$D^\omega(A) \cap \mathbb{A}^\omega_{\mathrm{fs}} \subseteq D^\omega(B) \cap \mathbb{A}^\omega_{\mathrm{fs}}$$
decidable?

## Known

From the source abstract (DOI:10.4230/LIPIcs.CONCUR.2021.4):

> "Infinite words over infinite alphabets serve as models of the temporal development of the allocation and (re-)use of resources over linear time."

Urbat, Hausmann, and Milius (CONCUR 2021) proved that unrestricted data $\omega$-language inclusion $D^\omega(A) \subseteq D^\omega(B)$ is decidable for Büchi RNNAs (Theorem 6.7). However, Remark 6.8 notes that their proof crucially relies on admitting non-finitely-supported infinite data words via Corollary 6.6, which fails when restricted to finitely-supported words $\mathbb{A}^\omega_{\mathrm{fs}}$. Decidability under the finite-support restriction remains open.

## Sources
- Henning Urbat, Daniel Hausmann, and Stefan Milius, "Nominal Büchi Automata with Name Allocation", CONCUR 2021, LIPIcs Vol. 203, Article 4, Remark 6.8. https://drops.dagstuhl.de/storage/00lipics/lipics-vol203-concur2021/LIPIcs.CONCUR.2021.4/LIPIcs.CONCUR.2021.4.pdf
