# Improving LBAE and SCAE Query Time to O(ℓ + log log n) for General Length-ℓ String Edits

## Question

Fix an input string $T$ of length $n > 0$ over a linearly sortable integer alphabet $\Sigma$ of size $\sigma$ in the word-RAM model with word size $\Omega(\log n)$. For a factor-replacement edit operation $\phi(i, j, w)$ yielding the edited string $T' = T[1..i-1]\, w\, T[j+1..n]$ (covering insertions, deletions, and substitutions of strings of length $\ell \ge 1$, where $\ell = |w|$), the **Longest Border After Edit (LBAE)** query outputs the longest border of $T'$, and the **Shortest Cover After Edit (SCAE)** query outputs the shortest cover (quasiperiod) of $T'$. (After answering a query, the edit is discarded, so subsequent queries still apply to $T$.)

Can an $O(n)$-space (and $O(n)$-time preprocessed) data structure answer both LBAE and SCAE queries in $O(\ell + \log\log n)$ time for general edit operations of length $\ell$?

## Known

From the source abstract (arXiv:2402.17428):

> "This paper investigates the (quasi-)periodicity of a string when the string is edited."


- **$O(\ell \log n)$ general after-edit bound (Mitani, Mieno, Seto, and Horiyama, CPM 2024, Theorems 12 and 17; `arXiv:2402.17428v2`):** Given $T$ of length $n$, an $O(n)$-space data structure can be constructed in $O(n)$ time that answers both LBAE and SCAE queries for any edit operation $\phi(i, j, w)$ of length $\ell = |w|$ in $O(\ell \log n)$ time (stated in `arXiv:2402.17428v2` Theorem 12/18 as $O(\beta(n, \ell) + \ell + \log n) \subseteq O(\ell \log n)$ via strict online border-array updates taking $O(\log n)$ worst-case time per character of $w$).
- **$O(\log\log n)$ single-character LBAE bound (CPM 2024, Section 5, p. 24:13):** When the edit modifies only a single character ($\ell = 1$), LBAE queries can be answered in $O(\log(\min\{\log n, \sigma\})) = O(\log\log n)$ time using $O(n)$ space by precomputing all $O(n)$ one-mismatch borders (at most $O(\min\{\log n, \sigma\})$ triples per position) and binary searching. That approach stores all one-mismatch borders explicitly and does not extend straightforwardly to $\ell \ge 2$ or to SCAE, leaving $O(\ell + \log\log n)$ open in general.
- **Dynamic border maintenance:** In the fully dynamic model (persistent updates rather than after-edit queries), Amir, Boneh, Charalampopoulos, and Kondratovsky (ESA 2019, Corollary 19) maintain the longest border in $|S|^{o(1)}$ time per substitution, and Charalampopoulos, Kociumaka, and Wellnitz (`arXiv:2004.08350`) imply an $O(\log^3 n)$-time (w.h.p.) PILLAR-model maintenance algorithm; maintaining shortest covers dynamically also remains open.
- **Lean 4 formalization note:** Staged prose-only; the supplied `Domain5_DatabasesDMIR.lean` (`db1115_lbae_scae_open`) relies on an unverified `MachineModel.WordRAM` model, masks unbounded `Nat` alphabet symbols modulo $2^{\mathrm{stdWordWidth}}$ (aliasing distinct characters such as $0$ and $2^w$), and omits the index invariant $\mathrm{pos} \le |T|$.

## Sources

- Kazuki Mitani, Takuya Mieno, Kazuhisa Seto, and Takashi Horiyama, *Shortest Cover After Edit*, 35th Annual Symposium on Combinatorial Pattern Matching (CPM 2024), LIPIcs Vol. 296, Article 24, pp. 24:1--24:15, DOI [`10.4230/LIPIcs.CPM.2024.24`](https://doi.org/10.4230/LIPIcs.CPM.2024.24), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol296-cpm2024/LIPIcs.CPM.2024.24/LIPIcs.CPM.2024.24.pdf), [`arXiv:2402.17428v2`](https://arxiv.org/abs/2402.17428).
- Amihood Amir, Itai Boneh, Panagiotis Charalampopoulos, and Eitan Kondratovsky, *Repetition Detection in a Dynamic String*, 27th Annual European Symposium on Algorithms (ESA 2019), LIPIcs Vol. 144, Article 5, pp. 5:1--5:18, DOI [`10.4230/LIPIcs.ESA.2019.5`](https://doi.org/10.4230/LIPIcs.ESA.2019.5).
