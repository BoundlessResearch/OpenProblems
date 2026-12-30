# Exact Complexity of Splittability for Unambiguous Sequential VSet-Automata

## Question

Let $P$ be a regular document spanner represented as a sequential `vset`-automaton over alphabet $\Sigma$ and variable set $V$, extracting span tuples $P(d)$ from an input document $d \in \Sigma^*$. Given a regular splitter $S$, $P$ is **splittable** by $S$ if there exists a spanner $P'$ such that $P = P' \circ S$ (every tuple can be extracted from split chunks and recombined). The spanner $P$ and splitter $S$ satisfy the **highlander condition** if for every document $d$ and every tuple $t \in P(d)$, at most one split span in $S(d)$ covers $t$. Given an unambiguous sequential `vset`-automaton $A_P$ and splitter $A_S$ satisfying the highlander condition, what is the exact computational complexity of deciding splittability?

**Open Problem (`arXiv:1810.03367v2`, Section 11):** *"The complexity is also open if the input is restricted to unambiguous sequential `vset`-automata and the highlander condition holds."*

## Known

- Doleschal, Kimelfeld, Martens, Neven, and Niewerth (`arXiv:1810.03367v2`, extended version of Doleschal, Kimelfeld, Martens, Nahshon, and Neven, PODS 2019) showed that for unambiguous sequential `vset`-automata (`usvsa`) satisfying the highlander condition (or when $P$ is proper and $S$ is disjoint), both **split-correctness** and **self-splittability** are decidable in $\mathsf{PTIME}$.
- For **splittability** of general sequential `vset`-automata (`vsa`), the problem is in $\mathsf{EXPSPACE}$ and $\mathsf{PSPACE}$-hard, and becomes $\mathsf{PSPACE}$-complete when the highlander condition (or proper + disjoint) holds (yielding a $\mathsf{PSPACE}$ upper bound for the `usvsa` + highlander case, without matching upper and lower bounds).
- Subsequent work on document spanners and core/FC spanners (including Thompson, `arXiv:2208.01298`, and later `FC`/`ET`-program studies) has not resolved the exact complexity of splittability for `usvsa` under the highlander condition.

In the primary source ([arXiv:1810.03367](https://arxiv.org/abs/1810.03367)), the authors state verbatim: "Programs for extracting structured information from text, namely information extractors, often operate separately on document segments obtained from a generic splitting operation such as sentences, paragraphs, k-grams, HTTP requests, and so on."

## Sources

- Johannes Doleschal, Benny Kimelfeld, Wim Martens, Frank Neven, and Matthias Niewerth, "Split-Correctness in Information Extraction", [arXiv:1810.03367v2](https://arxiv.org/abs/1810.03367), May 2021 (extended version of Doleschal, Kimelfeld, Martens, Nahshon, and Neven, *PODS 2019*), Section 11.
- Sam M. Thompson, "Conjunctive Queries for Logic-Based Information Extraction", [arXiv:2208.01298](https://arxiv.org/abs/2208.01298), Aug 2022.
