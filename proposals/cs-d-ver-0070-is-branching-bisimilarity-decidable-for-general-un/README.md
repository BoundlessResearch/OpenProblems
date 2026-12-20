# Is branching bisimilarity decidable for general (unnormed) Basic Parallel Processes?

## Question

A BPP system is a finite set of rules $X\xrightarrow{a}\alpha$ where $X$ is a process constant, $a$ is a visible action or the silent action $\tau$, and $\alpha$ is a finite multiset of constants; a process is a finite multiset of constants, and a step rewrites one occurrence of a constant by a rule. Is there an algorithm that, given a BPP system and two processes, decides whether they are branching bisimilar (van Glabbeek–Weijland)?

## Known

Jančar ('Branching Bisimilarity of Normed BPA Processes as a Rational Monoid', LMCS 13(4:17), 2017, arXiv:1602.05151, p. 2) writes that the decidability results for branching bisimilarity "cannot be essentially extended, possibly with the exception of the full classes of BPA processes and of Basic Parallel Processes for which the decidability question remains open." Czerwiński, Hofman and Lasota (CONCUR 2011) proved decidability of branching bisimilarity for normed BPP; strong bisimilarity on BPP is PSPACE-complete, while weak bisimilarity on BPP is open (CS-D-VER-0018). The BPA half of the same sentence is CS-D-VER-0043. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Branching Bisimilarity of Normed BPA Processes as a Rational Monoid](https://arxiv.org/abs/1602.05151)
