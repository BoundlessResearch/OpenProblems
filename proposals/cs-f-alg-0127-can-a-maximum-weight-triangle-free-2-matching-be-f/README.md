# Can a maximum-weight triangle-free 2-matching be found in polynomial time?

## Question

A triangle-free 2-matching of a graph $G$ is a subgraph of maximum degree at most 2 that contains no triangle. Given non-negative edge weights, the Maximum-Weight Triangle-free 2-Matching problem (WTF2M) asks for such a subgraph of maximum total weight. Is there an exact polynomial-time algorithm for WTF2M?

## Known

Bosch-Calvo, Grandoni, Kobayashi and Noguchi ("A PTAS for Weighted Triangle-free 2-Matching", IPCO 2026, arXiv:2603.09144) give a polynomial-time approximation scheme and write: "It remains an important open problem in the area to find an exact polynomial-time algorithm for WTF2M, if one exists." The unweighted triangle-free ($C_{\le3}$-free) 2-matching problem is solvable in polynomial time (Hartvigsen). This problem is distinct from, and cross-referenced with, the maximum square-free ($C_{\le4}$-free) 2-matching problem (site entry CS-F-ALG-0081). An algorithm attributed to Paluch is unpublished and unverified. arXiv and web searches through December 2026 found no resolution.

## Sources

- [A PTAS for Weighted Triangle-free 2-Matching](https://arxiv.org/abs/2603.09144)
