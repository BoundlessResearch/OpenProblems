# Exact Parameterized Complexity of Path Tape Reconfiguration (Path-Tape-Rec)

## Question

In the **Tape Reconfiguration** problem (`Tape-Rec`), we are given a finite ground set $\Sigma$ of symbols, a graph $G$ representing allowed tape layouts, and $k$ initial paths (tapes) $s_1, \dots, s_k$ together with $k$ target paths $t_1, \dots, t_k$ over $\Sigma$ (covering $\Sigma$), parameterized by $k$. At each reconfiguration step, the head of one tape may slide along an edge to an adjacent symbol while maintaining the invariant that the union of the $k$ tapes covers $\Sigma$. In the **$\mathrm{Path\text{-}Tape\text{-}Rec}$** restriction, each tape's configuration is constrained to paths rather than arbitrary subgraphs/trees.

Parameterized by the number of tapes $k$, what is the exact parameterized complexity class of $\mathrm{Path\text{-}Tape\text{-}Rec}$?

**Open Problem (`LIPIcs.ESA.2025.29` / `arXiv:2505.00988v1`, Section 3.4):** *"We were not able to determine if the problem is $\mathrm{XL}$-complete or not and leave as an open problem the exact complexity of $\mathrm{Path\text{-}Tape\text{-}Rec}$."*

## Known

From the source abstract (arXiv:2505.00988):

> "A dominating set of a graph $G=(V,E)$ is a set of vertices $D \subseteq V$ whose closed neighborhood is $V$, i.e., $N[D]=V$."


- Bousquet, Deschamps, Mary, Mouawad, and Pierron (`LIPIcs.ESA.2025.29` / `arXiv:2505.00988v1`, May 2025) introduced Tape Reconfiguration as a master problem to establish that Token Sliding Dominating Set Reconfiguration (`TS-DSR`) is $\mathrm{XL}$-complete even on bounded pathwidth graphs and when parameterized by $k + \mathrm{fvs}$.
- They proved that general `Tape-Rec` on subdivided stars is $\mathrm{XL}$-complete, whereas for the path-restricted variant $\mathrm{Path\text{-}Tape\text{-}Rec}$ they established $\mathrm{W}[*]$-hardness (Theorem 18) without matching $\mathrm{XL}$-completeness or an upper bound strictly below $\mathrm{XL}$.

## Sources

- Nicolas Bousquet, Quentin Deschamps, Arnaud Mary, Amer E. Mouawad, and Théo Pierron, "The Tape Reconfiguration Problem and Its Consequences for Dominating Set Reconfiguration", *33rd Annual European Symposium on Algorithms (ESA 2025)*, LIPIcs Vol. 351, pp. 29:1–29:15, [doi:10.4230/LIPIcs.ESA.2025.29](https://doi.org/10.4230/LIPIcs.ESA.2025.29); full version [arXiv:2505.00988v1](https://arxiv.org/abs/2505.00988), May 2, 2025, Section 3.4.
