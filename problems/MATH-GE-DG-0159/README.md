# NP-Hardness of Lower-Left-Anchored Rectangle Packing (LLARP)

## Question

Given a finite set $P \subset [0, 1]^2$ of distinct rational points in the unit square and a rational threshold $\alpha \in [0, 1]$, the **Lower-Left-Anchored Rectangle Packing ($\mathrm{LLARP}$)** decision problem asks whether there exists a collection of pairwise interior-disjoint, axis-aligned empty rectangles $\{R_p \subseteq [0, 1]^2\}_{p \in P}$—where each non-empty rectangle $R_p$ has its lower-left corner at $p$ and contains no other points of $P$ in its interior—whose total area is at least $\alpha$.

**Open Problem (`LIPIcs.ESA.2019.8`, Abstract):** *"Maybe even more surprisingly, it is not known whether LLARP – or any ARP-problem with only one anchor – is NP-hard."*

## Known

From the source abstract (arXiv:2102.08181):

> "Consider a set P of points in the unit square U, one of them being the origin."


- Antoniadis, Biermeier, Cristi, Damerius, Hoeksma, Kaaser, Kling, and Nölke (`LIPIcs.ESA.2019.8`) proved $\mathrm{NP}$-hardness and a $\mathrm{PTAS}$ for Center-Anchored Rectangle Packing ($\mathrm{CARP}$, where anchors lie in rectangle interiors), and gave exact/approximation algorithms for $\mathrm{LLARP}$ under $\varepsilon$-perturbation or $\varepsilon$-overlap resource augmentation.
- Corner-anchored *square* packing is $\mathrm{NP}$-hard (Akitaya et al., MFCS 2018), whereas Boundary-Anchored Rectangle Packing ($\mathrm{BARP}$) is solvable in linear time (Biedl, Biniaz, Maheshwari, and Mehrabi, CCCG 2017).
- Follow-up work on $\mathrm{LLARP}$ (Damerius, Kaaser, Kling, and Schneider, `arXiv:2102.08181`, 2021) improved the greedy `TilePacking` worst-case coverage bound toward Freedman's 50% conjecture while reiterating that the computational complexity of $\mathrm{LLARP}$ remains unknown.

## Sources

- Antonios Antoniadis, Felix Biermeier, Andrés Cristi, Christoph Damerius, Ruben Hoeksma, Dominik Kaaser, Peter Kling, and Lukas Nölke, "On the Complexity of Anchored Rectangle Packing", *27th Annual European Symposium on Algorithms (ESA 2019)*, LIPIcs Vol. 144, pp. 8:1–8:14, [doi:10.4230/LIPIcs.ESA.2019.8](https://doi.org/10.4230/LIPIcs.ESA.2019.8), Abstract and Section 1.
- Christoph Damerius, Dominik Kaaser, Peter Kling, and Florian Schneider, "On Greedily Packing Anchored Rectangles", [arXiv:2102.08181](https://arxiv.org/abs/2102.08181), Feb 2021, Section 1.
