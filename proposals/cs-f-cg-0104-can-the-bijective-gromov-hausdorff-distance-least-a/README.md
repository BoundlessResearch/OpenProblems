# Can the bijective Gromov–Hausdorff distance (least additive distortion) between two planar point sets be approximated within a constant factor in polynomial time?

## Question

For finite point sets $X,Y\subset\mathbb R^2$ with $|X|=|Y|$ let $d^{\mathrm{bij}}_{GH}(X,Y)=\tfrac12\min_\sigma\max_{x,x^\prime\in X}\bigl|\,\|x-x^\prime\|-\|\sigma x-\sigma x^\prime\|\,\bigr|$, the minimum over bijections $\sigma:X\to Y$. Is there a polynomial-time algorithm computing a value within a constant factor of $d^{\mathrm{bij}}_{GH}(X,Y)$?

## Known

Majhi ('A constant-factor approximation of the Gromov-Hausdorff distance in the plane', arXiv:2606.17051v2, September 2026) gives a polynomial-time $(1+\varepsilon)K_0$-approximation ($K_0<356$) of $d_{GH}$ for planar point sets, but for the bijective distance the final step needs a perfect matching compatible with the chosen signs; Section 6: "We do not know that one always exists, and leave the planar bijective problem open; equivalently open is the least additive distortion of Hall and Papadimitriou (2005) in the plane." Hall and Papadimitriou gave a polynomial-time 2-approximation of the additive distortion on the line and remarked NP-hardness within 3 in dimension three; on general metric spaces $d^{\mathrm{bij}}_{GH}$ is strongly inapproximable (Schmiedl 2017). Single recent source. Related entries: Gromov–Hausdorff distance in three dimensions (CS-F-CG-0021, which mentions the bijective variant) and between metric trees (CS-F-CG-0061). arXiv and web searches in December 2026 found no resolution.

## Sources

- [A constant-factor approximation of the Gromov-Hausdorff distance in the plane](https://arxiv.org/abs/2606.17051)
