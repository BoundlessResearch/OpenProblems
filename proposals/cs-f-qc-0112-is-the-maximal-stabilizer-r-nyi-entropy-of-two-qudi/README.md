# Is the maximal stabilizer Rényi entropy of two qudits of prime dimension $d$ equal to $\ln[d^4/(2d^2-1)]$?

## Question

Let $d$ be prime, $\omega=e^{2\pi i/d}$, and let $X|j\rangle=|j+1\rangle$, $Z|j\rangle=\omega^j|j\rangle$ act on $\mathbb C^d$ ($j\in\mathbb Z/d$). For a unit vector $\psi\in\mathbb C^d\otimes\mathbb C^d$ define the stabilizer purity $\Pi_2(\psi)=d^{-2}\sum_{a_1,b_1,a_2,b_2\in\mathbb Z/d}|\langle\psi|X^{a_1}Z^{b_1}\otimes X^{a_2}Z^{b_2}|\psi\rangle|^4$ and the second stabilizer Rényi entropy $M_2(\psi)=-\ln\Pi_2(\psi)$. Is $\max_\psi M_2(\psi)=\ln[d^4/(2d^2-1)]$ for every prime $d$, i.e. $M_2(\psi)\le\ln[d^4/(2d^2-1)]$ for all pure $\psi$, with equality for some $\psi$?

## Known

Conjectured in Knipfer, Roman, Matcheva and Matchev (Analytical Landscape of Maximal Magic for Two-Qutrit States and Beyond, arXiv:2607.07197v1, July 2026): "we conjecture that the maximal magic for a bipartite system of two qudits with prime dimension d is given by ln[d^4/(2d^2-1)]"; the authors add that it "perhaps applies to the case of any prime d beyond d=5, but we have no formal proof". For $d=2$ the value $\ln(16/7)$ is from Liu, Low and Yin (Maximal magic for two-qubit states, arXiv:2502.17550, Quantum Sci. Technol. 2026), who give strong numerical evidence and 480 saturating states. For $d=3$ the source derives $\ln(81/17)\approx1.561$ analytically at eighteen maxima in three families whose locations were found by numerical optimisation over Schmidt spectra and local unitaries; for $d=5$ the value $\ln(625/49)$ is numerical only. The normalisation $d^{-2}$ makes stabilizer states have $M_2=0$.

In November–December 2026, several unrefereed preprints and Open Quantum Problems (E28) submissions reported claimed proofs and partial bounds: for $d=2$, Z. Ye (November 26, 2026, Zenodo doi:10.5281/zenodo.24565157) claimed a proof of $\max M_2=\ln(16/7)$ (and all $\alpha\ge 2$) via an exact degree-8 sum-of-squares certificate and Lean 4 formalization; for $d=3$, C. Xiang (December 9, 2026, Zenodo 25008375) gave an exact degree-14 sum-of-squares lower bound $\Pi_2\ge 0.203065$, FatManLean / J. Nasser (December 14, 2026, OQP E28 issue #132) claimed an exact degree-20 sum-of-squares proof of $\min\Pi_2=17/81$, and T. Correia (December 17, 2026, Zenodo doi:10.5281/zenodo.25349492) presented an independent zero-float degree-20 integer sum-of-squares certificate and quantitative stability for $d=3$ (all $\alpha\ge 2$). For odd primes $p\ge 5$, Correia (December 17, 2026) proves strict projective local minimality of cubic-phase states attaining $(2p^2-1)/p^4$, a global variance bound on a conditional-stabilizer family, and exact flat-phase classifications at $p=5,7$. While the $d=2$ and $d=3$ claims await independent peer review, the unrestricted global conjecture for prime $d\ge 5$ (beginning with $\Pi_2\ge 49/625$ at $d=5$) remains open. Related site entries on magic: CS-F-QC-0057 (multiqubit purity threshold for magic).

## Sources

- [Analytical Landscape of Maximal Magic for Two-Qutrit States and Beyond](https://arxiv.org/abs/2607.07197)
- [Maximal Magic for Two-qubit States](https://arxiv.org/abs/2502.17550)
- [Open Quantum Problems E28: Maximal stabilizer Rényi entropy without a Weyl–Heisenberg SIC](https://openquantumproblems.com/p/E28)
- [Sharp Stabilizer Purity, Quantitative Stability, and Odd-Prime Structural Bounds for Two Prime-Dimensional Qudits (T. Correia)](https://doi.org/10.5281/zenodo.25349492)
