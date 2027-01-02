# Exponential-in-Degree General Arithmetic Circuit Lower Bound for the Nisan-Wigderson Design Polynomial

## Question

Resolve the open problem **Exponential-in-Degree General Arithmetic Circuit Lower Bound for the Nisan-Wigderson Design Polynomial** in Algebraic Complexity — Nisan-Wigderson Arithmetic Circuit Lower Bounds. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch756D4D6.Domain6.TC3281_ExpDegreeNWArithmeticCircuitLowerBound` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3281` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Zetong Zhu, Jiankang Ren (2026-12-18), arXiv:2612.29936v1 [cs.CC], General Arithmetic Circuit Lower Bounds for the Nisan-Wigderson Polynomial (https://arxiv.org/abs/2612.29936) in Algebraic Complexity — Nisan-Wigderson Arithmetic Circuit Lower Bounds.

Background from the primary source abstract: Let $q$ be a prime power and let $d\leq q$ tend to infinity through even integers. Over every field, we prove a lower bound of $q^{(1/2-o(1))\sqrt d}$ gates for general fan-in-two arithmetic circuits computing the Nisan-Wigderson polynomial at any $d$ distinct evaluation points in $\mathbb F_q$, provided $d\sqrt{\log d}=o(\log q)$. Affine inputs are free. The lower bound remains $q^{\Omega(\sqrt d)}$ when $d\sqrt{\log d}=O(\log q)$ and is superpolynomial in $dq$ whenever $(\log d)^{3/2}=o(\log q)$. These bounds hold even after projecting onto the coefficients of monomials containing exactly one variable from each block and taking the Zariski 

Verbatim excerpt from the primary source abstract: "A decomposition into many disjoint sets of blocks extends the superpolynomial lower bound to smaller alphabets."

## Sources

- [General Arithmetic Circuit Lower Bounds for the Nisan-Wigderson Polynomial (arXiv:2612.29936)](https://arxiv.org/abs/2612.29936)
