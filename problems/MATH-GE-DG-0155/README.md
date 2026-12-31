# Handle-Slide Triviality of the Meier-Zupan Family of R-Links L(p, q; c/d) in S^3

## Question

An $n$-component **$\mathrm{R}$-link** in $S^3$ is an $n$-component link $L \subset S^3$ admitting a $0$-framed Dehn surgery diffeomorphic to $\#^{n}(S^1 \times S^2)$. Adapting the construction of Gompf, Scharlemann, and Thompson (GST, 2010), Meier and Zupan (*Generalized square knots and homotopy 4-spheres*, `arXiv:1904.08527v1`) constructed an infinite family of $n$-component $\mathrm{R}$-links $L(p, q; c/d) \subset S^3$ parameterized by coprime integers $(p, q)$, coprime integers $(c, d)$ with $c$ even, and constituent generalized square knot $Q_{p,q} = T_{p,q} \# T_{-p,q}$ (with $n = (p-1)(q-1)+1$ components).

For which parameters $(p, q; c/d)$—and in particular, for all $(p, q; c/d)$ in the Meier–Zupan family—is $L(p, q; c/d)$ **handle-slide trivial**, i.e., reducible to the $n$-component unlink via $2$-handle slides without adding split $0$-framed unknot components (stabilization)?

In `arXiv:2610.35120v1` (Abstract, `manuscript.tex` L105), Wenjie Diao states verbatim: *"For most of link in this family, whether it is handle-slide trivial remains open."* (Preceded by the definition of the Meier–Zupan family $L(p,q; c/d)$ and followed by: *"In this work, we show one subfamily, $L(3,2; 4/d)$, are stably handle-slide trivial for all $d$."*)

## Known

From the source abstract (arXiv:2610.35120):

> "An R-link is an n-component link L in S^3 such that Dehn surgery on L yields #^nS1 \times S2."


- **Property R and the Generalized Property R Conjecture (GPRC)**: Gabai (1987) proved the Property R Conjecture for knots ($n=1$): $0$-surgery on a knot $K \subset S^3$ gives $S^1 \times S^2$ only if $K$ is the unknot. The Generalized Property R Conjecture (Kirby Problem 1.82 / 1.10) predicts that every $n$-component $\mathrm{R}$-link is handle-slide equivalent to the $n$-component unlink, while the **Weak GPRC** allows stabilization by split $0$-framed unknots and canceling Hopf pairs (equivalent via Cerf's theorem to every geometrically simply connected smooth homotopy $4$-sphere being diffeomorphic to standard $S^4$), and the **Stable GPRC** allows adding split $0$-framed unknots. If GPRC holds, the **Andrews–Curtis Conjecture** holds on associated balanced presentations of the trivial group.
- **Partial positive results on the Meier–Zupan family**:
  - **Weak equivalence**: GST (2010) and Meier–Zupan (`arXiv:1904.08527v1`) showed that the links $L(p, q; c/d)$ are weakly handle-slide trivial (producing standard $S^4$), and thus are potential counterexamples to GPRC and Stable GPRC rather than to Smooth $4$-D Poincaré on these manifolds.
  - **Handle-slide triviality for $c = 2$, $q = 2$**: Hoffman, Kelly, Nakagawa, Potter, and Zupan (cited in `arXiv:2604.17737v1` and `arXiv:2610.35120v1`) proved that the subfamilies $L(2k+1, 2; 2/(2m+1))$ are (unstably) handle-slide trivial and satisfy GPRC.
  - **Stable triviality for $L(3, 2; 4/d)$ (2024–2026)**: Romary and Zupan (*Geom. Dedicata* 218, 2024 / `arXiv:2304.03196v1`) proved that $L(3, 2; 4/d)$ yield Andrews–Curtis trivial group presentations and conjectured stable handle-slide triviality. Diao, Pan, and Yan (`arXiv:2604.17737v1`, April 2026) and Hoffman et al. verified stable triviality experimentally up to $d \le 39$ and $d \le 23$, respectively. In October 2026, Wenjie Diao (`arXiv:2610.35120v1`, Main Theorem and Section 5) proved *stable* handle-slide triviality for the entire subfamily $L(3, 2; 4/d)$ ($d \in \mathbb{Z}$) and handle-slide triviality for $V_{4/5} \cup V'_{4/5}$, while leaving handle-slide triviality (without stabilization) for general $L(3, 2; 4/d)$ and general $(p, q; c/d)$ (as well as Stable GPRC for $L(p, q; c/d)$ outside solved cases such as $L(3, 2; 6/(6n\pm 1))$ vs $L(3n\pm 1, 3; 2/3)$) open.
- **2026 obstruction context**: Lidman, Oliveira-Smith, and Zupan (`arXiv:2603.05664v1`, March 2026) disproved a *homological* variant of GPRC—constructing infinitely many $2$-component framed links whose $0$-surgery is $Y_n \# Z_n$ with $H_1(Y_n) \cong H_1(Z_n) \cong \mathbb{Z}$ that are not even weakly handle-slide equivalent to a split link—while explicitly confirming that GPRC and handle-slide triviality of the GST and Meier–Zupan links remain wide open.

## Sources

- Wenjie Diao (Oct 2026), *On a family of stably handle-slide trivial R-links* ([arXiv:2610.35120v1](https://arxiv.org/abs/2610.35120)), Abstract, Section 1, and Section 5.
- Wenjie Diao, Haoqian Pan, and Chunxing Yan (Apr 2026), *Some experimental results on stable equivalence of GST Links for the Generalized Property R Conjecture* ([arXiv:2604.17737v1](https://arxiv.org/abs/2604.17737)).
- Tye Lidman, Trevor Oliveira-Smith, and Alexander Zupan (Mar 2026), *A homological generalized Property R conjecture is false* ([arXiv:2603.05664v1](https://arxiv.org/abs/2603.05664)), Section 1.
- Jeffrey Meier and Alexander Zupan (Apr 2019), *Generalized square knots and homotopy 4-spheres* ([arXiv:1904.08527v1](https://arxiv.org/abs/1904.08527)).
