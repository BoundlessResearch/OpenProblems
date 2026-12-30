# Grothendieck-Serre Conjecture for Reductive Group Schemes in Mixed Characteristic

## Question

Let $(R, \mathfrak{m})$ be a regular local ring (more generally, a regular semilocal ring) of mixed characteristic with fraction field $K = \operatorname{Frac}(R)$ (or total ring of fractions), and let $G$ be a reductive $R$-group scheme. Does the natural restriction map on nonabelian étale cohomology pointed sets
$$H^1_{\text{ét}}(R, G) \longrightarrow H^1_{\text{ét}}(K, G)$$
always have trivial kernel? Equivalently, is every $G$-torsor over $\operatorname{Spec}(R)$ that becomes trivial over $\operatorname{Spec}(K)$ already trivial over $\operatorname{Spec}(R)$?

Following the 2026 resolution of the general unramified mixed-characteristic case, the central remaining open frontier is the **ramified mixed-characteristic case** (where the residue characteristic $p$ lies in $\mathfrak{m}^2$), in arbitrary dimension ($\dim R \ge 3$) and for general non-quasi-split reductive $R$-group schemes $G$.

*Primary source quote (`arXiv:2301.12460v3`, Abstract):*
> "While this conjecture has been proven in the equicharacteristic case, it remains open in the mixed characteristic case."

*Next sentence (`arXiv:2301.12460v3`, Abstract):*
> "In this article, we establish a generalised version of the conjecture over Prüfer bases for constant reductive group schemes."

## Known

- **Equicharacteristic case (settled):** Fedorov and Panin (2015) proved the conjecture when $R$ contains an infinite field, and Panin (2020) completed the case when $R$ contains a finite field, settling all equicharacteristic regular local and semilocal rings.
- **Dimension $\le 1$ (settled):** Classical work of Nisnevich and others covers discrete valuation rings ($\dim R = 1$).
- **Unramified mixed-characteristic case (settled in 2026):**
  - Česnavičius (2022) treated quasi-split unramified cases; Panin (2022/2025) handled inner forms $\operatorname{SL}_1(D)$; Česnavičius and Fedorov (`arXiv:2311.08660v3`, Nov 2025) handled totally isotropic reductive groups over unramified regular semilocal rings; Panin and Stavrova (`arXiv:2412.11723v2`, Sep 2025) treated geometrically regular local algebras over a mixed-characteristic DVR.
  - Guo and Liu (`arXiv:2301.12460v3`, Jun 2026) established the conjecture over semilocal Prüfer bases for constant reductive group schemes, settling the constant unramified Noetherian case.
  - Fei Liu (`arXiv:2609.20015v1`, Sep 2026) proved the conjecture for **all unramified regular local rings** ($R$ containing a field or $p \notin \mathfrak{m}^2$) and arbitrary reductive $R$-group schemes.
- **Partial ramified progress (late 2026) and open frontier:**
  - Ning Guo (`arXiv:2611.29864v1`, Nov 2026) proved Grothendieck-Serre for **quasi-split** reductive group schemes over arbitrary **two-dimensional** regular local rings, including ramified mixed-characteristic rings with finite residue fields.
  - Artur Tursunbaev (`arXiv:2612.04284v1`, Dec 2026) proved the Colliot-Thélène isotropy conjecture and Knebusch's Witt-group injectivity $W(R) \hookrightarrow W(\operatorname{Frac} R)$ for regular semilocal domains with $2 \in R^\times$, implying Grothendieck-Serre for the special orthogonal groups $\operatorname{SO}(q)$ when $2 \in R^\times$.
  - **Still open:** General ramified mixed-characteristic regular local rings ($p \in \mathfrak{m}^2$, $\dim R \ge 3$) for general (non-quasi-split) reductive group schemes $G$, as well as ramified $2 \notin R^\times$ cases beyond quasi-split dimension $2$.

In the primary source ([arXiv:2301.12460](https://arxiv.org/abs/2301.12460)), the authors state verbatim: "While this conjecture has been proven in the equicharacteristic case, it remains open in the mixed characteristic case."

## Sources

- Ning Guo and Fei Liu, *Grothendieck--Serre for constant reductive group schemes*, `arXiv:2301.12460v3` [math.AG], submitted 29 Jan 2023, revised 28 Jun 2026: https://arxiv.org/abs/2301.12460
- Fei Liu, *The unramified Grothendieck--Serre conjecture*, `arXiv:2609.20015v1` [math.AG], 17 Sep 2026: https://arxiv.org/abs/2609.20015
- Ning Guo, *Grothendieck--Serre for quasi-split groups over two-dimensional regular local rings*, `arXiv:2611.29864v1` [math.AG], 23 Nov 2026: https://arxiv.org/abs/2611.29864
- Artur Tursunbaev, *The Colliot-Thélène conjecture on the isotropy of quadratic forms*, `arXiv:2612.04284v1` [math.KT], 2 Dec 2026: https://arxiv.org/abs/2612.04284
- Kęstutis Česnavičius and Roman Fedorov, *Unramified Grothendieck-Serre for isotropic groups*, `arXiv:2311.08660v3` [math.AG], revised 21 Nov 2025: https://arxiv.org/abs/2311.08660
- Ivan Panin and Anastasia Stavrova, *Constant case of the Grothendieck-Serre conjecture in mixed characteristic*, `arXiv:2412.11723v2` [math.AG], revised 11 Sep 2025: https://arxiv.org/abs/2412.11723
