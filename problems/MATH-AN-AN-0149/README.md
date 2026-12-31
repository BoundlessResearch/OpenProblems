# Does the Unit-Area Disc Maximize the Minimum Set-Motion Slicing Cost in the Plane?

## Question

Let $G \subset \mathbb{R}^2$ be a bounded open set of finite perimeter and unit Lebesgue measure $\mathcal{L}^2(G) = 1$. A *slicing* of $G$ is a nested family $t \mapsto \Omega(t) \subseteq G$ ($t \in [0, 1]$) satisfying $0 \le t_1 < t_2 \le 1 \implies \Omega(t_1) \subset \Omega(t_2)$ and $\mathcal{L}^2(\Omega(t)) = t$ for all $t \in [0, 1]$. Its slicing energy is
$$J(\Omega) = \int_0^1 \mathcal{H}^1\bigl(G \cap \partial\Omega(t)\bigr)\,dt,$$
and the *slicing cost* of $G$ is $V(G) = \inf_\Omega J(\Omega)$. For a unit-area disc $D \subset \mathbb{R}^2$ (radius $1/\sqrt{\pi}$), direct computation gives $V(D) = \frac{2}{3\sqrt{\pi}}(1 + \log 4)$.

Does every bounded open unit-area set $G \subset \mathbb{R}^2$ of finite perimeter satisfy $V(G) \le V(D) = \frac{2}{3\sqrt{\pi}}(1 + \log 4)$, with equality only when $G$ is a unit-area disc?

> "Conjecture 5.1 (slicing conjecture). Among all bounded open sets $G \subset \mathbb{R}^2$ with unit area, the disc has the maximum slicing cost. More precisely, calling $V(G)$ the minimum slicing cost of the set $G$ and $V(D)$ the minimum slicing cost of a disc $D$ with unit area, we conjecture that $V(G) \le V(D) = \frac{2}{3\sqrt{\pi}}(1 + \log 4)$, where equality is achieved if and only if $G$ is a disc. An explicit computation of the slicing cost for a disc can be found in the Appendix."
> — Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini, *On the Value Function for a Class of Set Motion Problems* (`arXiv:2609.36133v1`, Section 5, Sep 2026).

The formalization in [DB984.lean](../../Boundless/Problems/Curated/DB984.lean) defines admissible slicings [`IsSlicing`](../../Boundless/Problems/Curated/DB984.lean#L49), slicing energy [`slicingEnergy`](../../Boundless/Problems/Curated/DB984.lean#L56), minimum slicing cost [`slicingCost`](../../Boundless/Problems/Curated/DB984.lean#L60), the disc bound [`discSlicingCost`](../../Boundless/Problems/Curated/DB984.lean#L41) with positivity/finiteness verification [`sanity_discSlicingCost_pos_lt_top`](../../Boundless/Problems/Curated/DB984.lean#L77), and Conjecture 5.1 [`SlicingDiscMaximalityConjecture`](../../Boundless/Problems/Curated/DB984.lean#L68).

## Known

From the source abstract (arXiv:2609.36133):

> "The paper considers a class of optimal set motion problems, where the control determines the velocity of boundary points in the normal direction."


- Bressan, Chiri, and Marchini (`arXiv:2609.36133v1`, Sep 2026; see also companion `arXiv:2609.36149`) proved that the slicing cost $V(G)$ depends continuously on $G$ only with respect to Hausdorff convergence of boundaries (Example 4.1 shows $\limsup_{n\to\infty} V(G_n) < V(D)$ when removing an angle-$1/n$ slit).
- They proved Conjecture 5.1 for all ellipses (Proposition 5.1) and for planar domains satisfying the relative isoperimetric profile bound $I_G(\lambda) \le I_D(\lambda)$ and admitting a profile-achieving monotone slicing, as well as several convex/symmetric domain classes in Section 5.
- For general open planar domains (and even general convex planar domains, where the static isoperimetric conjecture $I_G(\lambda) \le I_D(\lambda)$ itself remains open in full generality), Conjecture 5.1 remains open.

## Sources

- Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini, *On the Value Function for a Class of Set Motion Problems*, `arXiv:2609.36133v1` [math.OC], Sep 2026, https://arxiv.org/abs/2609.36133.
- Companion paper, `arXiv:2609.36149`, Sep 2026, https://arxiv.org/abs/2609.36149.
