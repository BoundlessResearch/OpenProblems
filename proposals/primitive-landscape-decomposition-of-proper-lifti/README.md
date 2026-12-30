# Primitive Landscape Decomposition of Proper Liftings for Diameter k > 6

## Question

A Boolean function $f \colon \mathbb{F}_2^k \to \mathbb{F}_2$ of diameter $k$ (depending on both $x_1$ and $x_k$) is a proper lifting if its induced shift-invariant transformation $F \colon \mathbb{F}_2^n \to \mathbb{F}_2^n$, $F(x)_i = f(x_i, x_{i+1}, \dots, x_{i+k-1})$ (indices mod $n$), is bijective for every $n \ge k$—equivalently, if $f$ defines a reversible binary cellular automaton on $\mathbb{F}_2^{\mathbb{Z}}$. For diameter $k = 6$, every non-affine proper lifting arises (up to elementary equivalence, i.e., coordinate reflection, input/output complementation, and shifts) as a composition of primitive landscape functions. Does this hold for all larger diameters $k > 6$, and if not, what is the counterexample with the smallest diameter?

## Known

- In *New classes of reversible cellular automata* (*Designs, Codes and Cryptography* 94:131, 2026; `arXiv:2411.00721v2`, Sections 1–2 and 4), Jan Kristian Haugland and Tron Omland formalize primitive landscapes as conserved (involutive, $F^2 = I$) landscape rules satisfying the offset-pairing criterion of Corollary 1.7: for every fixed symbol offset $d_1$, there exists $d_2$ such that the $d_2$-th and $(d_1 + d_2)$-th landscape symbols are $0$ and $1$ in some order.
- An affine Boolean function is a proper lifting if and only if $k = 1$ (Proposition 1.2). For $k = 4$ there is a single elementary equivalence class of proper liftings, given by Patt's primitive landscape $(0 \star 10)$; for $k = 5$ there are 4 primitive landscape classes and compositions such as $(1 \star 001) \circ (1 \star 01)$.
- For $k = 6$, closing primitive landscapes of diameter $\le 6$ under composition and elementary equivalence produces 120 elementary equivalence classes (472 functions with no constant term). Cross-checking against Jeandel's (2017) exhaustive enumeration of the 27,961,145 elementary equivalence classes of non-permutive surjective cellular automata of neighborhood size 6 (together with permutive rules via Proposition 3.4) establishes that every proper lifting of diameter $k = 6$ arises from compositions of primitive landscapes (Proposition 2.1).
- Subsequent 2026 work on quasi-conserved landscapes and the polynomial composition property—including Lyu, Zheng, Yuan, and Hu (`arXiv:2609.31174v2`) and Kriepke (`arXiv:2611.41513v1`)—constructs non-conserved shift-invariant permutations of diameters $k \ge 6$ via $\beta_1$ and $\kappa_1$, which in small tested examples ($k \le 8$) factor as two-step compositions of primitive landscapes; whether all proper liftings of diameter $k > 6$ decompose into primitive landscapes remains open.

In the primary source ([arXiv:2411.00721](https://arxiv.org/abs/2411.00721)), the authors state verbatim: "Several open problems and conjectures are posed along the way."

## Sources

- Jan Kristian Haugland and Tron Omland (2026), *New classes of reversible cellular automata*, *Designs, Codes and Cryptography* 94:131 ([arXiv:2411.00721v2](https://arxiv.org/abs/2411.00721)), Section 1, Section 2 (Proposition 2.1), and Section 4 (Problem (i)).
