# Is there an explicit polynomial-time construction of a real subspace with constant $\ell_2/\ell_1$ distortion and constant rate?

## Question

Call a subspace $V\subseteq\mathbb{R}^n$ (given by an integer basis matrix $M\in\mathbb{Z}^{n\times d}$ of full column rank, so $V=\{Mx:x\in\mathbb{R}^d\}$) a constant-distortion, constant-rate subspace if its rate is constant, $d\ge\rho n$ for a fixed $\rho>0$, and its $\ell_2/\ell_1$ distortion is a fixed constant: there is $\Delta\ge 1$ with $\sqrt{n}\,\lVert Mx\rVert_2\le\Delta\,\lVert Mx\rVert_1$ for all $x$. Is there a deterministic algorithm running in time polynomial in $n$ that, given $n$, outputs such a basis $M$ (with $\rho,\Delta$ fixed constants independent of $n$)?

## Known

A uniformly random subspace of dimension $\Theta(n)$ is almost Euclidean (constant $\ell_2/\ell_1$ distortion) with high probability, so the problem is one of explicit/deterministic construction. Partial explicit results give a trade-off but not both parameters at once: constant distortion is achievable with dimension $\sqrt{n}$ (Rudin; Linial–London–Rabinovich) and, with more work, $n^{1-o_\varepsilon(1)}$ at distortion $1+\varepsilon$ (Indyk), while linear dimension $(1-\varepsilon)n$ has been reached only with distortion growing with $n$. Constant distortion at linear (constant) rate is known only using randomness, including constructions that use only $O(n^{\delta})$ random bits. Indyk (2007) raised the explicit constant-distortion, constant-rate construction as an open problem. Bhattiprolu, "Inapproximability of L1$\to$L2 Subspace Distortion" (arXiv:2611.22531, November 2026), Section 2 ("Coding Challenges over Reals"), quotes it verbatim as a "long standing open problem"; that paper proves that the $\ell_2/\ell_1$ distortion of a subspace is hard to approximate (assuming NP is not in randomized quasipolynomial time), which concerns the hardness of the quantity, not an explicit construction. Searches of arXiv and the web in December 2026 found no explicit constant-rate, constant-distortion construction.

## Sources

- [Inapproximability of L1 to L2 Subspace Distortion](https://arxiv.org/abs/2611.22531)
