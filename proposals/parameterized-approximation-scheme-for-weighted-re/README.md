# Parameterized Approximation Scheme for Weighted Rectangle MWISR

## Question

Does the Maximum Weight Independent Set of Rectangles problem (**MWISR**) on closed axis-parallel rectangles in the plane admit a cardinality-respecting **parameterized approximation scheme (PAS)** when parameterized by solution cardinality $k$? Specifically (Open Question 1 of Cslovjecsek, Pilipczuk, and Węgrzycki, originally posed by Grandoni, Kratsch, and Wiese, ESA 2019), given $k \in \mathbb{N}$, $\varepsilon > 0$, and $n$ weighted closed rectangles $[x_1, x_2] \times [y_1, y_2]$, can one compute in time $f(k, \varepsilon) \cdot n^{g(\varepsilon)}$ an independent subset $S$ of **at most $k$** pairwise disjoint rectangles whose total weight is at least $(1 - \varepsilon)\,\mathrm{opt}_k$?

## Known

- **Unweighted PAS:** Grandoni, Kratsch, and Wiese (*ESA 2019*) gave a PAS for unweighted MISR running in time $k^{O(k/\varepsilon^8)} n^{O(1/\varepsilon^8)}$, leaving the weighted setting open.
- **Weighted Bicriteria PAS:** Cslovjecsek, Pilipczuk, and Węgrzycki (*ESA 2024*, `arXiv:2212.01620`, Theorem 1.1) partially answered this by designing an algorithm running in time $2^{O(k \log(k/\varepsilon))} n^{O(1/\varepsilon)}$ that outputs an independent set of weight at least $(1 - \varepsilon)\,\mathrm{opt}_k$, **but** the returned set may contain strictly more than $k$ rectangles.
- **Weighted Segments:** For the restricted case of axis-parallel segments (Theorem 1.2), they obtained a true cardinality-respecting EPAS running in time $2^{O(k^2 \log(k/\varepsilon))} n^{O(1)}$ returning at most $k$ segments.
- **Hardness & Approximation Context:** Weighted MWISR is $\mathsf{NP}$-hard and $\mathsf{W}[1]$-hard parameterized by $k$ (even for unweighted squares, ruling out $f(\varepsilon) n^{O(1)}$ or $f(k) n^{O(1)}$ exact/EPAS schemes unless $\mathsf{FPT} = \mathsf{W}[1]$). It admits a QPTAS in general and a polynomial-time $O(\log \log n)$-approximation (Chalermsook–Walczak, SODA 2021). Whether a true cardinality-respecting PAS with running time $f(k, \varepsilon) n^{g(\varepsilon)}$ exists for weighted rectangles remains open.

From the abstract of arXiv:2212.01620: "In the Maximum Weight Independent Set of Rectangles problem (MWISR) we are given a weighted set of $n$ axis-parallel rectangles in the plane."

## Lean statement

Formalized in [TC1140.lean](../../Boundless/Problems/Curated/TC1140.lean) via:

- [`Instruction`](../../Boundless/Problems/Curated/TC1140.lean#L77-L80), [`Table`](../../Boundless/Problems/Curated/TC1140.lean#L83), and [`runDTM`](../../Boundless/Problems/Curated/TC1140.lean#L100-L101) modeling a standalone deterministic output-tape transducer Turing machine;
- [`ClosedRect`](../../Boundless/Problems/Curated/TC1140.lean#L278-L286) and [`rectsDisjoint`](../../Boundless/Problems/Curated/TC1140.lean#L346-L347) modeling closed axis-parallel integer rectangles $[x_1, x_2] \times [y_1, y_2]$ ($x_1 \le x_2$, $y_1 \le y_2$, $w \ge 1$) with exact closed-box disjointness ($R_1 \cap R_2 = \emptyset$);
- [`encodeMWISRInstance`](../../Boundless/Problems/Curated/TC1140.lean#L318-L319) (built from signed [`encodeIntPF`](../../Boundless/Problems/Curated/TC1140.lean#L153-L155), [`encodeNatPF`](../../Boundless/Problems/Curated/TC1140.lean#L110-L113), and [`encodeListPF`](../../Boundless/Problems/Curated/TC1140.lean#L178-L180)) proved injective in [`encodeMWISRInstance_injective`](../../Boundless/Problems/Curated/TC1140.lean#L331-L342), paired with output decoder [`decodeSubset`](../../Boundless/Problems/Curated/TC1140.lean#L266-L273) (round-trip theorem [`decodeNatListPF_encode`](../../Boundless/Problems/Curated/TC1140.lean#L260-L263));
- [`IsIndepSubset`](../../Boundless/Problems/Curated/TC1140.lean#L351-L353), [`weightSum`](../../Boundless/Problems/Curated/TC1140.lean#L356-L357), and [`WeightedRectangleMWISRPAS`](../../Boundless/Problems/Curated/TC1140.lean#L363-L375) asking for a deterministic transducer running in $f(k, d_{\varepsilon}) \cdot (|I| + 1)^{g(d_{\varepsilon})}$ steps (exponent $g$ depending only on $\varepsilon = 1 / d_{\varepsilon}$ with $d_{\varepsilon} \ge 2$) that outputs an independent subset $S$ with $|S| \le k$ and $d_{\varepsilon} \cdot w(S) \ge (d_{\varepsilon} - 1) \cdot w(T)$ for every feasible $T$ of cardinality at most $k$.
- Sanity theorems prove [`rectNeg1To2_not_disjoint_rectNeg2To0`](../../Boundless/Problems/Curated/TC1140.lean#L384-L388), [`rectPos1To2_disjoint_rectNeg2To0`](../../Boundless/Problems/Curated/TC1140.lean#L391-L393), [`encodeMWISR_distinguishes_signs`](../../Boundless/Problems/Curated/TC1140.lean#L396-L406), [`indep_pos_pair`](../../Boundless/Problems/Curated/TC1140.lean#L409-L423), and [`not_indep_neg_pair`](../../Boundless/Problems/Curated/TC1140.lean#L425-L429).

## Sources

- Jana Cslovjecsek, Michał Pilipczuk, and Karol Węgrzycki, *Parameterized Approximation for Maximum Weight Independent Set of Rectangles and Segments*, *ESA 2024* (LIPIcs 308:43), [arXiv:2212.01620](https://arxiv.org/abs/2212.01620) (Abstract & Section 1, Open Question 1).
