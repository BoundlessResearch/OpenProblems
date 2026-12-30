# Complexity of Packing Equal Unit Disks into a Rectangle

## Question

What is the computational complexity of deciding whether $k$ non-overlapping open unit disks can be packed into an axis-parallel rectangle $[0, a] \times [0, b]$ given integers $a, b, k \ge 1$ in binary? Specifically, does Equal Disk Packing admit a polynomial-time algorithm ($\mathsf{P}$), is it $\mathsf{NP}$-hard or $\exists\mathbb{R}$-complete, or does it even lie in $\mathsf{NP}$?

## Known

- Fomin, Golovach, Inamdar, Saurabh, and Zehavi (*ICALP 2022* / *Discrete & Computational Geometry* 72(4):1596–1629, 2024; `arXiv:2211.09603`) established that the more general **Disk Repacking** problem — deciding whether $k$ additional unit disks can be packed after relocating at most $h$ existing disks — is already $\mathsf{NP}$-hard when $h = 0$ (Disk Appending), and is FPT parameterized by $k + h$ with running time $(h + k)^{O(h+k)} |I|^{O(1)}$ using quantifier elimination over real closed fields.
- By contrast, when no disks are pre-placed ($n = h = 0$), the classical **Equal Disk Packing** problem in $[0, a] \times [0, b]$ remains completely open: neither $\mathsf{NP}$-hardness / $\exists\mathbb{R}$-completeness nor membership in $\mathsf{NP}$ or $\mathsf{P}$ is known (even though unequal-radius circle packing is claimed $\mathsf{NP}$-hard and general packing frameworks of Abrahamsen–Miltzow–Seiferth establish $\exists\mathbb{R}$-completeness for many geometric packing problems).
- Note that the algebraic precision issue ($\mathsf{NP}$ membership vs. $\exists\mathbb{R}$-completeness) is intrinsic to this problem: optimal packings of equal unit disks in integer rectangles frequently require irrational algebraic center coordinates over $\mathbb{R}^2$.

From the abstract of arXiv:2211.09603: "The problem of packing of equal disks (or circles) into a rectangle is a fundamental geometric problem."

## Lean statement

Formalized in [TC1139.lean](../../Boundless/Problems/Curated/TC1139.lean) via:

- [`TM`](../../Boundless/Problems/Curated/TC1139.lean#L89-L95), [`TimeRecognized`](../../Boundless/Problems/Curated/TC1139.lean#L114-L117), [`polyBound`](../../Boundless/Problems/Curated/TC1139.lean#L120-L121), and [`InP`](../../Boundless/Problems/Curated/TC1139.lean#L124-L125) for standalone deterministic one-tape Turing machines over binary strings;
- [`encodeNatPF`](../../Boundless/Problems/Curated/TC1139.lean#L134-L137) and [`encodeTriple`](../../Boundless/Problems/Curated/TC1139.lean#L177-L178) for a self-delimiting binary encoding of $(a, b, k)$ proved prefix-injective in [`encodeTriple_injective`](../../Boundless/Problems/Curated/TC1139.lean#L190-L198);
- [`CanPackEqualDisks`](../../Boundless/Problems/Curated/TC1139.lean#L205-L211) requiring real coordinates `c : Fin k → ℝ × ℝ` with $1 \le x_i \le a - 1$, $1 \le y_i \le b - 1$, and $(x_i - x_j)^2 + (y_i - y_j)^2 \ge 4$ for $i \ne j$ (§2);
- [`EqualDiskPackingLang`](../../Boundless/Problems/Curated/TC1139.lean#L214-L216) and [`EqualDiskPackingInP`](../../Boundless/Problems/Curated/TC1139.lean#L220-L221) formalizing polynomial-time decidability (`InP EqualDiskPackingLang`).
- Sanity theorems verify [`canPack_2_2_1`](../../Boundless/Problems/Curated/TC1139.lean#L226-L231), [`canPack_4_2_2`](../../Boundless/Problems/Curated/TC1139.lean#L234-L255), [`not_canPack_1_2_1`](../../Boundless/Problems/Curated/TC1139.lean#L258-L264), and [`not_canPack_2_2_2`](../../Boundless/Problems/Curated/TC1139.lean#L267-L277).

## Sources

- Fedor V. Fomin, Petr A. Golovach, Tanmay Inamdar, Saket Saurabh, and Meirav Zehavi, *(Re)packing Equal Disks into Rectangle*, ICALP 2022 / *Discrete & Computational Geometry* 72(4):1596–1629 (2024), [arXiv:2211.09603](https://arxiv.org/abs/2211.09603) (Abstract & Sections 1–2).
